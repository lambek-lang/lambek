import LambekOracles.Elf64A64

/-! Ring-0 verified AArch64 native Mach-O 64-bit relocatable object (`MH_OBJECT`)
emitter for Apple Silicon (`arm64-apple-darwin`).

Emits two `__TEXT` sections (`__text` for verified instructions + inline jump tables,
`__const` for static data) with exact ARM64 Mach-O relocations (`BRANCH26`,
`PAGE21`, `PAGEOFF12`, `ADDEND`, `UNSIGNED`) and `LC_BUILD_VERSION` (macOS 14.0).
Linked with `cc out.o runtime/llvm_rt_darwin_arm64.c -o out` so Apple's `ld`
handles `libSystem.B.dylib`, 16 KiB segments, and automatic ad-hoc code signing. -/

namespace LambekOracles
open LambekSpec LambekBackend Elf64Common

namespace MachO64A64

private def mhMagic64 : Nat := 0xfeedfacf
private def cpuTypeArm64 : Nat := 0x0100000c
private def mhObject : Nat := 1
private def lcSegment64 : Nat := 0x19
private def lcSymtab : Nat := 0x2
private def lcBuildVersion : Nat := 0x32
private def platformMacos : Nat := 1
private def macosMinVer : Nat := 0x000e0000 -- 14.0.0

private def relocUnsigned : Nat := 0
private def relocBranch26 : Nat := 2
private def relocPage21 : Nat := 3
private def relocPageoff12 : Nat := 4
private def relocAddend : Nat := 10

private def nUndfExt : UInt8 := 0x01
private def nSectLocal : UInt8 := 0x0e
private def nSectExt : UInt8 := 0x0f

private def padStr (n : Nat) (s : String) : List UInt8 :=
  let bs := s.toUTF8.toList.take n
  bs ++ List.replicate (n - bs.length) 0

private def alignUp (n a : Nat) : Nat :=
  if a ≤ 1 then n else ((n + a - 1) / a) * a

private structure SymEntry where
  name : String
  nType : UInt8
  nSect : UInt8
  nValue : Nat

private structure RelocEntry where
  addr : Nat
  symOrAddend : Nat
  pcrel : Bool
  lenLog2 : Nat
  isExtern : Bool
  rType : Nat

private def encodeReloc (r : RelocEntry) : List UInt8 :=
  let info := (r.symOrAddend &&& 0xffffff) |||
    (if r.pcrel then 1 <<< 24 else 0) |||
    ((r.lenLog2 &&& 3) <<< 25) |||
    (if r.isExtern then 1 <<< 27 else 0) |||
    ((r.rType &&& 15) <<< 28)
  le 4 r.addr ++ le 4 info

private def emitAddendAndReloc (addr sym : Nat) (delta : Int) (pcrel : Bool)
    (rType : Nat) : Result (List RelocEntry) := do
  let base : RelocEntry := ⟨addr, sym, pcrel, 2, true, rType⟩
  if delta == 0 then return [base]
  let half : Nat := 1 <<< 23
  unless -Int.ofNat half ≤ delta && delta < Int.ofNat half do
    throw s!"Mach-O ARM64 addend out of 24-bit signed range: {delta}"
  let bits := if delta ≥ 0 then delta.toNat else (1 <<< 24) - (-delta).toNat
  return [⟨addr, bits, false, 2, false, relocAddend⟩, base]

private def appendZero (b : ByteArray) (n : Nat) : ByteArray :=
  if n == 0 then b else b ++ ByteArray.mk (Array.replicate n 0)

-- Local symbols are indexed by declaration ID. Only the small set of runtime
-- and external names needs interning. Keep this first-order for extraction.
private abbrev Externs := List (String × Nat)

private def ensureExtern (syms : Array SymEntry) (names : Externs) (name : String) :
    Array SymEntry × Externs × Nat :=
  match names.lookup name with
  | some i => (syms, names, i)
  | none =>
    let i := syms.size
    (syms.push ⟨"_" ++ name, nUndfExt, 0, 0⟩, (name, i) :: names, i)

/-- Emit a Mach-O 64-bit ARM64 relocatable object file (`.o`) from verified
`NativeChunk`s. `_lambek_entry` exports `main` for `runtime/llvm_rt_darwin_arm64.c`. -/
def emitNativeMachO (main : FuncId) (statics : List PhysStatic)
    (funcs : List Elf64A64.NativeChunk) (emitSymtab : Bool := true) :
    Except String ByteArray := do
  -- 1. Concatenate verified function chunks in __TEXT,__text.
  let mut text := ByteArray.empty
  let mut syms : Array SymEntry := #[]
  let mut funcSymIdx : Verify.Table Nat := .nil
  let mut spans : Index := Array.replicate funcs.length []
  let mut pcs : Array Nat := #[]
  let mut fixups : Array (Nat × A64Fixup) := #[]
  let mut maskSites : Array Nat := #[]
  let mut jtables : Array (Nat × List PC) := #[]
  for (id, positions, masks, tables, chunk) in funcs do
    let size := chunk.bytes.length
    if size == 0 || size % 4 != 0 then throw s!"invalid function size for {id}"
    let start := text.size
    -- Phys.blockPCs enumerates dense block IDs, just as in NativeELF.addFunc.
    let first := pcs.size
    for (_, off) in positions do pcs := pcs.push (start + off)
    spans ← bindId spans id ⟨first, pcs.size - first⟩ "function"
    funcSymIdx := funcSymIdx.put id syms.size
    let name := if emitSymtab then s!"_fn_{id}" else s!"L_fn_{id}"
    syms := syms.push ⟨name, nSectLocal, 1, start⟩
    text := appendBytes text chunk.bytes
    for m in masks do
      if m % 4 != 0 || m + 8 > size then throw s!"invalid feature load in {id}"
      maskSites := maskSites.push (start + m)
    for (off, targets) in tables do
      if off % 4 != 0 || off + 20 > size then throw s!"invalid jump table in {id}"
      jtables := jtables.push (start + off, targets)
    for fx in chunk.fixups do
      if fx.off % 4 != 0 || fx.off + 4 > size then throw s!"invalid fixup site in {id}"
      fixups := fixups.push (start + fx.off, fx)
  let some mainIdx := funcSymIdx.get main | throw s!"unknown main function {main}"
  let some entry := syms[mainIdx]? | throw "missing entry symbol"
  let labels : Labels := ⟨spans, pcs, #[]⟩

  -- 2. Append 4-byte aligned jump tables at the end of __TEXT,__text so every
  -- 32-bit signed entry (target - tableStart) is an intra-section constant.
  let mut jtblSymIdx : Array (Nat × Nat) := #[]
  for (siteOff, targets) in jtables do
    text := appendZero text (alignUp text.size 4 - text.size)
    let tblOff := text.size
    syms := syms.push ⟨s!"L_jtbl_{jtblSymIdx.size}", nSectLocal, 1, tblOff⟩
    jtblSymIdx := jtblSymIdx.push (siteOff, syms.size - 1)
    for tgt in targets do
      let dstOff ← pcOff labels tgt
      let rel : Int := Int.ofNat dstOff - Int.ofNat tblOff
      let u32 : Nat := if rel ≥ 0 then rel.toNat else (1 <<< 32) - (-rel).toNat
      text := appendBytes text (le 4 u32)

  -- 3. Lay out statics in __TEXT,__const (vmaddr starts at constAddr).
  let constAddr := alignUp text.size 16
  let mut constBytes := ByteArray.empty
  let mut staticSymIdx : Verify.Table Nat := .nil
  let mut staticRelocs : Array (Nat × StaticReloc) := #[]
  for s in statics do
    let a := max 1 (min s.align 16)
    constBytes := appendZero constBytes (alignUp constBytes.size a - constBytes.size)
    let off := constBytes.size
    if (staticSymIdx.get s.id).isSome then throw s!"duplicate static id {s.id}"
    staticSymIdx := staticSymIdx.put s.id syms.size
    syms := syms.push ⟨s!"L_static_{s.id}", nSectLocal, 2, constAddr + off⟩
    constBytes := appendBytes constBytes s.bytes
    for r in s.relocs do
      staticRelocs := staticRelocs.push (off, r)
  let constSize := constBytes.size

  -- 4. Locals precede the global entry and then undefined externs.
  syms := syms.push ⟨"_lambek_entry", nSectExt, 1, entry.nValue⟩
  let mut symMap : Externs := []

  -- 5. Build __text relocations.
  let mut textRelocs : Array RelocEntry := #[]
  for (off, fx) in fixups do
    match fx.kind, fx.target with
    | .branch26, .func fid =>
      let some sym := funcSymIdx.get fid | throw s!"unknown function target {fid}"
      textRelocs := textRelocs.push ⟨off, sym, true, 2, true, relocBranch26⟩
    | .branch26, .runtime name | .branch26, .extern _ name =>
      let (s', m', sym) := ensureExtern syms symMap name
      syms := s'; symMap := m'
      textRelocs := textRelocs.push ⟨off, sym, true, 2, true, relocBranch26⟩
    | .adrp21, .func fid =>
      let some sym := funcSymIdx.get fid | throw s!"unknown function target {fid}"
      textRelocs := textRelocs.push ⟨off, sym, true, 2, true, relocPage21⟩
    | .addLo12, .func fid =>
      let some sym := funcSymIdx.get fid | throw s!"unknown function target {fid}"
      textRelocs := textRelocs.push ⟨off, sym, false, 2, true, relocPageoff12⟩
    | .adrp21, .static sid delta =>
      let some sym := staticSymIdx.get sid | throw s!"unknown static target {sid}"
      for r in ← emitAddendAndReloc off sym delta true relocPage21 do
        textRelocs := textRelocs.push r
    | .addLo12, .static sid delta =>
      let some sym := staticSymIdx.get sid | throw s!"unknown static target {sid}"
      for r in ← emitAddendAndReloc off sym delta false relocPageoff12 do
        textRelocs := textRelocs.push r
    | .adrp21, .runtime name | .adrp21, .extern _ name =>
      let (s', m', sym) := ensureExtern syms symMap name
      syms := s'; symMap := m'
      textRelocs := textRelocs.push ⟨off, sym, true, 2, true, relocPage21⟩
    | .addLo12, .runtime name | .addLo12, .extern _ name =>
      let (s', m', sym) := ensureExtern syms symMap name
      syms := s'; symMap := m'
      textRelocs := textRelocs.push ⟨off, sym, false, 2, true, relocPageoff12⟩
    | _, _ => throw "unsupported Mach-O AArch64 fixup kind/target"

  -- Jump table ADRP+ADD sites.
  for (siteOff, sym) in jtblSymIdx do
    textRelocs := textRelocs.push ⟨siteOff, sym, true, 2, true, relocPage21⟩
    textRelocs := textRelocs.push ⟨siteOff + 4, sym, false, 2, true, relocPageoff12⟩

  -- Feature mask ADRP+LDR sites against external _rt_feat_mask.
  if !maskSites.isEmpty then
    let (s', m', maskSym) := ensureExtern syms symMap "rt_feat_mask"
    syms := s'; symMap := m'
    for off in maskSites do
      textRelocs := textRelocs.push ⟨off, maskSym, true, 2, true, relocPage21⟩
      textRelocs := textRelocs.push ⟨off + 4, maskSym, false, 2, true, relocPageoff12⟩

  -- 6. Build __const relocations (8-byte absolute pointers with inline addends).
  let mut constRelocs : Array RelocEntry := #[]
  for (baseOff, sr) in staticRelocs do
    match sr with
    | .fnPtr relOff fid =>
      let some sym := funcSymIdx.get fid | throw s!"unknown static fnPtr target {fid}"
      constBytes := patch constBytes (baseOff + relOff) (le 8 0)
      constRelocs := constRelocs.push ⟨baseOff + relOff, sym, false, 3, true, relocUnsigned⟩
    | .staticPtr relOff sid delta =>
      let some sym := staticSymIdx.get sid | throw s!"unknown static ptr target {sid}"
      constBytes := patch constBytes (baseOff + relOff) (le 8 delta)
      constRelocs := constRelocs.push ⟨baseOff + relOff, sym, false, 3, true, relocUnsigned⟩

  -- 7. Assemble Mach-O 64-bit header, load commands, sections, relocations, symtab, strtab.
  let segCmdSize : Nat := 72 + 2 * 80
  let buildCmdSize : Nat := 24
  let symCmdSize : Nat := 24
  let sizeofcmds : Nat := segCmdSize + buildCmdSize + symCmdSize
  let headerSize : Nat := 32
  let textFileOff : Nat := alignUp (headerSize + sizeofcmds) 16
  let segFileSize : Nat := constAddr + constSize
  let textRelOff : Nat := alignUp (textFileOff + segFileSize) 8
  let constRelOff : Nat := textRelOff + textRelocs.size * 8
  let symOff : Nat := alignUp (constRelOff + constRelocs.size * 8) 8
  let strOff : Nat := symOff + syms.size * 16

  -- Build string table (leading NUL byte).
  let mut strtab : ByteArray := ByteArray.mk #[0]
  let mut nlistBytes : ByteArray := ByteArray.empty
  for sym in syms do
    let strx := strtab.size
    strtab := appendBytes strtab (sym.name.toUTF8.toList ++ [0])
    nlistBytes := appendBytes nlistBytes (le 4 strx ++ [sym.nType, sym.nSect] ++ le 2 0 ++ le 8 sym.nValue)
  let strSize := alignUp strtab.size 8
  strtab := appendZero strtab (strSize - strtab.size)

  let mut out := ByteArray.empty
  -- mach_header_64 (32 B)
  out := appendBytes out (le 4 mhMagic64 ++ le 4 cpuTypeArm64 ++ le 4 0 ++ le 4 mhObject ++
    le 4 3 ++ le 4 sizeofcmds ++ le 4 0 ++ le 4 0)
  -- LC_SEGMENT_64 (72 B)
  out := appendBytes out (le 4 lcSegment64 ++ le 4 segCmdSize ++ padStr 16 "" ++
    le 8 0 ++ le 8 segFileSize ++ le 8 textFileOff ++ le 8 segFileSize ++
    le 4 7 ++ le 4 7 ++ le 4 2 ++ le 4 0)
  -- section_64 #1: __TEXT,__text (80 B)
  out := appendBytes out (padStr 16 "__text" ++ padStr 16 "__TEXT" ++
    le 8 0 ++ le 8 text.size ++ le 4 textFileOff ++ le 4 4 ++
    le 4 (if textRelocs.isEmpty then 0 else textRelOff) ++ le 4 textRelocs.size ++
    le 4 0x80000400 ++ le 4 0 ++ le 4 0 ++ le 4 0)
  -- section_64 #2: __TEXT,__const (or __DATA_CONST,__const when pointer relocs exist) (80 B)
  let constSeg := if constRelocs.isEmpty then "__TEXT" else "__DATA_CONST"
  out := appendBytes out (padStr 16 "__const" ++ padStr 16 constSeg ++
    le 8 constAddr ++ le 8 constSize ++ le 4 (if constSize == 0 then 0 else textFileOff + constAddr) ++
    le 4 4 ++ le 4 (if constRelocs.isEmpty then 0 else constRelOff) ++ le 4 constRelocs.size ++
    le 4 0 ++ le 4 0 ++ le 4 0 ++ le 4 0)
  -- LC_BUILD_VERSION (24 B)
  out := appendBytes out (le 4 lcBuildVersion ++ le 4 buildCmdSize ++
    le 4 platformMacos ++ le 4 macosMinVer ++ le 4 macosMinVer ++ le 4 0)
  -- LC_SYMTAB (24 B)
  out := appendBytes out (le 4 lcSymtab ++ le 4 symCmdSize ++
    le 4 symOff ++ le 4 syms.size ++ le 4 strOff ++ le 4 strSize)

  -- Section payload (__text + padding + __const)
  out := appendZero out (textFileOff - out.size)
  out := out ++ text
  out := appendZero out (textFileOff + constAddr - out.size)
  out := out ++ constBytes

  -- Relocations
  out := appendZero out (textRelOff - out.size)
  for r in textRelocs do out := appendBytes out (encodeReloc r)
  for r in constRelocs do out := appendBytes out (encodeReloc r)

  -- Symbol table + string table
  out := appendZero out (symOff - out.size)
  out := out ++ nlistBytes
  out := out ++ strtab
  return out

end MachO64A64

def emitNativeMachOA64 (main : FuncId) (statics : List PhysStatic)
    (funcs : List Elf64A64.NativeChunk) (emitSymtab : Bool := true) :
    Except String ByteArray :=
  MachO64A64.emitNativeMachO main statics funcs emitSymtab

namespace MachO64A64
open LambekStd Elf64A64

private abbrev Symbols := Array SymEntry
private abbrev SymIndex := Verify.Table Nat

private def functionSymbols (emitSymtab : Bool) (locals : List (FuncId × Nat)) :
    Symbols × SymIndex := Id.run do
  let mut syms : Symbols := #[]
  let mut idx : SymIndex := .nil
  for (id,start) in locals do
    idx := idx.put id syms.size
    let name := (if emitSymtab then "_fn_" else "L_fn_") ++ NativeELF.symbolId id
    syms := syms.push ⟨name,nSectLocal,1,start⟩
  return (syms,idx)

private def tableWords (labels : Labels) (base : Nat) (text : LinBuf) :
    List PC → Option LinBuf
  | [] => some text
  | p :: ps => do
    let .ok dst := pcOff labels p | text.freeThen none
    let rel := if dst < base then (1 <<< 32) - (base - dst) else dst - base
    tableWords labels base (text.writeU32LE (UInt32.ofNat rel)) ps

-- The symbol index of table i is the function count plus i.
private def textTables (labels : Labels) (text : LinBuf) (syms : Symbols) (i : Nat) :
    ChunkStream.Tables → Option (LinBuf × Symbols)
  | [] => some (text,syms)
  | (_,ps) :: rest => do
    let base := alignUp text.len.toNat 4
    let text ← bufPadTo text base
    let text ← text.reserve (UInt64.ofNat (4 * ps.length))
    let text ← tableWords labels base text ps
    textTables labels text (syms.push ⟨"L_jtbl_" ++ NativeELF.symbolId i,nSectLocal,1,base⟩) (i+1) rest

private def segCmdSize := 72 + 2 * 80
private def sizeofcmds := segCmdSize + 24 + 24
private def textFileOff := alignUp (32 + sizeofcmds) 16

-- The scoped read-only view owns the text allocation until this call
-- returns. Only the final object buffer survives the copy.
@[noinline] private def copyText (text : LinBuf) : Option (LinBuf × Nat) := do
  let src := text.toRoBytes
  let out ← LinBuf.alloc (src.len + UInt64.ofNat textFileOff)
  let out ← bufPadTo out textFileOff
  let out ← bufCopyFromRo out src 0 src.len
  return (out,src.len.toNat)

private def writeConsts (base : Nat) (out : LinBuf) (syms : Symbols) (idx : SymIndex) :
    List PhysStatic → Option (LinBuf × Symbols × SymIndex)
  | [] => some (out,syms,idx)
  | s :: ss => do
    if (idx.get s.id).isSome then out.freeThen none else
      let off := alignUp (out.len.toNat - base) (max 1 (min s.align 16))
      let out ← bufPadTo out (base+off)
      let out ← bufAppendBytes out s.bytes
      let sym : SymEntry := ⟨"L_static_" ++ NativeELF.symbolId s.id,nSectLocal,2,base+off-textFileOff⟩
      writeConsts base out (syms.push sym) (idx.put s.id syms.size) ss

private def writeReloc (out : LinBuf) (r : RelocEntry) : Option LinBuf :=
  withArenaMark out fun b => bufAppendBytes b (encodeReloc r)

private def writeRelocs (out : LinBuf) : List RelocEntry → Option LinBuf
  | [] => some out
  | r :: rs => do
    let some out := writeReloc out r | none
    writeRelocs out rs

private def externalName : A64RelocTarget → Option String
  | .runtime s | .extern _ s => some s
  | _ => none

private def textTarget (funcs statics : SymIndex) (names : Externs)
    (next : Nat) (fx : A64Fixup) : Option (Nat × Int × Bool) := do
  match fx.target with
  | .func id => return (← funcs.get id,0,false)
  | .static id d =>
    guard (fx.kind != .branch26)
    return (← statics.get id,d,false)
  | t =>
    let s ← externalName t
    match names.lookup s with
    | some i => return (i,0,false)
    | none => return (next,0,true)

private def emitTextReloc (funcs statics : SymIndex) (names : Externs) (next : Nat)
    (out : LinBuf) (fx : A64Fixup) : Option (LinBuf × Bool) := do
  let some (i,d,fresh) := textTarget funcs statics names next fx | out.freeThen none
  let some kind := (match fx.kind with
    | .branch26 => some relocBranch26
    | .adrp21 => some relocPage21
    | .addLo12 => some relocPageoff12
    | .cond19 => none) | out.freeThen none
  let .ok rs := emitAddendAndReloc fx.off i d (fx.kind != .addLo12) kind | out.freeThen none
  let out ← writeRelocs out rs
  return (out,fresh)

-- An unseen external gets the next symbol index. Only in that case do
-- we need to keep its decoded name beyond the relocation's scratch mark.
private def textRelocs (code : RoBytes) (funcs statics : SymIndex) (out : LinBuf)
    (syms : Symbols) (names : Externs) :
    List (Site × Option Nat) → Option (LinBuf × Symbols × Externs)
  | [] => some (out,syms,names)
  | (site,_) :: fs => do
    let (out,fresh) ← withArenaMark out fun b =>
      match site.read code with
      | none => b.freeThen none
      | some fx => emitTextReloc funcs statics names syms.size b fx
    if !fresh then textRelocs code funcs statics out syms names fs else
      let some fx := site.read code | out.freeThen none
      let some s := externalName fx.target | out.freeThen none
      let (syms,names,_) := ensureExtern syms names s
      textRelocs code funcs statics out syms names fs

private def pageRelocs (out : LinBuf) (off sym : Nat) : Option LinBuf := do
  let some out := writeReloc out ⟨off,sym,true,2,true,relocPage21⟩ | none
  writeReloc out ⟨off+4,sym,false,2,true,relocPageoff12⟩

private def tableRelocs (out : LinBuf) (i : Nat) : ChunkStream.Tables → Option LinBuf
  | [] => some out
  | (off,_) :: ts => do
    let some out := pageRelocs out off i | none
    tableRelocs out (i+1) ts

private def maskRelocs (out : LinBuf) (i : Nat) : List (Nat × Nat) → Option LinBuf
  | [] => some out
  | (off,_) :: ms => do
    let some out := pageRelocs out off i | none
    maskRelocs out i ms

private def writeTextRelocs (code : RoBytes) (out : LinBuf) (funcs statics : SymIndex) (syms : Symbols)
    (st : StreamSites) (tables : ChunkStream.Tables) : Option (LinBuf × Symbols) := do
  let (out,syms,names) ← textRelocs code funcs statics out syms [] st.fixupsRev.reverse
  let out ← tableRelocs out st.localsRev.length tables
  if st.bssRev.isEmpty then return (out,syms)
  let (syms,_,i) := ensureExtern syms names "rt_feat_mask"
  let out ← maskRelocs out i st.bssRev.reverse
  return (out,syms)

private def constTarget (funcs statics : SymIndex) : StaticReloc → Option (Nat × Nat × Nat)
  | .fnPtr off id => do return (off,← funcs.get id,0)
  | .staticPtr off id delta => do return (off,← statics.get id,delta)

private def constPointers (base pos size : Nat) (funcs statics : SymIndex) (out : LinBuf) :
    List StaticReloc → Option LinBuf
  | [] => some out
  | r :: rs => do
    let some (off,sym,delta) := constTarget funcs statics r | out.freeThen none
    if off + 8 > size then out.freeThen none else
      let out := bufPatch out (base+pos+off) (le 8 delta)
      let some out := writeReloc out ⟨pos+off,sym,false,3,true,relocUnsigned⟩ | none
      constPointers base pos size funcs statics out rs

private def constRelocs (base : Nat) (funcs statics : SymIndex) (syms : Symbols)
    (out : LinBuf) : List PhysStatic → Option LinBuf
  | [] => some out
  | s :: ss => do
    let some i := statics.get s.id | out.freeThen none
    let some sym := syms[i]? | out.freeThen none
    let pos := textFileOff + sym.nValue - base
    let some out := withArenaMark out (fun b =>
      constPointers base pos s.bytes.length funcs statics b s.relocs) | none
    constRelocs base funcs statics syms out ss

private def nlists (out : LinBuf) (strx : Nat) : List SymEntry → LinBuf
  | [] => out
  | s :: ss =>
    let out := (out.writeU32LE (UInt32.ofNat strx)).push s.nType
    let out := (out.push s.nSect).writeU16LE 0
    nlists (out.writeU64LE (UInt64.ofNat s.nValue)) (strx + s.name.utf8ByteSize + 1) ss

private def strings (out : LinBuf) : List SymEntry → Option LinBuf
  | [] => some out
  | s :: ss => do
    let some out := withArenaMark out (fun b => bufAppendName b s.name) | none
    strings out ss

private def objectHeader (textSize constAddr constSize textRelOff constRelOff symOff
    symCount strOff strSize : Nat) : List UInt8 :=
  let segFileSize := constAddr + constSize
  let nt := (constRelOff - textRelOff) / 8
  let nc := (symOff - constRelOff) / 8
  let constSeg := if nc == 0 then "__TEXT" else "__DATA_CONST"
  le 4 mhMagic64 ++ le 4 cpuTypeArm64 ++ le 4 0 ++ le 4 mhObject ++
  le 4 3 ++ le 4 sizeofcmds ++ le 8 0 ++
  le 4 lcSegment64 ++ le 4 segCmdSize ++ padStr 16 "" ++
  le 8 0 ++ le 8 segFileSize ++ le 8 textFileOff ++ le 8 segFileSize ++
  le 4 7 ++ le 4 7 ++ le 4 2 ++ le 4 0 ++
  padStr 16 "__text" ++ padStr 16 "__TEXT" ++
  le 8 0 ++ le 8 textSize ++ le 4 textFileOff ++ le 4 4 ++
  le 4 (if nt == 0 then 0 else textRelOff) ++ le 4 nt ++ le 4 0x80000400 ++ le 12 0 ++
  padStr 16 "__const" ++ padStr 16 constSeg ++
  le 8 constAddr ++ le 8 constSize ++ le 4 (if constSize == 0 then 0 else textFileOff + constAddr) ++
  le 4 4 ++ le 4 (if nc == 0 then 0 else constRelOff) ++ le 4 nc ++ le 16 0 ++
  le 4 lcBuildVersion ++ le 4 24 ++ le 4 platformMacos ++
  le 4 macosMinVer ++ le 4 macosMinVer ++ le 4 0 ++
  le 4 lcSymtab ++ le 4 24 ++ le 4 symOff ++ le 4 symCount ++ le 4 strOff ++ le 4 strSize

private def finishObject (out : LinBuf) (textSize constAddr constSize textRelOff
    constRelOff : Nat) (syms : Symbols) : Option LinBuf := do
  let symOff := out.len.toNat
  let strOff := symOff + syms.size * 16
  let out ← out.reserve (UInt64.ofNat (syms.size * 16 + 1))
  let entries := syms.toList
  let out := nlists out 1 entries
  let some out := strings (out.push 0) entries | none
  let strSize := alignUp (out.len.toNat - strOff) 8
  let some out := bufPadTo out (strOff + strSize) | none
  return bufPatch out 0 (objectHeader textSize constAddr constSize textRelOff constRelOff
    symOff syms.size strOff strSize)

end MachO64A64

open LambekStd MachO64A64 in
/-- Stream an arm64 MH_OBJECT, retaining only offsets and relocation metadata. -/
def emitNativeMachOA64Stream (main : FuncId) (statics : List PhysStatic) (code : RoBytes)
    (funcCount : Nat) (wrappers : List Elf64A64.NativeChunk) (emitSymtab : Bool) :
    Option LinBuf := do
  guard (funcCount ≤ code.len.toNat)
  let text ← LinBuf.alloc (max 65536 code.len)
  let t : NativeELF.TextBuf := {funcs := Array.replicate (funcCount + wrappers.length) []}
  let (text,st) ← Elf64A64.placeStream code wrappers #[] text {text := t} funcCount 0
  let (syms,funcs) := functionSymbols emitSymtab st.localsRev.reverse
  let some i := funcs.get main | text.freeThen none
  let some entry := syms[i]? | text.freeThen none
  let tables := st.tablesRev.reverse
  let (text,syms) ← textTables (st.text.labels #[]) text syms 0 tables
  let (out,textSize) ← copyText text
  let constAddr := MachO64A64.alignUp textSize 16
  let base := textFileOff + constAddr
  let some out := bufPadTo out base | none
  let (out,syms,idx) ← writeConsts base out syms .nil statics
  let constSize := out.len.toNat - base
  let syms := syms.push ⟨"_lambek_entry",nSectExt,1,entry.nValue⟩
  let textRelOff := MachO64A64.alignUp out.len.toNat 8
  let some out := bufPadTo out textRelOff | none
  let (out,syms) ← writeTextRelocs code out funcs idx syms st tables
  let constRelOff := out.len.toNat
  let some out := constRelocs base funcs idx syms out statics | none
  finishObject out textSize constAddr constSize textRelOff constRelOff syms

end LambekOracles
