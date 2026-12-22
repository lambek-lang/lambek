import LambekBackend.EncodeX86
import LinuxSyscalls
import LambekOracles.Elf64Common

/-! Standalone Linux x86-64 images. The kernel maps the load segments and
enters _start. There is no interpreter or startup relocation pass, so an
absolute pointer in static data requires a fixed address. -/

namespace LambekOracles
open LambekSpec LambekBackend Elf64Common

namespace Elf64

private def page := 4096

private def signed32 (d : Int) : Result (List UInt8) :=
  if X86.fits32 d then
    .ok (le 4 (if d < 0 then 0x100000000 - d.natAbs else d.natAbs))
  else .error "ELF signed 32-bit displacement out of range"

private def runtimeOff (name : String) : Result Nat := do
  let some off := LinuxSyscalls.lookupSymbol name | throw s!"unknown runtime symbol {name}"
  return textOff + off

private structure Image where
  layout : Layout
  labels : Labels
  bytes : ByteArray
  sites : Array Fixup
  symbols : Array Symbol

/-- Pass one binds file offsets, including distinct logical PCs which
encode to the same address. Keep the two load segments page-disjoint.
Large alignments need only virtual padding between the segments. -/
private def assemble (p : PhysProg) (symtab : Bool) : Result Image := do
  let rt := LinuxSyscalls.rtBundle
  let mut bytes := appendBytes (padTo .empty textOff) rt.bytes
  let mut symbols := #[]
  if symtab then
    for stub in LinuxSyscalls.rtStubs do
      let off ← runtimeOff stub.name
      symbols := symbols.push (Symbol.mk stub.name off stub.bytes.length)
  -- The runtime points at E8. EncodeX86 points at the following field.
  let mut sites : Array Fixup := #[{ off := textOff + rt.mainCallPatchOff + 1,
                                     target := .func p.main }]
  let mut funcs : Index := Array.replicate p.funcs.length []
  let mut pcs := #[]
  for f in p.funcs do
    let (positions, chunk) ← encodeFunc f
    if chunk.bytes.isEmpty then throw s!"empty function {f.id}"
    let start := bytes.size
    let first := pcs.size
    for (_, off) in positions do pcs := pcs.push (start + off)
    funcs ← bindId funcs f.id ⟨first, pcs.size - first⟩ "function"
    for site in chunk.fixups do sites := sites.push (site.rebase start)
    bytes := appendBytes bytes chunk.bytes
    if symtab then
      symbols := symbols.push ⟨s!"fn_{f.id}", start, bytes.size - start⟩
  if (lookup funcs p.main).isNone then throw s!"unknown main {p.main}"
  let (layout, statics) ← planStatics bytes.size page p.statics
  return ⟨layout, ⟨funcs, pcs, statics⟩, bytes, sites, symbols⟩

/-- Pass two writes S + A - P at every rel32 field. A jump table's LEA
targets the table, but every signed entry uses the same table base as P. -/
private def link (l : Layout) (labels : Labels) (buf : ByteArray)
    (sites : Array Fixup) : Result ByteArray := do
  let mut bytes := buf
  for site in sites do
    let mut target : Int := 0
    match site.target with
    | .pc p => target := Int.ofNat (l.base + (← pcOff labels p))
    | .func fid => target := Int.ofNat (l.base + (← pcOff labels (fid, 0)))
    | .runtime name | .extern _ name => target := Int.ofNat (l.base + (← runtimeOff name))
    | .static id delta =>
      let s ← staticSpan labels id
      target := Int.ofNat (l.dataAddr s.start) + delta
    | .jmpTable targets =>
      if targets.isEmpty then throw "empty jump table"
      bytes := padTo bytes (alignUp (max l.roOff bytes.size) 4)
      target := Int.ofNat (l.dataAddr bytes.size)
      for p in targets do
        let dest := l.base + (← pcOff labels p)
        bytes := appendBytes bytes (← signed32 (Int.ofNat dest - target))
    let disp ← signed32 (target + site.addend - Int.ofNat (l.base + site.off))
    bytes := patch bytes site.off disp
  return bytes

private def finish (l : Layout) (buf : ByteArray) (symbols : Array Symbol) : ByteArray :=
  let loadAlign := if l.base == 0 then max page l.roAlign else page
  finishSeed 62 page loadAlign l buf symbols

end Elf64

open Elf64 in
/-- Link freestanding x86-64 code as ET_DYN unless a static pointer requires
ET_EXEC at 0x400000. Neither format needs a dynamic linker. -/
def emitElf64 (prog : PhysProg) (emitSymtab : Bool := true) : Except String ByteArray := do
  let ⟨layout, labels, text, sites, symbols⟩ ← assemble prog emitSymtab
  let buf ← linkStatics layout labels text prog.statics
  let buf ← link layout labels buf sites
  return finish layout buf symbols

/-! Shared native ELF layout. The fourth program header is reserved even
when there is no read-only data, so adding a jump table never moves text. -/
namespace NativeELF
open Elf64

structure Text where
  bytes : ByteArray
  labels : Labels
  symbols : Array Symbol
  symtab : Bool

def start (count : Nat) (runtime : List UInt8) (names : List (String × Nat))
    (symtab : Bool) : Text := Id.run do
  let bytes := appendBytes (padTo .empty codeOff) runtime
  let mut symbols := #[]
  if symtab then
    let mut stop := bytes.size
    for (name, off) in names.reverse do
      symbols := symbols.push (Symbol.mk name (codeOff + off) (stop - (codeOff + off)))
      stop := codeOff + off
  return ⟨bytes, ⟨Array.replicate count [], #[], #[]⟩, symbols.reverse, symtab⟩

def addFunc (t : Text) (id : Nat) (chunk : List UInt8) (positions : List (PC × Nat)) :
    Except String Text := do
  if chunk.isEmpty then throw s!"empty function {id}"
  let off := t.bytes.size
  let first := t.labels.pcs.size
  let mut pcs := t.labels.pcs
  for (_, delta) in positions do pcs := pcs.push (off + delta)
  let funcs ← bindId t.labels.funcs id ⟨first, pcs.size - first⟩ "function"
  let bytes := appendBytes t.bytes chunk
  let symbols := if t.symtab then t.symbols.push ⟨s!"fn_{id}", off, bytes.size - off⟩ else #[]
  return ⟨bytes, ⟨funcs, pcs, #[]⟩, symbols, t.symtab⟩

def prepare (t : Text) (main : Nat) (ss : List PhysStatic) (arch : ArchId) :
    Except String (Map × ByteArray) := do
  if (lookup t.labels.funcs main).isNone then throw s!"unknown main {main}"
  let (machine, granule) ← match arch with
    | .x86_64 => pure (62, 4096)
    | .aarch64 => pure (183, 65536)
    | .thumbv8m | .riscv32 | .armv6 => throw "ELF64 requires a 64-bit target"
  let (l, statics) ← planStatics t.bytes.size granule ss
  let labels := { t.labels with statics }
  return (⟨l, labels, t.symbols, granule, machine⟩, ← linkStatics l labels t.bytes ss)

/-- AArch64 LDRSW uses the same signed table-relative entries as x86.
Only the address materialization differs between the two machines. -/
def Map.appendTable (m : Map) (buf : ByteArray) (targets : List PC) :
    Except String (ByteArray × Nat) := do
  if targets.isEmpty then throw "empty jump table"
  let mut bytes := padTo buf (alignUp (max m.layout.roOff buf.size) 4)
  let addr := m.layout.dataAddr bytes.size
  for p in targets do
    let dest := m.base + (← pcOff m.labels p)
    bytes := appendBytes bytes (← signed32 (Int.ofNat dest - Int.ofNat addr))
  return (bytes, addr)

def finishImage (m : Map) (buf : ByteArray) : ByteArray := Id.run do
  let l := m.layout
  let roSize := buf.size - l.roOff
  let mask := m.maskAddr buf.size
  let mut out := buf
  let mut names := "\x00.text\x00.rodata\x00.bss\x00".toUTF8
  let mut headers := padTo .empty 64
  headers := appendBytes headers (sectionHeader 1 1 6 (m.base + codeOff) codeOff (l.textEnd - codeOff) 16)
  let roOff := if roSize == 0 then alignUp l.textEnd 4 else l.roOff
  headers := appendBytes headers (sectionHeader 7 1 2 l.roAddr roOff roSize l.roAlign)
  headers := appendBytes headers (sectionHeader 15 8 3 mask (alignUp buf.size 8) bssSize 8)
  if !m.symbols.isEmpty then
    let symOff := alignUp out.size 8
    out := padTo out (symOff + 24)
    -- Local objects precede the global functions (including rt_argc and rt_argv).
    let mut strs := "\x00".toUTF8
    let mut addr := mask
    for word in bssWords do
      out := appendBytes out (le 4 strs.size ++ [1, 0] ++ le 2 3 ++ le 8 addr ++ le 8 8)
      strs := (strs ++ word.toUTF8).push 0
      addr := addr + 8
    for sym in m.symbols do
      out := appendBytes out (le 4 strs.size ++ [0x12, 0] ++ le 2 1 ++
        le 8 (m.base + sym.off) ++ le 8 sym.size)
      strs := (strs ++ sym.name.toUTF8).push 0
    headers := appendBytes headers (sectionHeader names.size 2 0 0 symOff (out.size - symOff)
      8 5 (1 + bssWords.length) 24)
    names := names ++ ".symtab\x00".toUTF8
    headers := appendBytes headers (sectionHeader names.size 3 0 0 out.size strs.size 1)
    names := names ++ ".strtab\x00".toUTF8
    out := out ++ strs
  let name := names.size
  names := names ++ ".shstrtab\x00".toUTF8
  headers := appendBytes headers (sectionHeader name 3 0 0 out.size names.size 1)
  out := out ++ names
  let shOff := alignUp out.size 8
  out := padTo out shOff
  return patch (out ++ headers) 0 (nativeHeader m roSize mask shOff (headers.size / 64))

end NativeELF

open Elf64 NativeELF in
/-- Native x86-64 entry. Resolve the packet runtime separately, then use
the same PC, static and jump-table relocations as the seed encoder. -/
def emitNativeProg (main : FuncId) (statics : List PhysStatic)
    (funcs : List (FuncId × List (PC × Nat) × List Nat × EncodedChunk))
    (emitSymtab : Bool := true) : Except String ByteArray := do
  let rt := LinuxSyscalls.nativeBundle
  let mut t := NativeELF.start funcs.length rt.bytes rt.symbols emitSymtab
  let mut sites : Array Fixup := #[⟨codeOff + rt.mainCallPatchOff + 1, .func main, -4⟩]
  let mut bss := (LinuxSyscalls.nativeBssSites.map fun (p, slot) => (codeOff + p, slot)).toArray
  for (id, positions, maskSites, chunk) in funcs do
    let off := t.bytes.size
    t ← addFunc t id chunk.bytes positions
    for site in maskSites do
      if off + site + 4 > t.bytes.size then throw s!"invalid feature load in {id}"
      bss := bss.push (off + site, 0)
    for site in chunk.fixups do
      match site.target with
      | .runtime name | .extern _ name =>
        let some entry := LinuxSyscalls.lookupNativeSymbol name
          | throw s!"unknown runtime symbol {name}"
        let p := off + site.off
        let d ← signed32 (Int.ofNat (codeOff + entry) + site.addend - Int.ofNat p)
        t := { t with bytes := patch t.bytes p d }
      | _ => sites := sites.push (site.rebase off)
  let (m, buf) ← prepare t main statics .x86_64
  let mut bytes ← link m.layout m.labels buf sites
  let mask := m.maskAddr bytes.size
  for (p, slot) in bss do
    bytes := patch bytes p (← signed32 (Int.ofNat (mask + slot) - Int.ofNat (m.base + p + 4)))
  return finishImage m bytes
/-- Compatibility entry for callers that supply a flat PhysProg. -/
def emitNativeElf64 (prog : PhysProg) (emitSymtab : Bool := true) : Except String ByteArray := do
  let fs ← prog.funcs.mapM fun f => do
    let (positions, chunk) ← encodeFunc f
    return (f.id, positions, [], chunk)
  emitNativeProg prog.main prog.statics fs emitSymtab

namespace Elf64
open LambekStd NativeELF ChunkStream

private abbrev Wrapper := FuncId × List (PC × Nat) × List Nat × EncodedChunk

-- Keep one cursor per function. Decoded fixups may be discarded after
-- either pass, even when the arena cannot collect individual records.
private inductive Sites where
  | stream (pos : UInt64)
  | known (fs : List Fixup)

private def Sites.read (code : RoBytes) : Sites → Option (List Fixup × UInt64)
  | .stream p => CodecBinFast.Cursor.items xFixup code p
  | .known fs => some (fs,code.len)

private structure Placement where
  text : TextBuf
  runtime : List (String × Nat)
  sitesRev : List (Nat × Sites)
  bssRev : List (Nat × Nat)

private def patchDisp (out : LinBuf) (off : Nat) (d : Int) : Option LinBuf :=
  match signed32 d with
  | .error _ => out.freeThen none
  | .ok bs => some (bufPatch out off bs)

-- Runtime displacements are invariant under the choice of ELF load base.
private def linkRuntime (runtime : List (String × Nat)) (start size : Nat) (out : LinBuf) :
    List Fixup → Option LinBuf
  | [] => some out
  | f :: fs => do
    if f.off + 4 > size then out.freeThen none else
      match f.target with
      | .runtime name | .extern _ name =>
        let some entry := runtime.lookup name | out.freeThen none
        let p := start + f.off
        let some out := patchDisp out p (Int.ofNat (codeOff + entry) + f.addend - Int.ofNat p) | none
        linkRuntime runtime start size out fs
      | _ => linkRuntime runtime start size out fs

private def place (code : RoBytes) (out : LinBuf) (st : Placement)
    (h : Header) (sites : Sites) : Option (LinBuf × Placement × UInt64) := do
  let start := out.len.toNat
  let size := h.payload.size
  let some text := st.text.bind h start size | out.freeThen none
  if h.masks.any (fun i => i + 4 > size) then out.freeThen none else
    let bss := h.masks.foldl (fun acc i => (start+i,0) :: acc) st.bssRev
    let out ← h.payload.append out code
    let (out,next) ← withArenaMark out fun b => do
      let some (fs,q) := sites.read code | b.freeThen none
      let b ← linkRuntime st.runtime start size b fs
      return (b,q)
    return (out,⟨text,st.runtime,(start,sites)::st.sitesRev,bss⟩,next)

private def placeWrappers (code : RoBytes) (out : LinBuf) (st : Placement) :
    List Wrapper → Option (LinBuf × Placement)
  | [] => some (out,st)
  | (id,pos,ms,c) :: ws => do
    let h : Header := ⟨id,pos.map Prod.snd,ms,.wrapper c.bytes⟩
    let (out,st,_) ← place code out st h (.known c.fixups)
    placeWrappers code out st ws

private def placeStream (code : RoBytes) (ws : List Wrapper) (out : LinBuf) (st : Placement) :
    Nat → UInt64 → Option (LinBuf × Placement)
  | 0, p => if p == code.len then placeWrappers code out st ws else out.freeThen none
  | k+1, p => do
    let some (h,p) := header code p | out.freeThen none
    let (out,st,q) ← place code out st h (.stream p)
    placeStream code ws out st k q

private def resolve (m : Map) (out : LinBuf) : RelocTarget → Option (LinBuf × Int)
  | .jmpTable ps => do
    let (out,addr) ← m.appendTableBuf out ps
    return (out,Int.ofNat addr)
  | .static id d => do
    let .ok s := staticSpan m.labels id | out.freeThen none
    return (out,Int.ofNat (m.layout.dataAddr s.start) + d)
  | .pc p => do
    let .ok off := pcOff m.labels p | out.freeThen none
    return (out,Int.ofNat (m.base + off))
  | .func id => do
    let .ok addr := m.func id | out.freeThen none
    return (out,Int.ofNat addr)
  | _ => out.freeThen none

private def linkChunk (m : Map) (start : Nat) (out : LinBuf) : List Fixup → Option LinBuf
  | [] => some out
  | site :: rest => do
    match site.target with
    | .runtime _ | .extern .. => linkChunk m start out rest
    | _ =>
      let (out,target) ← resolve m out site.target
      let p := start + site.off
      let some out := patchDisp out p (target + site.addend - Int.ofNat (m.base + p)) | none
      linkChunk m start out rest

private def linkSites (m : Map) (code : RoBytes) (out : LinBuf) :
    List (Nat × Sites) → Option LinBuf
  | [] => some out
  | (start,sites) :: rest => do
    let some out := withArenaMark out (fun b =>
      match sites.read code with
      | none => b.freeThen none
      | some (fs,_) => linkChunk m start b fs) | none
    linkSites m code out rest

private def linkBss (base mask : Nat) (out : LinBuf) : List (Nat × Nat) → Option LinBuf
  | [] => some out
  | (p,slot) :: rest => do
    let some out := withArenaMark out (fun b =>
      patchDisp b p (Int.ofNat (mask + slot) - Int.ofNat (base + p + 4))) | none
    linkBss base mask out rest

end Elf64

open LambekStd Elf64 NativeELF in
/-- Link SelfHost's counted x86-64 stream followed by pre-encoded wrappers. -/
def emitNativeProgStream (main : FuncId) (statics : List PhysStatic) (code : RoBytes)
    (funcCount : Nat) (wrappers : List (FuncId × List (PC × Nat) × List Nat × EncodedChunk))
    (emitSymtab : Bool) : Option LinBuf := do
  guard (funcCount ≤ code.len.toNat)
  let rt := LinuxSyscalls.nativeBundle
  let out ← LinBuf.alloc (max 65536 code.len)
  let (out,t) ← startBuf out (funcCount + wrappers.length) rt.bytes rt.symbols emitSymtab
  let call : Fixup := ⟨codeOff + rt.mainCallPatchOff + 1,.func main,-4⟩
  let bss := LinuxSyscalls.nativeBssSites.map fun (p,slot) => (codeOff + p,slot)
  let (out,st) ← placeStream code wrappers out ⟨t,rt.symbols,[(0,.known [call])],bss.reverse⟩ funcCount 0
  let (out,m) ← prepareBuf out st.text main statics .x86_64
  let out ← linkSites m code out st.sitesRev.reverse
  let mask := m.maskAddr out.len.toNat
  let out ← linkBss m.base mask out st.bssRev.reverse
  finishImageBuf m out

end LambekOracles
