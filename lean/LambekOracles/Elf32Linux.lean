import LambekOracles.Elf32
import LambekBackend.EncodeArm32
import LinuxSyscallsArm32

/-! Freestanding Linux ELF32 images. The load bias cancels in code and
table references. Only pointers stored in statics require a fixed base. -/
namespace LambekOracles
open LambekSpec LambekBackend Elf64Common

namespace NativeELF32

def pageSize := 4096
def codeOff := 52 + 4 * 32

structure Target where
  machine : Nat
  flags : Nat
  thumbFuncBit : Bool

structure Map where
  target : Target
  layout : Layout
  addr : Elf32.Addresses
  symbols : Array Symbol

def start (runtime : List UInt8) (names : List (String × Nat)) (symtab : Bool) : Elf32.Image :=
  Id.run do
    let bytes := appendBytes (padTo .empty codeOff) runtime
    let entries := names.map fun (name,off) => (name,codeOff+off)
    let mut symbols := #[]
    if symtab then
      let mut stop := bytes.size
      for (name,off) in entries.reverse do
        symbols := symbols.push (Symbol.mk name off (stop-off))
        stop := off
    return { addr := ⟨0,entries,.nil,.nil,#[]⟩, bytes, functions := symbols.reverse }

-- Use the common file layout and choose the ELF32 virtual base separately.
-- Keep block IDs as keys because layout order need not match block order.
def prepare (target : Target) (t : Elf32.Image) (ss : List PhysStatic) (symtab : Bool) :
    Result (Map × ByteArray) := do
  let (plan,idx) ← planStatics t.bytes.size pageSize ss
  let base := if ss.any (fun s => !s.relocs.isEmpty) then 0x10000 else 0
  let l := { plan with base, roAddr := alignUp (base + plan.roOff) (max pageSize plan.roAlign) }
  let addr := { t.addr with base, statics := idx }
  let mut bytes := t.bytes
  for s in ss do
    let some span := lookup idx s.id | throw s!"missing static {s.id}"
    bytes := appendBytes (padTo bytes span.start) s.bytes
    for reloc in s.relocs do
      let (off,value) ← match reloc with
        | .fnPtr off id => do pure (off,(← addr.func id) ||| target.thumbFuncBit.toNat)
        | .staticPtr off id delta => do
          let some dest := lookup idx id | throw s!"unknown static {id}"
          if delta > dest.size then throw s!"pointer beyond static {id}"
          pure (off,l.dataAddr dest.start + delta)
      if off + 4 > span.size then throw s!"relocation beyond static {s.id}"
      bytes := patch bytes (span.start + off) (le 4 value)
  return (⟨target,l,addr,if symtab then t.functions else #[]⟩,bytes)

def Map.data (m : Map) (id : Nat) (delta : Int) : Result Nat := do
  let some span := lookup m.addr.statics id | throw s!"unknown static {id}"
  let addr := Int.ofNat (m.layout.dataAddr span.start) + delta
  if addr < 0 || addr >= 2^32 then throw "static address overflow"
  return addr.toNat

def Map.appendTable (m : Map) (buf : ByteArray) (targets : List PC) :
    Result (ByteArray × Nat) := do
  if targets.isEmpty then throw "empty jump table"
  let mut bytes := padTo buf (alignUp (max m.layout.roOff buf.size) 4)
  let addr := m.layout.dataAddr bytes.size
  for (id,k) in targets do
    let dest ← m.addr.pc id k
    bytes := appendBytes bytes (le 4 ((dest + 2^32 - addr) % 2^32))
  return (bytes,addr)

def Map.bss (m : Map) (size : Nat) := alignUp (m.layout.dataAddr size) pageSize

private def bssSize := 4 * NativeELF.bssWords.length

private def segment (kind flags off addr filesz memsz align : Nat) : List UInt8 :=
  [kind,off,addr,addr,filesz,memsz,flags,align].flatMap (le 4)

private def header (m : Map) (roSize bss shOff count : Nat) : List UInt8 :=
  let l := m.layout
  let loadAlign := if l.base == 0 then max pageSize l.roAlign else pageSize
  [0x7f,69,76,70,1,1,1] ++ le 9 0 ++
  le 2 (if l.base == 0 then 3 else 2) ++ le 2 m.target.machine ++ le 4 1 ++
  le 4 ((l.base + codeOff) ||| m.target.thumbFuncBit.toNat) ++
  le 4 52 ++ le 4 shOff ++ le 4 m.target.flags ++
  le 2 52 ++ le 2 32 ++ le 2 (if roSize == 0 then 3 else 4) ++
  le 2 40 ++ le 2 count ++ le 2 (count-1) ++
  segment 1 5 0 l.base l.textEnd l.textEnd loadAlign ++
  (if roSize == 0 then [] else segment 1 4 l.roOff l.roAddr roSize roSize pageSize) ++
  segment 1 6 0 bss 0 bssSize pageSize ++ segment 0x6474e551 6 0 0 0 0 16

private def shdr (name kind flags addr off size align : Nat)
    (linkIdx info stride : Nat := 0) : List UInt8 :=
  [name,kind,flags,addr,off,size,linkIdx,info,align,stride].flatMap (le 4)

private def symbol (name value size info shndx : Nat) : List UInt8 :=
  le 4 name ++ le 4 value ++ le 4 size ++ le 1 info ++ [0] ++ le 2 shndx

def finish (m : Map) (buf : ByteArray) : Result ByteArray := do
  let l := m.layout
  let roSize := buf.size - l.roOff
  let bss := m.bss buf.size
  if bss + bssSize > 2^32 then throw "ELF32 address overflow"
  let mut out := buf
  let mut names := "\x00.text\x00.rodata\x00.bss\x00".toUTF8
  let mut headers := padTo .empty 40
  headers := appendBytes headers (shdr 1 1 6 (l.base+codeOff) codeOff (l.textEnd-codeOff) 4)
  let roOff := if roSize == 0 then l.textEnd else l.roOff
  headers := appendBytes headers (shdr 7 1 2 l.roAddr roOff roSize l.roAlign)
  headers := appendBytes headers (shdr 15 8 3 bss (alignUp buf.size 4) bssSize 4)
  if !m.symbols.isEmpty then
    let off := alignUp out.size 4
    out := padTo out (off+16) -- STN_UNDEF
    let mut strs := ByteArray.empty.push 0
    if m.target.machine == 40 then
      out := appendBytes out (symbol strs.size (l.base+codeOff) 0 0 1)
      strs := strs ++ (if m.target.thumbFuncBit then "$t\x00" else "$a\x00").toUTF8
      if roSize != 0 then
        out := appendBytes out (symbol strs.size l.roAddr 0 0 2)
        strs := strs ++ "$d\x00".toUTF8
    for (name,i) in NativeELF.bssWords.zipIdx do
      out := appendBytes out (symbol strs.size (bss+4*i) 4 1 3)
      strs := (strs ++ name.toUTF8).push 0
    let firstGlobal := (out.size - off) / 16
    for f in m.symbols do
      let value := (l.base + f.off) ||| m.target.thumbFuncBit.toNat
      out := appendBytes out (symbol strs.size value f.size 0x12 1)
      strs := (strs ++ f.name.toUTF8).push 0
    headers := appendBytes headers (shdr names.size 2 0 0 off (out.size-off) 4 5 firstGlobal 16)
    names := names ++ ".symtab\x00".toUTF8
    headers := appendBytes headers (shdr names.size 3 0 0 out.size strs.size 1)
    names := names ++ ".strtab\x00".toUTF8
    out := out ++ strs
  let name := names.size
  names := names ++ ".shstrtab\x00".toUTF8
  headers := appendBytes headers (shdr name 3 0 0 out.size names.size 1)
  let shOff := alignUp (out.size + names.size) 4
  return patch (padTo (out ++ names) shOff ++ headers) 0 (header m roSize bss shOff (headers.size / 40))

end NativeELF32

namespace Elf32Linux
open NativeELF32

abbrev NativeChunk := FuncId × List (PC × Nat) × List (Nat × List PC) × Arm32Chunk

private def address (m : Map) : Arm32RelocTarget → Result Nat
  | .func id => m.addr.func id
  | .pc id k => m.addr.pc id k
  | .static id delta => m.data id delta
  | .runtime name | .extern _ name => do
    let some off := m.addr.runtime.lookup name | throw s!"unknown runtime symbol {name}"
    return m.layout.base + off
  | .label _ => throw "unresolved local A32 label"

private def delta (s p : Nat) := (s + 2^32 - (p + 8)) % 2^32
private def words (s p : Nat) := Int.ofNat (s / 4) - (p / 4 + 2)

/-- The caller's B, BL or conditional B remains intact. BX preserves
the return address established by BL and the ADDs leave NZCV alone. -/
def branchVeneer (target pc : Nat) : Result (List UInt8) := do
  if target % 4 != 0 || pc % 4 != 0 then throw "unaligned A32 branch"
  let d := delta target pc
  let add := fun k => Arm32Instr.addImm .al (.val .r12) (.val .r12)
    ((16-4*k) % 16) ((d >>> (8*k)) % 256)
  encodeArm32Words [.addPcImm .r12 4 (d >>> 24), add 2, add 1, add 0, .bx .r12]

private def lane : Arm32FixupKind → Option Nat
  | .pcAdd3 => some 3 | .pcAdd2 => some 2 | .pcAdd1 => some 1 | .pcAdd0 => some 0
  | _ => none

-- The encoder has already set the rotation field. Patch only imm8 in
-- each word, always measuring from the first instruction's PC + 8.
private def patchAddress (bytes : ByteArray) (base off addr : Nat) : ByteArray := Id.run do
  let d := delta addr (base + off)
  let mut out := bytes
  for k in [3,2,1,0] do
    out := out.set! (off + 4*(3-k)) (UInt8.ofNat (d >>> (8*k)))
  return out

private structure Sites where
  fixups : Array (Arm32Fixup × Option Nat)
  tables : Array (Nat × List PC)

private def reserve (t : Elf32.Image) : Elf32.Image :=
  { t with bytes := padTo t.bytes (t.bytes.size + 20) }

-- Reserve veneers on the nearer side of each chunk. Never insert a
-- word inside an already relaxed function or the runtime bundle.
private def place (main : FuncId) (fs : List NativeChunk) (symtab : Bool)
    (far : Array Bool) : Result (Elf32.Image × Sites) := do
  let rt := LinuxSyscallsArm32.nativeBundle
  let mut t := start rt.bytes rt.symbols symtab
  let call : Arm32Fixup := ⟨codeOff + rt.mainCallPatchOff, .call24, .func main⟩
  let mut sites := #[(call, if far[0]! then some t.bytes.size else none)]
  if far[0]! then t := reserve t
  let mut tables := #[]
  for (id,positions,jumps,c) in fs do
    let size := c.bytes.length
    if size % 4 != 0 then throw s!"unaligned A32 function {id}"
    let mut before := t.bytes.size
    let mut i := sites.size
    for f in c.fixups do
      if f.off % 4 != 0 || f.off + 4 > size then throw s!"invalid A32 fixup in {id}"
      if far[i]! && 2*f.off < size then t := reserve t
      i := i+1
    let startOff := t.bytes.size
    t ← t.addFunc id positions c.bytes
    for (off,targets) in jumps do
      if off % 4 != 0 || off + 28 > size then throw s!"invalid A32 jump table in {id}"
      tables := tables.push (startOff + off,targets)
    for f in c.fixups do
      let mut island := none
      if far[sites.size]! then
        if 2*f.off < size then
          island := some before
          before := before + 20
        else
          island := some t.bytes.size
          t := reserve t
      sites := sites.push ({ f with off := startOff + f.off },island)
  return (t,⟨sites,tables⟩)

private def link (m : Map) (buf : ByteArray) (sites : Sites) (far : Array Bool) :
    Result (ByteArray × Array Bool × Bool) := do
  let base := m.layout.base
  let mut bytes := buf
  let mut marked := far
  let mut changed := false
  for h : i in [:sites.fixups.size] do
    let (f,island) := sites.fixups[i]
    let s ← address m f.target
    let p := base + f.off
    if let some k := lane f.kind then
      let d := delta s (p - 4*(3-k))
      bytes := bytes.set! f.off (UInt8.ofNat (d >>> (8*k)))
      continue
    if s % 4 != 0 then throw "unaligned A32 branch"
    let mut dest := s
    if let some off := island then
      dest := base + off
      bytes := patch bytes off (← branchVeneer s dest)
    else if !Arm32.fits 0x800000 (words s p) then
      marked := marked.set! i true
      changed := true
      continue
    let d := words dest p
    if !Arm32.fits 0x800000 d then throw "A32 veneer out of range"
    bytes := patch bytes f.off (le 3 (Arm32.signedBits 0x800000 d))
  if changed then return (bytes,marked,true)
  for (off,targets) in sites.tables do
    let (buf,addr) ← m.appendTable bytes targets
    bytes := patchAddress buf base off addr
  -- Tables may move the zero-fill segment to another page.
  let bss := m.bss bytes.size
  for (off,slot) in LinuxSyscallsArm32.nativeBssSites do
    bytes := patchAddress bytes base (codeOff + off) (bss + slot)
  return (bytes,marked,false)

/-- Every retry makes at least one previously direct branch indirect. -/
def emitArm32 (main : FuncId) (statics : List PhysStatic) (funcs : List NativeChunk)
    (symtab : Bool := true) : Except String ByteArray := do
  let mut count := 1
  for (_,_,_,c) in funcs do count := count + c.fixups.length
  let mut far := Array.replicate count false
  for _ in [:count+1] do
    let (t,sites) ← place main funcs symtab far
    let (m,buf) ← prepare ⟨40,0x05000000,false⟩ t statics symtab
    let (bytes,marked,changed) ← link m buf sites far
    if !changed then return ← finish m bytes
    far := marked
  throw "A32 branch layout did not converge"

section Stream
open LambekStd ChunkStream

private def a32Fixup (r : RoBytes) (p : UInt64) : Option (Arm32Fixup × UInt64) := do
  let (off,p) ← CodecBinFast.Cursor.natural r p
  let (k,p) ← CodecBinFast.Cursor.natural r p
  let kind ← match k with
    | 0 => some Arm32FixupKind.call24 | 1 => some .branch24 | 2 => some .cond24
    | 3 => some .pcAdd3 | 4 => some .pcAdd2 | 5 => some .pcAdd1 | 6 => some .pcAdd0
    | _ => none
  if r.getByte p == 6 then
    let (id,q) ← CodecBinFast.Cursor.natural r (p+1)
    return (⟨off,kind,.label id⟩,q)
  let (t,q) ← ChunkStream.target r p
  let dst ← match t with
    | .func id => some (Arm32RelocTarget.func id)
    | .pc (id,i) => some (.pc id i)
    | .static id d => some (.static id d)
    | .runtime s => some (.runtime s)
    | .extern id s => some (.extern id s)
    | .jmpTable _ => none
  return (⟨off,kind,dst⟩,q)

private inductive Site where
  | wire (off : Nat) (pos : UInt64)
  | known (fixup : Arm32Fixup)

private def Site.off : Site → Nat
  | .wire i _ => i
  | .known f => f.off

private def Site.rebase (start : Nat) : Site → Site
  | .wire i p => .wire (start+i) p
  | .known f => .known { f with off := start + f.off }

private def Site.read (code : RoBytes) : Site → Option Arm32Fixup
  | .wire i p => do
    let (f,_) ← a32Fixup code p
    return { f with off := i }
  | .known f => some f

private structure ScanStep where
  next : UInt64
  val : UInt64

private def scanSites (code : RoBytes) : Nat → UInt64 → List Site → Option (List Site × UInt64)
  | 0, p, acc => some (acc.reverse,p)
  | k+1, p, acc =>
    let step := withArenaMark p fun start =>
      match a32Fixup code start with
      | none => ScanStep.mk start 0
      | some (f,q) =>
        let i := UInt64.ofNat f.off
        if i.toNat == f.off then ⟨q,i⟩ else ⟨start,0⟩
    if p == step.next then none else scanSites code k step.next (.wire step.val.toNat p :: acc)

private def countSites (code : RoBytes) : Nat → UInt64 → Nat → Option Nat
  | 0, p, n => if p == code.len then some n else none
  | k+1, p, n =>
    let step := withArenaMark p fun start =>
      match aHeader code start with
      | none => ScanStep.mk start 0
      | some (_,_,p) =>
        match CodecBinFast.Cursor.items a32Fixup code p with
        | none => ⟨start,0⟩
        | some (fs,q) => ⟨q,UInt64.ofNat fs.length⟩
    if p == step.next then none else countSites code k step.next (n+step.val.toNat)

private structure StreamSites where
  text : NativeELF.TextBuf
  count : Nat := 0
  fixupsRev : List (Site × Option Nat) := []
  tablesRev : Tables := []

private def startBuf32 (out : LinBuf) (count : Nat) (runtime : List UInt8)
    (names : List (String × Nat)) (symtab : Bool) : Option (LinBuf × NativeELF.TextBuf) := do
  let out ← bufPadTo out codeOff
  let out ← bufAppendBytes out runtime
  let stop := out.len.toNat
  let syms := if symtab then runtimeSymbols stop names [] else []
  return (out,{funcs := Array.replicate count [], symbolsRev := syms, symtab})
where
  runtimeSymbols (stop : Nat) : List (String × Nat) → List Symbol → List Symbol
    | [], acc => acc
    | (name,off) :: rest, acc =>
      let endOff := match rest with
        | [] => stop
        | (_,next) :: _ => codeOff + next
      runtimeSymbols stop rest (⟨name,codeOff + off,endOff - (codeOff + off)⟩ :: acc)

private def beginLayout (rt : LinuxSyscallsArm32.RtBundle) (main count : Nat)
    (symtab : Bool) (far : Array Bool) (out : LinBuf) : Option (LinBuf × StreamSites) := do
  let (out,t) ← startBuf32 out count rt.bytes rt.symbols symtab
  let call : Arm32Fixup := ⟨codeOff + rt.mainCallPatchOff,.call24,.func main⟩
  let island := if far[0]! then some out.len.toNat else none
  let out ← if far[0]! then bufAppendZero out 20 else some out
  return (out,{text := t, count := 1, fixupsRev := [(.known call,island)]})

private def placeChunk (code : RoBytes) (far : Array Bool) (out : LinBuf)
    (st : StreamSites) (h : Header) (tables : Tables) (fs : List Site) :
    Option (LinBuf × StreamSites) := do
  let size := h.payload.size
  if size % 4 != 0 || fs.any (fun f => f.off % 4 != 0 || f.off + 4 > size) ||
      tables.any (fun t => t.1 % 4 != 0 || t.1 + 28 > size) then out.freeThen none else
    let before := out.len.toNat
    let start := front far size st.count before fs
    let some text := st.text.bind h start size | out.freeThen none
    let ts := tables.foldl (fun acc (i,ps) => (start+i,ps) :: acc) st.tablesRev
    let (sites,count,stop) := assign far start size st.count before (start+size) st.fixupsRev fs
    let out ← bufPadTo out start
    let out ← h.payload.append out code
    let out ← bufPadTo out stop
    return (out,⟨text,count,sites,ts⟩)
where
  front (far : Array Bool) (size i pos : Nat) : List Site → Nat
    | [] => pos
    | f :: fs =>
      let n := if far[i]?.getD false && 2*f.off < size then 20 else 0
      front far size (i+1) (pos+n) fs
  assign (far : Array Bool) (start size i left right : Nat)
      (acc : List (Site × Option Nat)) :
      List Site → List (Site × Option Nat) × Nat × Nat
    | [] => (acc,i,right)
    | f :: fs =>
      let site := f.rebase start
      if !(far[i]?.getD false) then
        assign far start size (i+1) left right ((site,none)::acc) fs
      else if 2*f.off < size then
        assign far start size (i+1) (left+20) right ((site,some left)::acc) fs
      else assign far start size (i+1) left (right+20) ((site,some right)::acc) fs

private def maxBlockId (acc : Nat) : List (PC × Nat) → Nat
  | [] => acc
  | ((_, b), _) :: rest => maxBlockId (max acc (b + 1)) rest

private def fillBlockOffs (a : Array Nat) : List (PC × Nat) → Array Nat
  | [] => a
  | ((_, b), off) :: rest => fillBlockOffs (a.setIfInBounds b off) rest

/-- Normalize layout-order `(PC × Nat)` block positions (as returned by
`Phys.a32func`) into dense block-ID order expected by `ChunkStream`/`TextBuf`. -/
def denseBlockOffs (pos : List (PC × Nat)) : List Nat :=
  (fillBlockOffs (Array.replicate (maxBlockId 0 pos) 0) pos).toList

private def placeWrappers (code : RoBytes) (far : Array Bool) (out : LinBuf)
    (st : StreamSites) : List NativeChunk → Option (LinBuf × StreamSites)
  | [] => some (out,st)
  | (id,pos,ts,c) :: ws => do
    let h : Header := ⟨id,denseBlockOffs pos,[],.wrapper c.bytes⟩
    let some (out,st) := placeChunk code far out st h ts (c.fixups.map Site.known) | none
    placeWrappers code far out st ws

private def placeStream (code : RoBytes) (ws : List NativeChunk) (far : Array Bool)
    (out : LinBuf) (st : StreamSites) : Nat → UInt64 → Option (LinBuf × StreamSites)
  | 0, p => if p == code.len then placeWrappers code far out st ws else out.freeThen none
  | k+1, p => do
    let some (h,ts,p) := aHeader code p | out.freeThen none
    let some (n,p) := CodecBinFast.Cursor.natural code p | out.freeThen none
    let some (fs,q) := scanSites code n p [] | out.freeThen none
    let some (out,st) := placeChunk code far out st h ts fs | none
    placeStream code ws far out st k q

private structure StreamMap where
  target : NativeELF32.Target
  layout : Layout
  labels : Labels
  symbols : Array Symbol

private def StreamMap.data (m : StreamMap) (id : Nat) (d : Int) : Option Nat := do
  let span ← (staticSpan m.labels id).toOption
  let addr := Int.ofNat (m.layout.dataAddr span.start) + d
  guard (0 ≤ addr && addr < 2^32)
  return addr.toNat

private def StreamMap.bss (m : StreamMap) (size : Nat) :=
  alignUp (m.layout.dataAddr size) pageSize

private def staticPatches32 (target : NativeELF32.Target) (l : Layout) (labels : Labels)
    (span : Span) (out : LinBuf) : List StaticReloc → Option LinBuf
  | [] => some out
  | sr :: rest => do
    let some (off,val) := (match sr with
      | .fnPtr off fid => do
        let entry ← (pcOff labels (fid,0)).toOption
        return (off,(l.base + entry) ||| target.thumbFuncBit.toNat)
      | .staticPtr off sid d => do
        let t ← (staticSpan labels sid).toOption
        guard (d ≤ t.size)
        return (off,l.dataAddr t.start + d)) | out.freeThen none
    if off + 4 > span.size then out.freeThen none else
      staticPatches32 target l labels span (bufPatch out (span.start + off) (le 4 val)) rest

private def linkStaticsBuf32 (target : NativeELF32.Target) (l : Layout) (labels : Labels)
    (out : LinBuf) : List PhysStatic → Option LinBuf
  | [] => some out
  | s :: ss => do
    let .ok span := staticSpan labels s.id | out.freeThen none
    let out ← bufPadTo out span.start
    let out ← bufAppendBytes out s.bytes
    let some out := withArenaMark out (fun b => staticPatches32 target l labels span b s.relocs) | none
    linkStaticsBuf32 target l labels out ss

private def prepareBuf32 (target : NativeELF32.Target) (out : LinBuf) (t : NativeELF.TextBuf)
    (main : Nat) (ss : List PhysStatic) : Option (LinBuf × StreamMap) := do
  if (lookup t.funcs main).isNone then out.freeThen none else
    let .ok (plan,statics) := planStatics out.len.toNat pageSize ss | out.freeThen none
    let base := if ss.any (fun s => !s.relocs.isEmpty) then 0x10000 else 0
    let l := { plan with base, roAddr := alignUp (base + plan.roOff) (max pageSize plan.roAlign) }
    let labels := t.labels statics
    let out ← linkStaticsBuf32 target l labels out ss
    return (out,⟨target,l,labels,t.symbolsRev.reverse.toArray⟩)

private def streamAddress (m : StreamMap) (runtime : List (String × Nat)) :
    Arm32RelocTarget → Option Nat
  | .func id => (pcOff m.labels (id,0)).toOption.map (m.layout.base + ·)
  | .pc id k => (pcOff m.labels (id,k)).toOption.map (m.layout.base + ·)
  | .static id d => m.data id d
  | .runtime s | .extern _ s => (runtime.lookup s).map (m.layout.base + codeOff + ·)
  | .label _ => none

private def patchAddressBuf (out : LinBuf) (base off addr : Nat) : LinBuf :=
  let d := delta addr (base + off)
  let out := out.setByte (UInt64.ofNat off) (UInt8.ofNat (d >>> 24))
  let out := out.setByte (UInt64.ofNat (off + 4)) (UInt8.ofNat (d >>> 16))
  let out := out.setByte (UInt64.ofNat (off + 8)) (UInt8.ofNat (d >>> 8))
  out.setByte (UInt64.ofNat (off + 12)) (UInt8.ofNat d)

private def linkBranch (m : StreamMap) (runtime : List (String × Nat)) (out : LinBuf)
    (f : Arm32Fixup) (island : Option Nat) : Option (LinBuf × Bool) := do
  let some s := streamAddress m runtime f.target | out.freeThen none
  let p := m.layout.base + f.off
  if let some k := lane f.kind then
    let d := delta s (p - 4*(3-k))
    return (out.setByte (UInt64.ofNat f.off) (UInt8.ofNat (d >>> (8*k))),false)
  if s % 4 != 0 then out.freeThen none else
    match island with
    | some off =>
      let dest := m.layout.base + off
      let .ok bs := branchVeneer s dest | out.freeThen none
      let d := words dest p
      if !Arm32.fits 0x800000 d then out.freeThen none else
        let out := bufPatch out off bs
        return (bufPatch out f.off (le 3 (Arm32.signedBits 0x800000 d)),false)
    | none =>
      let d := words s p
      if !Arm32.fits 0x800000 d then return (out,true)
      return (bufPatch out f.off (le 3 (Arm32.signedBits 0x800000 d)),false)

private def linkBranches (code : RoBytes) (m : StreamMap) (runtime : List (String × Nat))
    (out : LinBuf) (far : Array Bool) (changed : Bool) (i : Nat) :
    List (Site × Option Nat) → Option (LinBuf × Array Bool × Bool)
  | [] => some (out,far,changed)
  | (site,island) :: rest => do
    let (out,mark) ← withArenaMark out fun b =>
      match site.read code with
      | none => b.freeThen none
      | some f => linkBranch m runtime b f island
    let marked := if mark then far.set! i true else far
    linkBranches code m runtime out marked (changed || mark) (i+1) rest

private def tableEntries32 (m : StreamMap) (addr : Nat) (out : LinBuf) : List PC → Option LinBuf
  | [] => some out
  | p :: ps => do
    let .ok off := pcOff m.labels p | out.freeThen none
    let dest := m.layout.base + off
    let d := (dest + 2^32 - addr) % 2^32
    tableEntries32 m addr (out.writeU32LE (UInt32.ofNat d)) ps

private def appendTableBuf32 (m : StreamMap) (out : LinBuf) (targets : List PC) :
    Option (LinBuf × Nat) := do
  if targets.isEmpty then out.freeThen none else
    let pos := alignUp (max m.layout.roOff out.len.toNat) 4
    let out ← bufPadTo out pos
    let out ← out.reserve (UInt64.ofNat (4 * targets.length))
    let addr := m.layout.dataAddr pos
    let out ← tableEntries32 m addr out targets
    return (out,addr)

private def linkTables (m : StreamMap) (out : LinBuf) : Tables → Option LinBuf
  | [] => some out
  | (off,targets) :: rest => do
    let some out := withArenaMark out (fun b => do
      let (b,addr) ← appendTableBuf32 m b targets
      return patchAddressBuf b m.layout.base off addr) | none
    linkTables m out rest

private def linkBss (base bss : Nat) (out : LinBuf) : List (Nat × Nat) → LinBuf
  | [] => out
  | (off,slot) :: rest => linkBss base bss (patchAddressBuf out base (codeOff + off) (bss + slot)) rest

private def writeSym32 (out : LinBuf) (name value size info shndx : Nat) : LinBuf :=
  let out := (out.writeU32LE (UInt32.ofNat name)).writeU32LE (UInt32.ofNat value)
  let out := out.writeU32LE (UInt32.ofNat size)
  out.writeU32LE (UInt32.ofNat (info ||| (shndx <<< 16)))

private def writeSymbols32 (base thumb : Nat) (out : LinBuf) (strx : Nat) : List Symbol → LinBuf
  | [] => out
  | s :: ss =>
    let out := writeSym32 out strx ((base + s.off) ||| thumb) s.size 0x12 1
    writeSymbols32 base thumb out (strx + s.name.utf8ByteSize + 1) ss

private def writeNames32 (out : LinBuf) : List String → Option LinBuf
  | [] => some out
  | s :: ss => do
    let out ← withArenaMark out fun b => bufAppendName b s
    writeNames32 out ss

private def writeSymNames32 (out : LinBuf) : List Symbol → Option LinBuf
  | [] => some out
  | s :: ss => do
    let out ← withArenaMark out fun b => bufAppendName b s.name
    writeSymNames32 out ss

private def writeMapSyms32 (out : LinBuf) (strx : Nat) :
    List (String × Nat × Nat) → LinBuf × Nat
  | [] => (out,strx)
  | (name,val,sec) :: rest =>
    writeMapSyms32 (writeSym32 out strx val 0 0 sec) (strx + name.utf8ByteSize + 1) rest

private def writeBssSyms32 (bss : Nat) (out : LinBuf) (strx idx : Nat) :
    List String → LinBuf × Nat
  | [] => (out,strx)
  | name :: rest =>
    writeBssSyms32 bss (writeSym32 out strx (bss + 4*idx) 4 1 3)
      (strx + name.utf8ByteSize + 1) (idx + 1) rest

private def symbolTables32 (m : StreamMap) (roSize bss symOff : Nat) (out : LinBuf) :
    Option (LinBuf × Nat × Nat) := do
  let l := m.layout
  let out ← bufPadTo out (symOff + 16)
  let mapSyms : List (String × Nat × Nat) :=
    if m.target.machine == 40 then
      [(if m.target.thumbFuncBit then "$t" else "$a", l.base + codeOff, 1)] ++
      (if roSize != 0 then [("$d", l.roAddr, 2)] else [])
    else []
  let syms := m.symbols.toList
  let localCount := 1 + mapSyms.length + NativeELF.bssWords.length
  let totalSyms := mapSyms.length + NativeELF.bssWords.length + m.symbols.size
  let out ← out.reserve (UInt64.ofNat (16 * totalSyms + 1))
  let (out,strx) := writeMapSyms32 out 1 mapSyms
  let (out,strx) := writeBssSyms32 bss out strx 0 NativeELF.bssWords
  let out := writeSymbols32 l.base m.target.thumbFuncBit.toNat out strx syms
  let strOff := out.len.toNat
  let out ← writeNames32 (out.push 0) (mapSyms.map Prod.fst)
  let out ← writeNames32 out NativeELF.bssWords
  let out ← writeSymNames32 out syms
  return (out,strOff,localCount)

private def header32 (m : StreamMap) (roSize bss shOff count : Nat) : List UInt8 :=
  let l := m.layout
  let loadAlign := if l.base == 0 then max pageSize l.roAlign else pageSize
  let seg := fun kind flags off addr filesz memsz align =>
    [kind,off,addr,addr,filesz,memsz,flags,align].flatMap (le 4)
  ([0x7f,69,76,70,1,1,1] : List UInt8) ++ le 9 0 ++
  le 2 (if l.base == 0 then 3 else 2) ++ le 2 m.target.machine ++ le 4 1 ++
  le 4 ((l.base + codeOff) ||| m.target.thumbFuncBit.toNat) ++
  le 4 52 ++ le 4 shOff ++ le 4 m.target.flags ++
  le 2 52 ++ le 2 32 ++ le 2 (if roSize == 0 then 3 else 4) ++
  le 2 40 ++ le 2 count ++ le 2 (count-1) ++
  seg 1 5 0 l.base l.textEnd l.textEnd loadAlign ++
  (if roSize == 0 then [] else seg 1 4 l.roOff l.roAddr roSize roSize pageSize) ++
  seg 1 6 0 bss 0 (4 * NativeELF.bssWords.length) pageSize ++ seg 0x6474e551 6 0 0 0 0 16

private def shdr32 (name kind flags addr off size align : Nat)
    (linkIdx info stride : Nat := 0) : List UInt8 :=
  [name,kind,flags,addr,off,size,linkIdx,info,align,stride].flatMap (le 4)

private def finishBuf32 (m : StreamMap) (out : LinBuf) : Option LinBuf := do
  let l := m.layout
  let size := out.len.toNat
  let roSize := size - l.roOff
  let bss := m.bss size
  let bssBytes := 4 * NativeELF.bssWords.length
  if bss + bssBytes > 2^32 then out.freeThen none else
    let roOff := if roSize == 0 then l.textEnd else l.roOff
    let symOff := alignUp size 4
    let headers := shdr32 1 1 6 (l.base+codeOff) codeOff (l.textEnd-codeOff) 4 ++
      shdr32 7 1 2 l.roAddr roOff roSize l.roAlign ++
      shdr32 15 8 3 bss symOff bssBytes 4
    let names := "\x00.text\x00.rodata\x00.bss\x00"
    let (out,extra,names) ← if m.symbols.isEmpty then pure (out,[],names) else do
      let (out,strOff,firstGlobal) ← symbolTables32 m roSize bss symOff out
      let strEnd := out.len.toNat
      let ex := shdr32 names.utf8ByteSize 2 0 0 symOff (strOff - symOff) 4 5 firstGlobal 16 ++
        shdr32 (names.utf8ByteSize + 8) 3 0 0 strOff (strEnd - strOff) 1
      pure (out,ex,names ++ ".symtab\x00.strtab\x00")
    let nameOff := out.len.toNat
    let last := shdr32 names.utf8ByteSize 3 0 0 nameOff (names.utf8ByteSize + 10) 1
    let out ← bufAppendStr out (names ++ ".shstrtab\x00")
    let shOff := alignUp out.len.toNat 4
    let out ← bufPadTo out (shOff + 40)
    let out ← bufAppendBytes out (headers ++ extra ++ last)
    let count := if m.symbols.isEmpty then 5 else 7
    return bufPatch out 0 (header32 m roSize bss shOff count)

private def layoutLoop (main : FuncId) (ss : List PhysStatic) (code : RoBytes)
    (n : Nat) (ws : List NativeChunk) (symtab : Bool) (out : LinBuf) (far : Array Bool) :
    Nat → Option LinBuf
  | 0 => out.freeThen none
  | k+1 => do
    let rt := LinuxSyscallsArm32.nativeBundle
    let (out,st) ← beginLayout rt main (n+ws.length) symtab far out
    let (out,st) ← placeStream code ws far out st n 0
    let (out,m) ← prepareBuf32 ⟨40,0x05000000,false⟩ out st.text main ss
    let (out,marked,changed) ← linkBranches code m rt.symbols out far false 0 st.fixupsRev.reverse
    if changed then layoutLoop main ss code n ws symtab out.clear marked k else
      let some out := linkTables m out st.tablesRev.reverse | none
      let bss := m.bss out.len.toNat
      let out := linkBss m.layout.base bss out LinuxSyscallsArm32.nativeBssSites
      finishBuf32 m out

/-- Streaming ARMv6 Linux ELF32 linker reusing a single output LinBuf.
Byte-for-byte identical to `emitArm32`. -/
def emitNativeProgArm32Stream (main : FuncId) (statics : List PhysStatic) (code : RoBytes)
    (funcCount : Nat) (wrappers : List NativeChunk) (emitSymtab : Bool) : Option LinBuf := do
  guard (funcCount ≤ code.len.toNat)
  let count ← countSites code funcCount 0 1
  let count := wrappers.foldl (fun n (_,_,_,c) => n + c.fixups.length) count
  let out ← LinBuf.alloc (max 65536 code.len)
  layoutLoop main statics code funcCount wrappers emitSymtab out (Array.replicate count false) (count+1)

end Stream

end Elf32Linux
end LambekOracles
