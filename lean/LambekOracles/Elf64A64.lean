import LambekBackend.SeedAArch64
import LinuxSyscallsA64
import LambekOracles.Elf64

/-! Standalone Linux AArch64 images. The kernel maps the load segments and
enters _start. There is no interpreter or startup relocation pass, so an
absolute pointer in static data requires a fixed address. -/

namespace LambekOracles
open LambekSpec LambekBackend Elf64Common

namespace Elf64A64

private def page := 0x10000

private def runtimeOff (name : String) : Result Nat := do
  let some off := LinuxSyscallsA64.lookupSymbol name | throw s!"unknown runtime symbol {name}"
  return textOff + off

private structure Image where
  layout : Layout
  labels : Labels
  bytes : ByteArray
  sites : Array A64Fixup
  symbols : Array Symbol

private def toPhysStatics (ss : List A64Static) : List PhysStatic :=
  ss.map fun s => PhysStatic.mk s.id s.align s.bytes s.relocs

/-- Bind byte offsets. Keep the two segments disjoint even on 64 KiB kernels. -/
private def assemble (p : A64Prog) (symtab : Bool) : Result Image := do
  let rt := LinuxSyscallsA64.rtBundle
  let mut bytes := appendBytes (padTo .empty textOff) rt.bytes
  let mut symbols := #[]
  if symtab then
    for stub in LinuxSyscallsA64.rtStubs do
      let off ← runtimeOff stub.name
      symbols := symbols.push (Symbol.mk stub.name off stub.bytes.length)
  let mut sites : Array A64Fixup := #[⟨textOff + rt.mainCallPatchOff, .branch26, .func p.main⟩]
  let mut funcs : Index := Array.replicate p.funcs.length []
  let mut pcs := #[]
  for f in p.funcs do
    let start := bytes.size
    bytes := appendBytes bytes f.chunk.bytes
    let size := bytes.size - start
    if size == 0 || size % 4 != 0 then throw s!"invalid function size for {f.id}"
    let idx := pcs.size
    pcs := pcs.push start
    funcs ← bindId funcs f.id ⟨idx, 1⟩ "function"
    for site in f.chunk.fixups do
      if site.off % 4 != 0 || site.off + 4 > size then throw s!"invalid fixup site in {f.id}"
      sites := sites.push { site with off := start + site.off }
    if symtab then symbols := symbols.push ⟨s!"fn_{f.id}", start, size⟩
  if (lookup funcs p.main).isNone then throw s!"unknown main {p.main}"
  let (layout, statics) ← planStatics bytes.size page (toPhysStatics p.statics)
  return ⟨layout, ⟨funcs, pcs, statics⟩, bytes, sites, symbols⟩

private def address (l : Layout) (labels : Labels) (target : A64RelocTarget) : Result Nat := do
  match target with
  | .func fid => return l.base + (← pcOff labels (fid, 0))
  | .runtime name | .extern _ name => return l.base + (← runtimeOff name)
  | .static id delta =>
    let s ← staticSpan labels id
    let addr := Int.ofNat (l.dataAddr s.start) + delta
    if addr < 0 then throw "negative static address"
    return addr.toNat
  | .label _ | .pc .. => throw "unresolved local AArch64 target"

private def signedField (half : Nat) (d : Int) : Result Nat :=
  if A64.fits half d then .ok (A64.signedBits half d)
  else .error "AArch64 relocation out of range"

/-- Branch sites are word-aligned, so dividing both addresses before
subtracting gives the signed word displacement without signed division.
ADRP always uses 4 KiB pages. Any Linux load bias cancels in the page
difference and leaves the ADD immediate unchanged. -/
private def relocate (kind : A64FixupKind) (word s p : Nat) : Result Nat := do
  match kind with
  | .branch26 | .cond19 =>
    if s % 4 != p % 4 then throw "unaligned AArch64 branch"
    let d := Int.ofNat (s / 4) - Int.ofNat (p / 4)
    if kind == .branch26 then return patchBranch26 word (← signedField 33554432 d)
    return patchCond19 word (← signedField 262144 d)
  | .adrp21 =>
    let d := Int.ofNat (s / 4096) - Int.ofNat (p / 4096)
    return patchAdrp21 word (← signedField 1048576 d)
  | .addLo12 => return patchAddLo12 word (s % 4096)

private def link (l : Layout) (labels : Labels) (buf : ByteArray)
    (sites : Array A64Fixup) : Result ByteArray := do
  let mut bytes := buf
  for site in sites do
    let s ← address l labels site.target
    let i := site.off
    let word := decodeBytesNat [bytes[i]!, bytes[i+1]!, bytes[i+2]!, bytes[i+3]!]
    let patched ← relocate site.kind word s (l.base + i)
    bytes := patch bytes i (le 4 patched)
  return bytes

end Elf64A64

open Elf64A64 in
/-- Link freestanding AArch64 code as ET_DYN unless a static pointer requires
ET_EXEC at 0x400000. Neither format needs a dynamic linker. -/
def emitElf64A64 (prog : A64Prog) (emitSymtab : Bool := true) : Except String ByteArray := do
  let ⟨layout, labels, text, sites, symbols⟩ ← assemble prog emitSymtab
  let buf ← linkStatics layout labels text (toPhysStatics prog.statics)
  let buf ← link layout labels buf sites
  return finishSeed 183 page page layout buf symbols

namespace Elf64A64

/-- Out-of-line, position-independent veneer. Keep the original BL, B,
B.cond or CB[N]Z at the caller. BR preserves both NZCV and the link set
by BL, so returning skips the veneer and resumes at the original PC + 4. -/
def branchVeneer (target pc : Nat) : Except String (List UInt8) := do
  if target % 4 != 0 || pc % 4 != 0 then throw "unaligned AArch64 branch"
  let pages := Int.ofNat (target / 4096) - Int.ofNat (pc / 4096)
  encodeWords [.adrp (.reg .x16) pages,
    .addImm .w64 (.reg .x16) (.reg .x16) (target % 4096) false, .br .x16]

private def nativeAddress (m : NativeELF.Map) (target : A64RelocTarget) : Result Nat := do
  match target with
  | .func id => m.func id
  | .runtime name | .extern _ name =>
    let some off := LinuxSyscallsA64.lookupNativeSymbol name
      | throw s!"unknown runtime symbol {name}"
    return m.base + NativeELF.codeOff + off
  | .static id delta => m.data id delta
  | .label _ | .pc .. => throw "unresolved local AArch64 target"

private def needsVeneer (kind : A64FixupKind) (s p : Nat) : Bool :=
  let d := Int.ofNat (s / 4) - Int.ofNat (p / 4)
  match kind with
  | .branch26 => !decide (A64.fits 33554432 d)
  | .cond19 => !decide (A64.fits 262144 d)
  | _ => false

private structure NativeSite where
  fixup : A64Fixup
  veneer : Option Nat

-- Keep islands outside the chunks. Local branches already resolved by
-- the encoder must retain their exact PC differences.
private def reserve (t : NativeELF.Text) : NativeELF.Text :=
  { t with bytes := padTo t.bytes (t.bytes.size + 12) }

abbrev NativeChunk := FuncId × List (PC × Nat) × List Nat × List (Nat × List PC) × A64Chunk

private structure NativeSites where
  fixups : Array NativeSite
  bss : Array (Nat × Nat)
  tables : Array (Nat × List PC)

private def placeNative (main : FuncId) (funcs : List NativeChunk) (symtab : Bool)
    (far : Array Bool) : Result (NativeELF.Text × NativeSites) := do
  let rt := LinuxSyscallsA64.nativeBundle
  let mut t := NativeELF.start funcs.length rt.bytes rt.symbols symtab
  let call : A64Fixup := ⟨NativeELF.codeOff + rt.mainCallPatchOff, .branch26, .func main⟩
  let mut sites : Array NativeSite := #[⟨call, if far[0]! then some t.bytes.size else none⟩]
  if far[0]! then t := reserve t
  let mut bss := (LinuxSyscallsA64.nativeBssSites.map fun (p, slot) =>
    (NativeELF.codeOff + p, slot)).toArray
  let mut tables := #[]
  for (id, positions, maskSites, jumpTables, chunk) in funcs do
    let size := chunk.bytes.length
    if size == 0 || size % 4 != 0 then throw s!"invalid function size for {id}"
    let mut before := t.bytes.size
    let mut index := sites.size
    for site in chunk.fixups do
      if site.off % 4 != 0 || site.off + 4 > size then throw s!"invalid fixup site in {id}"
      if far[index]! && 2 * site.off < size then t := reserve t
      index := index + 1
    let start := t.bytes.size
    t ← NativeELF.addFunc t id chunk.bytes positions
    for off in maskSites do
      if off % 4 != 0 || off + 8 > size then throw s!"invalid feature load in {id}"
      bss := bss.push (start + off, 0)
    for (off, targets) in jumpTables do
      if off % 4 != 0 || off + 20 > size then throw s!"invalid jump table in {id}"
      tables := tables.push (start + off, targets)
    for site in chunk.fixups do
      let mut island := none
      if far[sites.size]! then
        if 2 * site.off < size then
          island := some before
          before := before + 12
        else
          island := some t.bytes.size
          t := reserve t
      sites := sites.push ⟨{ site with off := start + site.off }, island⟩
  return (t, ⟨sites, bss, tables⟩)

private def wordAt (bytes : ByteArray) (i : Nat) :=
  decodeBytesNat [bytes[i]!, bytes[i+1]!, bytes[i+2]!, bytes[i+3]!]

-- Patch only immediate fields. ADRP keeps Rd, and the second word keeps
-- both register fields. ADD counts bytes and the 64-bit LDR/STR count words.
private def pagePair (bytes : ByteArray) (base off addr scale : Nat) : Result ByteArray := do
  if addr % scale != 0 then throw "unaligned AArch64 page offset"
  let hi ← relocate .adrp21 (wordAt bytes off) addr (base + off)
  let lo := patchAddLo12 (wordAt bytes (off + 4)) ((addr % 4096) / scale)
  return patch bytes off (le 4 hi ++ le 4 lo)

private def linkNative (m : NativeELF.Map) (buf : ByteArray) (sites : NativeSites)
    (far : Array Bool) : Result (ByteArray × Array Bool × Bool) := do
  let mut bytes := buf
  let mut marked := far
  let mut changed := false
  for h : i in [:sites.fixups.size] do
    let ⟨site, island⟩ := sites.fixups[i]
    let target ← nativeAddress m site.target
    let p := m.base + site.off
    if island.isNone && needsVeneer site.kind target p then
      marked := marked.set! i true
      changed := true
      continue
    let mut dest := target
    if let some off := island then
      dest := m.base + off
      bytes := patch bytes off (← branchVeneer target dest)
    let j := site.off
    let word := wordAt bytes j
    bytes := patch bytes j (le 4 (← relocate site.kind word dest p))
  if changed then return (bytes, marked, true)
  for (off, targets) in sites.tables do
    let (buf, addr) ← m.appendTable bytes targets
    bytes ← pagePair buf m.base off addr 1
  -- The final table can push .bss onto a new load granule.
  let mask := m.maskAddr bytes.size
  for (off, slot) in sites.bss do
    bytes ← pagePair bytes m.base off (mask + slot) 8
  return (bytes, marked, false)

open NativeELF in
/-- Each new island marks a previously direct branch. At most one extra
layout per branch is needed, including a possible long call from _start. -/
def emitNativeChunks (main : FuncId) (statics : List PhysStatic) (funcs : List NativeChunk)
    (emitSymtab : Bool) : Except String ByteArray := do
  let mut count := 1
  for (_, _, _, _, chunk) in funcs do count := count + chunk.fixups.length
  let mut far := Array.replicate count false
  for _ in [:count + 1] do
    let (t, sites) ← placeNative main funcs emitSymtab far
    let (m, buf) ← prepare t main statics .aarch64
    let (bytes, marked, changed) ← linkNative m buf sites far
    if !changed then return finishImage m bytes
    far := marked
  throw "AArch64 branch layout did not converge"

def emitNativeElf64 (prog : A64Prog) (emitSymtab : Bool := true) : Except String ByteArray :=
  let statics := prog.statics.map fun s => PhysStatic.mk s.id s.align s.bytes s.relocs
  let funcs := prog.funcs.map fun f => (f.id, [((f.id, 0), 0)], [], [], f.chunk)
  emitNativeChunks prog.main statics funcs emitSymtab

end Elf64A64

def emitNativeElf64A64 (prog : A64Prog) (emitSymtab : Bool := true) : Except String ByteArray :=
  Elf64A64.emitNativeElf64 prog emitSymtab

/-- Link already relaxed native chunks with the packet runtime. NativeELF
chooses the 64 KiB load granule and places the feature mask in zero-fill. -/
def emitNativeProgA64 (main : FuncId) (statics : List PhysStatic)
    (funcs : List Elf64A64.NativeChunk) (emitSymtab : Bool := true) : Except String ByteArray :=
  Elf64A64.emitNativeChunks main statics funcs emitSymtab

namespace Elf64A64
open LambekStd NativeELF ChunkStream

-- A streamed site needs just its instruction offset and a cursor into
-- the immutable operand stream. Decode targets inside the patch's mark.
inductive Site where
  | wire (off : Nat) (pos : UInt64)
  | known (fixup : A64Fixup)

def Site.off : Site → Nat
  | .wire i _ => i
  | .known f => f.off

def Site.rebase (start : Nat) : Site → Site
  | .wire i p => .wire (start+i) p
  | .known f => .known { f with off := start + f.off }

def Site.read (code : RoBytes) : Site → Option A64Fixup
  | .wire i p => do
    let (f,_) ← aFixup code p
    return { f with off := i }
  | .known f => some f

-- Dedicated scalar pair so arena mark promotion never forces shared
-- `UInt64 × UInt64` tuples (stored inside lists/tables) into register packs.
private structure ScanStep where
  next : UInt64
  val : UInt64

private def scanSites (code : RoBytes) : Nat → UInt64 → List Site → Option (List Site × UInt64)
  | 0, p, acc => some (acc.reverse,p)
  | k+1, p, acc =>
    let step := withArenaMark p fun start =>
      match aFixup code start with
      | none => ScanStep.mk start 0
      | some (f,q) =>
        let i := UInt64.ofNat f.off
        if i.toNat == f.off then ⟨q,i⟩ else ⟨start,0⟩
    if p == step.next then none else scanSites code k step.next (.wire step.val.toNat p :: acc)

-- Both AArch64 formats use the same chunk order and site validation.
-- Mach-O leaves branching to ld, so its veneer bitmap is empty.
structure StreamSites where
  text : TextBuf
  count : Nat := 0
  fixupsRev : List (Site × Option Nat) := []
  bssRev : List (Nat × Nat) := []
  tablesRev : Tables := []
  localsRev : List (FuncId × Nat) := []

private def placeChunk (code : RoBytes) (far : Array Bool) (out : LinBuf)
    (st : StreamSites) (h : Header) (tables : Tables) (fs : List Site) :
    Option (LinBuf × StreamSites) := do
  let size := h.payload.size
  if size % 4 != 0 || fs.any (fun f => f.off % 4 != 0 || f.off + 4 > size) ||
      h.masks.any (fun i => i % 4 != 0 || i + 8 > size) ||
      tables.any (fun t => t.1 % 4 != 0 || t.1 + 20 > size) then out.freeThen none else
    let before := out.len.toNat
    let start := front far size st.count before fs
    let some text := st.text.bind h start size | out.freeThen none
    let bss := h.masks.foldl (fun acc i => (start+i,0) :: acc) st.bssRev
    let ts := tables.foldl (fun acc (i,ps) => (start+i,ps) :: acc) st.tablesRev
    let locals := if far.isEmpty then (h.id,start) :: st.localsRev else []
    let (sites,count,stop) := assign far start size st.count before (start+size) st.fixupsRev fs
    let out ← bufPadTo out start
    let out ← h.payload.append out code
    let out ← bufPadTo out stop
    return (out,⟨text,count,sites,bss,ts,locals⟩)
where
  front (far : Array Bool) (size i pos : Nat) : List Site → Nat
    | [] => pos
    | f :: fs =>
      let n := if far[i]?.getD false && 2*f.off < size then 12 else 0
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
        assign far start size (i+1) (left+12) right ((site,some left)::acc) fs
      else assign far start size (i+1) left (right+12) ((site,some right)::acc) fs

private def placeWrappers (code : RoBytes) (far : Array Bool) (out : LinBuf)
    (st : StreamSites) : List NativeChunk → Option (LinBuf × StreamSites)
  | [] => some (out,st)
  | (id,pos,ms,ts,c) :: ws => do
    let h : Header := ⟨id,pos.map Prod.snd,ms,.wrapper c.bytes⟩
    let some (out,st) := placeChunk code far out st h ts (c.fixups.map Site.known) | none
    placeWrappers code far out st ws

def placeStream (code : RoBytes) (ws : List NativeChunk) (far : Array Bool)
    (out : LinBuf) (st : StreamSites) : Nat → UInt64 → Option (LinBuf × StreamSites)
  | 0, p => if p == code.len then placeWrappers code far out st ws else out.freeThen none
  | k+1, p => do
    let some (h,ts,p) := aHeader code p | out.freeThen none
    let some (n,p) := CodecBinFast.Cursor.natural code p | out.freeThen none
    let some (fs,q) := scanSites code n p [] | out.freeThen none
    let some (out,st) := placeChunk code far out st h ts fs | none
    placeStream code ws far out st k q

-- Discard even the decoded metadata at each count step. Only scalars
-- cross the mark, and the payload itself is skipped in constant time.
private def countSites (code : RoBytes) : Nat → UInt64 → Nat → Option Nat
  | 0, p, n => if p == code.len then some n else none
  | k+1, p, n =>
    let step := withArenaMark p fun start =>
      match aHeader code start with
      | none => ScanStep.mk start 0
      | some (_,_,p) =>
        match CodecBinFast.Cursor.items aFixup code p with
        | none => ⟨start,0⟩
        | some (fs,q) => ⟨q,UInt64.ofNat fs.length⟩
    if p == step.next then none else countSites code k step.next (n+step.val.toNat)

private def beginLayout (rt : LinuxSyscallsA64.RtBundle) (main count : Nat) (symtab : Bool) (far : Array Bool)
    (out : LinBuf) : Option (LinBuf × StreamSites) := do
  let (out,t) ← startBuf out count rt.bytes rt.symbols symtab
  let call : A64Fixup := ⟨codeOff + rt.mainCallPatchOff,.branch26,.func main⟩
  let island := if far[0]! then some out.len.toNat else none
  let bss := LinuxSyscallsA64.nativeBssSites.map fun (p,slot) => (codeOff+p,slot)
  let out ← if far[0]! then bufAppendZero out 12 else some out
  return (out,{text := t, count := 1, fixupsRev := [(.known call,island)], bssRev := bss.reverse})

private def patchDirect (m : Map) (out : LinBuf) (site : A64Fixup) (addr : Nat) :
    Option LinBuf := do
  let word := bufReadU32LE out site.off
  let .ok v := relocate site.kind word addr (m.base + site.off) | out.freeThen none
  return bufPatch out site.off (le 4 v)

private def patchBranch (m : Map) (out : LinBuf) (site : A64Fixup) (target : Nat) :
    Option Nat → Option LinBuf
  | none => patchDirect m out site target
  | some off => do
    let dest := m.base + off
    let .ok bs := branchVeneer target dest | out.freeThen none
    patchDirect m (bufPatch out off bs) site dest

-- Resolve runtime calls against the already assembled symbol table. Keep
-- relocation arithmetic and instruction bytes inside the per-site mark.
private def linkBranch (m : Map) (runtime : List (String × Nat)) (out : LinBuf)
    (site : A64Fixup) (island : Option Nat) : Option (LinBuf × Bool) := do
  let some target := (match site.target with
    | .runtime s | .extern _ s => (runtime.lookup s).map (m.base + codeOff + ·)
    | _ => (nativeAddress m site.target).toOption) | out.freeThen none
  if island.isNone && needsVeneer site.kind target (m.base + site.off) then
    return (out,true)
  let out ← patchBranch m out site target island
  return (out,false)

private def linkBranches (code : RoBytes) (m : Map) (runtime : List (String × Nat)) (out : LinBuf)
    (far : Array Bool) (changed : Bool) (i : Nat) :
    List (Site × Option Nat) → Option (LinBuf × Array Bool × Bool)
  | [] => some (out,far,changed)
  | (site,island) :: rest => do
    let (out,mark) ← withArenaMark out fun b =>
      match site.read code with
      | none => b.freeThen none
      | some f => linkBranch m runtime b f island
    let marked := if mark then far.set! i true else far
    linkBranches code m runtime out marked (changed || mark) (i+1) rest

private def pagePairBuf (out : LinBuf) (base off addr scale : Nat) : Option LinBuf := do
  if addr % scale != 0 then out.freeThen none else
    let word := bufReadU32LE out off
    let .ok hi := relocate .adrp21 word addr (base + off) | out.freeThen none
    let lo := patchAddLo12 (bufReadU32LE out (off+4)) ((addr % 4096) / scale)
    return bufPatch out off (le 4 hi ++ le 4 lo)

private def linkTables (m : Map) (out : LinBuf) : Tables → Option LinBuf
  | [] => some out
  | (off,targets) :: rest => do
    let some out := withArenaMark out (fun b => do
      let (b,addr) ← m.appendTableBuf b targets
      pagePairBuf b m.base off addr 1) | none
    linkTables m out rest

private def linkBss (base mask : Nat) (out : LinBuf) : List (Nat × Nat) → Option LinBuf
  | [] => some out
  | (off,slot) :: rest => do
    let some out := withArenaMark out (fun b => pagePairBuf b base off (mask + slot) 8) | none
    linkBss base mask out rest

private def layoutLoop (main : FuncId) (ss : List PhysStatic) (code : RoBytes)
    (n : Nat) (ws : List NativeChunk) (symtab : Bool) (out : LinBuf) (far : Array Bool) :
    Nat → Option LinBuf
  | 0 => out.freeThen none
  | k+1 => do
    let rt := LinuxSyscallsA64.nativeBundle
    let (out,st) ← beginLayout rt main (n+ws.length) symtab far out
    let (out,st) ← placeStream code ws far out st n 0
    let (out,m) ← prepareBuf out st.text main ss .aarch64
    let (out,marked,changed) ← linkBranches code m rt.symbols out far false 0 st.fixupsRev.reverse
    if changed then layoutLoop main ss code n ws symtab out.clear marked k else
      let some out := linkTables m out st.tablesRev.reverse | none
      let mask := m.maskAddr out.len.toNat
      let some out := linkBss m.base mask out st.bssRev.reverse | none
      finishImageBuf m out

end Elf64A64

open LambekStd Elf64A64 in
/-- Layout retries grow the set of far branches and reuse the output cell. -/
def emitNativeProgA64Stream (main : FuncId) (statics : List PhysStatic) (code : RoBytes)
    (funcCount : Nat) (wrappers : List NativeChunk) (emitSymtab : Bool) : Option LinBuf := do
  guard (funcCount ≤ code.len.toNat)
  let count ← countSites code funcCount 0 1
  let count := wrappers.foldl (fun n (_,_,_,_,c) => n + c.fixups.length) count
  let out ← LinBuf.alloc (max 65536 code.len)
  layoutLoop main statics code funcCount wrappers emitSymtab out (Array.replicate count false) (count+1)

end LambekOracles
