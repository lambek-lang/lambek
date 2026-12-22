import LambekX86Proof.ValFlatInstr

/-! Binding the flattened blocks to entry-relative offsets. A site is either
closed or still names a symbolic target, so forward edges need no guessed PC. -/
namespace LambekX86Proof
open LambekBackend
open LambekSpec hiding Instr
open _root_.X86 (Instr Byte Bits)

inductive FlatOp where
  | fixed (i : Instr)
  | rel (op : LambekBackend.X86.RelOp) (target : RelocTarget)

structure FlatSite where
  off : Nat
  len : Nat
  op : FlatOp

structure FlatFunc where
  native : NativeFunc
  start : Nat
  stop : Nat
  labels : List (BlockId × Nat)
  sites : List FlatSite

namespace Flat

def headroom : Nat := 24

/-- A short branch inside a template must land at an instruction boundary
with the same number of outstanding temporary pushes. The end is a legal
target. Frame saves are handled by the enclosing function. -/
def transientOK (code : LambekBackend.X86.Code) : Bool := Id.run do
  let mut depth := 0
  let mut off := 0
  let mut points := []
  let mut edges := []
  for a in code do
    points := (off,depth) :: points
    off := off + a.bytes.length
    match a with
    | .stack false _ =>
      depth := depth + 8
      if depth > headroom then return false
    | .stack true _ =>
      if depth < 8 then return false
      depth := depth - 8
    | .jne d | .jmpShort d =>
      let dest := Int.ofNat off + d.toBitVec.toInt
      if dest < 0 then return false
      edges := (dest.toNat,depth) :: edges
    | _ => pure ()
  return depth == 0 && edges.all ((off,0) :: points).contains

abbrev Template := List (Nat × FlatOp)

def atoms (xs : LambekBackend.X86.Code) : Option Template :=
  xs.mapM fun a => do return (a.bytes.length, .fixed (← atom a))

def template : NativeInstr → Option Template
  | .x p => do
    guard (LambekBackend.X86.valid none p)
    let c := LambekBackend.X86.lower none p
    guard c.fieldsFit
    match c with
    | .scalar (.plain xs) =>
      match p with
      | .pushReg .rbp | .popReg .rbp | .enterFrame .. => pure ()
      | _ => guard (transientOK xs)
      atoms xs
    | .scalar (.rel k t pre post) =>
      guard (transientOK pre && transientOK post)
      return (← atoms pre) ++ [(k.bytes.length + 4, .rel k t)] ++ (← atoms post)
    | .vector _ => none
  | .xv x => do return [((encodeVecX86 x).length, .fixed (← extra x))]
  -- RawStart fixes all caps to false. Only the runtime may probe features.
  | .xFeatLoad _ => none
  | .align16 | .dep .. => some []
  | .barrier k => if Phys.emptyBarrier .x86_64 k then some [] else none
  | _ => none

def pad (n : Nat) : Template := List.replicate n (1,.fixed (.move .nop))

/-- The runtime and function starts have the same residue modulo 16.
Loop headers, in contrast, are aligned relative to the ELF entry. -/
def blockCode (off : Nat) (b : NativeBlock) : Option (Nat × Template) := do
  let n := match b.code with | .align16 :: _ => Phys.pad16 off | _ => 0
  guard (!b.code.tail.any (fun | .align16 => true | _ => false))
  return (n, (← b.code.mapM template).flatten)

def siteLen (text : Array Byte) (off n : Nat) (op : FlatOp) : Nat :=
  match op, text[off]? with
  | .rel .jmp (.pc _), some b => if b == 0xeb then 2 else n
  | .rel (.jcc _) (.pc _), some b => if b.toNat / 16 == 7 then 2 else n
  | _, _ => n

def place (text : Array Byte) (off : Nat) (rev : List FlatSite) (xs : Template) :=
  xs.foldl (fun (pos,sites) (n,op) =>
    let len := siteLen text pos n op
    (pos + len, FlatSite.mk pos len op :: sites)) (off,rev)

def layoutFunc (text : Array Byte) (start : Nat) (f : NativeFunc) : Option FlatFunc := do
  let ids := f.blocks.map NativeBlock.id
  guard (ids.head? == some 0 && Verify.unique ids)
  let mut labels := []
  let mut rev := []
  let mut off := start
  for b in f.blocks do
    let (n,code) ← blockCode off b
    labels := (b.id,off+n) :: labels
    (off,rev) := place text off rev (pad n ++ code)
  guard (start < off && labels.lookup 0 == some start && labels.all (fun (_,k) => k < off))
  let (stop,sites) := place text off rev (pad (Phys.pad16 (off-start)))
  return ⟨f,start,stop,labels.reverse,sites.reverse⟩

def userStart := LinuxSyscalls.nativeBundle.bytes.length

def layoutFrom (v : ElfView) (text : Array Byte) : Nat → List NativeFunc → Option (List FlatFunc)
  | off, [] =>
    if v.entryOff + off == v.textEnd && v.textBytes.length == v.textEnd && off < 2^31
    then some [] else none
  | off, f :: fs => (layoutFunc text off f).bind fun g =>
    (layoutFrom v text g.stop fs).map (g :: ·)

def layoutFuncs (v : ElfView) (p : NativePhysProg) : Option (List FlatFunc) :=
  layoutFrom v (v.textBytes.drop v.entryOff).toArray userStart p.funcs

/-- Contiguous coverage up to the exact end of the executable segment. -/
inductive Placed (v : ElfView) (text : Array Byte) : Nat → List NativeFunc → List FlatFunc → Prop
  | done {off} (last : v.entryOff + off = v.textEnd) : Placed v text off [] []
  | next {off f fs g gs} (here : layoutFunc text off f = some g)
      (rest : Placed v text g.stop fs gs) : Placed v text off (f :: fs) (g :: gs)

theorem layoutFrom_placed {v text off fs gs} (h : layoutFrom v text off fs = some gs) :
    Placed v text off fs gs := by
  induction fs generalizing off gs with
  | nil =>
    simp only [layoutFrom, Option.ite_none_right_eq_some, Bool.and_eq_true, beq_iff_eq,
      Option.some.injEq] at h
    obtain ⟨⟨⟨last,_⟩,_⟩, rfl⟩ := h
    exact .done last
  | cons f fs ih =>
    simp only [layoutFrom, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨g, here, rest, more, rfl⟩ := h
    exact .next here (ih more)

end Flat

def FlatFunc.target (f : FlatFunc) (p : PC) : Option Nat := do
  guard (p.1 == f.native.id)
  f.labels.lookup p.2

structure FlatLayout where
  funcs : List FlatFunc
  mainOff : Nat
  roOff : Nat
  roAddr : Nat
  heap : RawHeap
  tables : List (Nat × Nat)
  roBytes : List Byte

namespace Flat

def origin (v : ElfView) := v.baseVaddr + v.entryOff

/-- Only the runtime calls emitted for Solo have entry proofs. -/
def stub : String → Option Nat
  | "rt_exit" => some 318
  | "rt_alloc_aligned" => some 327
  | "rt_free_cell" => some 426
  | "rt_io_emit" => some 447
  | _ => none

def address (v : ElfView) (l : FlatLayout) (f : FlatFunc) (off : Nat) :
    RelocTarget → Option Int
  | .pc p => do return Int.ofNat (origin v + (← f.target p))
  | .func id => do return Int.ofNat (← l.heap.codeAddrs.lookup id)
  | .static id d => do
    let b ← l.heap.getBlock (← l.heap.staticLocs.lookup id)
    return Int.ofNat b.baseAddr + d
  | .runtime s | .extern _ s => do return Int.ofNat (origin v + (← stub s))
  | .jmpTable _ => do return Int.ofNat (← l.tables.lookup off)

def resolve (v : ElfView) (l : FlatLayout) (f : FlatFunc) (s : FlatSite) : Option Instr := do
  let next := s.off + s.len
  match s.op with
  | .fixed i => return i
  | .rel k t =>
    let d := (← address v l f s.off t) - Int.ofNat (origin v + next)
    guard (LambekBackend.X86.fits32 d)
    let disp := Bits.ofInt 64 d
    match k with
    | .lea r => return .move (.lea .b64 (reg r) ⟨.ds,.rip,disp,.b64⟩)
    | .call => return .branch (.call .b64 disp)
    | .jmp => return .branch (.jmp .b64 disp)
    | .jcc c => return .branch (.jcc (cond c) .b64 disp)

/-- Entries are relative to the table base, even after the first word. -/
def tableBytes (v : ElfView) (f : FlatFunc) (base : Nat) (ts : List PC) :
    Option (List Byte) := do
  guard (!ts.isEmpty)
  let words ← ts.mapM fun t => do
    let d := Int.ofNat (origin v + (← f.target t)) - Int.ofNat base
    guard (LambekBackend.X86.fits32 d)
    return (encodeBytesNat 4 (Bits.ofInt 32 d).toNat).map UInt8.toBitVec
  return words.flatten

def align := NativeLower.alignUp

/-- Use precisely the heap installer of initMSSAStateWith, including the
checks on overlapping relocations. Absolute pointers require fixed loading. -/
def staticHeap (v : ElfView) (m : MSSAProg) (fs : List FlatFunc) (roAddr : Nat) :
    Option RawHeap :=
  let code := (fs.take m.funcs.length).map fun f => (f.native.id, origin v + f.start)
  let image : Prog := { schema := [], packs := [], sigs := [], funcs := [], main := m.main,
                        statics := m.statics, externs := m.externs }
  RawHeap.initStaticHeap image code roAddr

def staticBytes (h : RawHeap) (base limit : Nat) (ss : List StaticDecl) :
    Option (List Byte) := do
  let mut rev := []
  let mut pos := base
  for s in ss do
    let b ← h.getBlock (← h.staticLocs.lookup s.id)
    guard (pos ≤ b.baseAddr && b.baseAddr + b.size ≤ base + limit)
    let bytes ← b.bytes.mapM (fun x => x.map UInt8.toBitVec)
    rev := bytes.reverseAux (List.replicate (b.baseAddr-pos) 0 ++ rev)
    pos := b.baseAddr + b.size
  return rev.reverse

def linkData (v : ElfView) (m : MSSAProg) (fs : List FlatFunc) (roAddr : Nat) (heap : RawHeap) :
    Option (List (Nat × Nat) × List Byte) := do
  let limit := (v.roRange.map fun r => r.2.2.length).getD 0
  let bytes ← staticBytes heap roAddr limit m.statics
  let mut pos := roAddr + bytes.length
  let mut rev := bytes.reverse
  let mut tables := []
  for f in fs do
    for s in f.sites do
      if let .rel _ (.jmpTable ts) := s.op then
        let base := align pos 4
        let words ← tableBytes v f base ts
        tables := (s.off,base) :: tables
        rev := words.reverseAux (List.replicate (base-pos) 0 ++ rev)
        pos := base + words.length
  return (tables,rev.reverse)

open _root_.X86.User in
/-- Adding the load bias must commute with every static alignment.
For alignments larger than a page, consult the same file as the loader. -/
def biasOK (v : ElfView) (m : MSSAProg) : Bool :=
  !v.isDyn || m.statics.all (fun s => _root_.X86.pageBytes % s.align == 0) ||
    let file := File.ofList v.elfBytes
    (Elf.parse file).any fun e => m.statics.all fun s =>
      e.maxAlignment % s.align == 0 && (e.start + e.skew file) % s.align == 0

def link (v : ElfView) (m : MSSAProg) (p : NativePhysProg) (fs : List FlatFunc) :
    Option FlatLayout :=
  let roOff := align v.textEnd 4096
  let roAddr := align (v.baseVaddr + roOff) (m.statics.foldl (fun a s => max a s.align) 4096)
  if p.funcs.map NativeFunc.id == m.funcs.map MSSAFunc.id ++ p.startup.toList &&
      Verify.unique (p.funcs.map NativeFunc.id) &&
      m.statics.all (fun s => Verify.pow2 s.align && !s.bytes.isEmpty) &&
      v.isDyn == m.statics.all (fun s => s.relocs.isEmpty) && biasOK v m then
    (fs.find? (fun f => f.native.id == p.startup.getD m.main)).bind fun entry =>
    (staticHeap v m fs roAddr).bind fun heap =>
    (linkData v m fs roAddr heap).map fun data =>
      ⟨fs,entry.start,roOff,roAddr,heap,data.1,data.2⟩
  else none

theorem link_sound {v m p fs l} (h : link v m p fs = some l) :
    fs = l.funcs ∧ staticHeap v m l.funcs l.roAddr = some l.heap ∧
    linkData v m l.funcs l.roAddr l.heap = some (l.tables,l.roBytes) ∧
    ∃ entry ∈ l.funcs, entry.native.id = p.startup.getD m.main ∧ l.mainOff = entry.start := by
  simp only [link, Option.ite_none_right_eq_some, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
  obtain ⟨_, entry, found, heap, installed, data, bytes, rfl⟩ := h
  have idOk := List.find?_some found
  exact ⟨rfl,installed,bytes,entry,List.mem_of_find?_eq_some found,
    eq_of_beq idOk,rfl⟩

end Flat

def FlatLayout.roRange (l : FlatLayout) : Option (Nat × Nat × List Byte) :=
  if l.roBytes.isEmpty then none else some (l.roOff,l.roAddr,l.roBytes)

/-- Replay the allocated program including the optional sret caller,
shrink-wrapped save sites, forwarded jumps and inverted fallthrough tests. -/
def flatLayout (v : ElfView) (m : MSSAProg) : Option FlatLayout := do
  let p ← (lowerProg m).toOption
  let fs ← Flat.layoutFuncs v p
  Flat.link v m p fs

end LambekX86Proof
