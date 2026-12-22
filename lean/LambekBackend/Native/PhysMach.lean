import LambekBackend.Native.V3V4
import LinuxSyscalls
import LambekBackend.Native.VecX86
import LambekBackend.Native.VecAArch64
import LambekBackend.DecodeX86
import LambekBackend.DecodeThumb2
import LambekBackend.DecodeRV32
import LambekBackend.DecodeArm32

namespace LambekBackend
open LambekSpec

/-! Edges are (source, destination). The same algorithm applies to registers
and to disjoint memory slots. A fresh temporary is outside the observable
register file and may be reused when the remaining graph is a permutation. -/
namespace Copies
variable {R : Type} [DecidableEq R] {V : Type}
abbrev Moves (R : Type) := List (R × R)

def write (s d : R) (v : R → V) (r : R) := if r = d then v s else v r

def run : Moves R → (R → V) → R → V
  | [], v => v
  | (s,d)::ms, v => run ms (write s d v)

def redirect (d t : R) (m : R × R) := (if m.1 = d then t else m.1, m.2)

def sink (ms : Moves R) (m : R × R) : Bool :=
  decide (m.2 ∉ ms.map Prod.fst)

def schedule (t : R) : Nat → Moves R → Moves R
  | 0, _ | _+1, [] => []
  | n+1, m::ms =>
    match (m::ms).find? (sink (m::ms)) with
    | some a => a :: schedule t n ((m::ms).erase a)
    | none =>
      if m.1 = m.2 then schedule t n ms
      else (m.2,t) :: m :: schedule t n (ms.map (redirect m.2 t))

omit [DecidableEq R] in
private theorem mapped {A B : Type} {g : A → B} {xs : List A} {b : B} :
    b ∈ xs.map g ↔ ∃ x ∈ xs, g x = b := by
  induction xs with
  | nil => exact ⟨(fun h => nomatch h),fun ⟨_,h,_⟩ => nomatch h⟩
  | cons a xs ih =>
    constructor
    · intro h
      rcases List.mem_cons.mp h with eq|hit
      · exact ⟨a,.head _,eq.symm⟩
      obtain ⟨x,hx,e⟩ := ih.mp hit
      exact ⟨x,.tail _ hx,e⟩
    · rintro ⟨x,hx,e⟩
      rcases List.mem_cons.mp hx with eq|hit
      · subst x; exact List.mem_cons.mpr (.inl e.symm)
      · exact .tail _ (ih.mpr ⟨_,hit,e⟩)

private theorem removePerm {A : Type} [DecidableEq A] {x : A} {xs : List A}
    (h : x ∈ xs) : xs.Perm (x::xs.erase x) := by
  induction xs with
  | nil => cases h
  | cons y ys ih =>
    by_cases eq : y = x
    · subst y; rw [List.erase_cons_head]
    · rw [List.erase_cons_tail (fun e => eq (eq_of_beq e))]
      exact .trans (.cons _ (ih ((List.mem_cons.mp h).resolve_left (Ne.symm eq)))) (.swap ..)

private theorem project {A B : Type} (f : A → B) {xs ys : List A} (p : xs.Perm ys) :
    (xs.map f).Perm (ys.map f) := by
  induction p with
  | nil => exact .nil
  | cons _ _ ih => exact .cons _ ih
  | swap => exact .swap ..
  | trans _ _ a b => exact .trans a b

omit [DecidableEq R] in
private theorem uniqueOf {xs ys : List R} (p : xs.Perm ys) (h : xs.Nodup) : ys.Nodup := by
  induction p with
  | nil => exact .nil
  | cons x p ih =>
    obtain ⟨ne,nd⟩ := List.nodup_cons.mp h
    exact .cons (fun y hy eq => ne (eq.symm ▸ p.mem_iff.mpr hy)) (ih nd)
  | swap x y xs =>
    obtain ⟨a,b⟩ := List.nodup_cons.mp h
    obtain ⟨c,d⟩ := List.nodup_cons.mp b
    exact List.nodup_cons.mpr ⟨fun hit => (List.mem_cons.mp hit).elim
      (fun e => a (List.mem_cons.mpr (.inl e.symm))) c,
      List.nodup_cons.mpr ⟨fun hit => a (.tail _ hit),d⟩⟩
  | trans _ _ a b => exact b (a h)

private theorem miss {A : Type} {p : A → Bool} {xs : List A} (h : xs.find? p = none) :
    ∀ x ∈ xs, ¬p x := by
  induction xs with
  | nil => exact fun _ h => nomatch h
  | cons a xs ih =>
    rw [List.find?_cons] at h
    split at h
    · cases h
    · rename_i hn
      intro x hx
      rcases List.mem_cons.mp hx with e|mem
      · subst x; exact fun e => Bool.false_ne_true (hn.symm.trans e)
      · exact ih h _ mem

private theorem cardinal {xs ys : List R} (nd : xs.Nodup) (sub : xs ⊆ ys) :
    xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp nd
    have perm := removePerm (sub (.head _))
    rw [perm.length_eq, List.length_cons, List.length_cons]
    apply Nat.succ_le_succ
    apply ih tail
    intro y hy
    rcases List.mem_cons.mp (perm.mem_iff.mp (sub (.tail _ hy))) with eq|hit
    · exact False.elim (fresh (eq ▸ hy))
    · exact hit

private theorem cycle {ms : Moves R} {t : R} (nd : (ms.map Prod.snd).Nodup)
    (fresh : t ∉ ms.map Prod.snd) (h : ms.find? (sink ms) = none) :
    t ∉ ms.map Prod.fst := by
  intro hit
  have more := List.nodup_cons.mpr ⟨fresh,nd⟩
  have sub : t :: ms.map Prod.snd ⊆ ms.map Prod.fst := by
    intro x hx
    rcases List.mem_cons.mp hx with eq|mem
    · exact eq.symm ▸ hit
    obtain ⟨m,hm,rfl⟩ := mapped.mp mem
    by_cases hsrc : m.2 ∈ ms.map Prod.fst
    · exact hsrc
    · exact False.elim ((miss h m hm) (decide_eq_true hsrc))
  have bad := cardinal more sub
  rw [List.length_cons, List.length_map, List.length_map] at bad
  exact Nat.not_succ_le_self _ bad

def Correct (t : R) (ms : Moves R) (v out : R → V) : Prop :=
  (∀ m ∈ ms, out m.2 = v m.1) ∧
  ∀ r, r ≠ t → r ∉ ms.map Prod.snd → out r = v r

omit [DecidableEq R] in
private theorem finish {t : R} {ms rest : Moves R} {m : R × R}
    {v mid out : R → V} (perm : ms.Perm (m::rest))
    (fresh : t ∉ ms.map Prod.snd) (nd : (ms.map Prod.snd).Nodup)
    (head : mid m.2 = v m.1) (keep : ∀ r, r ≠ t → r ≠ m.2 → mid r = v r)
    (tail : ∀ a ∈ rest, out a.2 = v a.1)
    (frame : ∀ r, r ≠ t → r ∉ rest.map Prod.snd → out r = mid r) :
    Correct t ms v out := by
  have p := project Prod.snd perm
  have ne : m.2 ≠ t := fun e => fresh (p.mem_iff.mpr (List.mem_cons.mpr (.inl e.symm)))
  constructor
  · intro a ha
    rcases List.mem_cons.mp (perm.mem_iff.mp ha) with eq|mem
    · subst a
      exact (frame _ ne (List.nodup_cons.mp (uniqueOf p nd)).1).trans head
    · exact tail _ mem
  · intro r hr hn
    have f := fun h => hn (p.mem_iff.mpr h)
    have diff : r ≠ m.2 := fun e => f (List.mem_cons.mpr (.inl e))
    exact (frame r hr (fun h => f (.tail _ h))).trans (keep r hr diff)

private theorem sound (t : R) (n : Nat) (ms : Moves R) (v : R → V)
    (len : ms.length = n) (nd : (ms.map Prod.snd).Nodup) (fresh : t ∉ ms.map Prod.snd) :
    Correct t ms v (run (schedule t n ms) v) := by
  induction n generalizing ms v with
  | zero =>
    have e := List.eq_nil_of_length_eq_zero len
    subst ms
    exact ⟨(fun _ h => nomatch h), fun _ _ _ => rfl⟩
  | succ n ih =>
    cases ms with
    | nil => cases len
    | cons m ms =>
      rw [schedule]
      cases h : (m::ms).find? (sink (m::ms)) with
      | some a =>
        have perm := removePerm (List.mem_of_find?_eq_some h)
        have sz := Nat.succ.inj (perm.length_eq.symm.trans len)
        have no := (List.nodup_cons.mp (uniqueOf (project Prod.snd perm) nd)).2
        have fr := fun e => fresh ((project Prod.snd perm).mem_iff.mpr (.tail _ e))
        have res := ih _ (write a.1 a.2 v) sz no fr
        refine finish (mid := write a.1 a.2 v) perm fresh nd (ite_eq_left rfl)
          (fun _ _ ne => ite_eq_right ne) ?_ res.2
        intro b hb
        have safe : a.2 ∉ (m::ms).map Prod.fst := of_decide_eq_true (show sink (m::ms) a = true from List.find?_some h)
        have ne : b.1 ≠ a.2 := fun eq => safe (mapped.mpr
          ⟨b,perm.mem_iff.mpr (.tail _ hb),eq⟩)
        exact (res.1 b hb).trans (ite_eq_right ne)
      | none =>
        have sz := Nat.succ.inj len
        have no := (List.nodup_cons.mp nd).2
        have fr : t ∉ ms.map Prod.snd := fun e => fresh (.tail _ e)
        change Correct t (m::ms) v (run (if m.1 = m.2 then schedule t n ms else (m.2,t) :: m :: schedule t n (ms.map (redirect m.2 t))) v)
        by_cases eq : m.1 = m.2
        · rw [ite_eq_left eq]
          have res := ih ms v sz no fr
          exact finish (mid := v) (.refl _) fresh nd (congrArg v eq.symm)
            (fun _ _ _ => rfl) res.1 res.2
        · rw [ite_eq_right eq]
          have unused := cycle nd fresh h
          have free : m.1 ≠ t := fun e => unused (List.mem_cons.mpr (.inl e.symm))
          have diff : t ≠ m.2 := fun e => fresh (List.mem_cons.mpr (.inl e))
          let mid := write m.1 m.2 (write m.2 t v)
          have same : (ms.map (redirect m.2 t)).map Prod.snd = ms.map Prod.snd := by
            rw [List.map_map]; rfl
          have res := ih (ms.map (redirect m.2 t)) mid ((List.length_map _).trans sz)
            (same.symm ▸ no) (fun e => fr (same ▸ e))
          refine finish (mid := mid) (.refl _) fresh nd
            (by unfold mid write; simp only [↓reduceIte,free])
            (fun r ht hd => by unfold mid write; simp only [ht,hd,↓reduceIte]) ?_
            (fun r ht hn => res.2 r ht (fun e => hn (same ▸ e)))
          intro a ha
          have ne : a.1 ≠ t := fun e => unused (.tail _ (mapped.mpr ⟨a,ha,e⟩))
          refine (res.1 (redirect m.2 t a) (mapped.mpr ⟨a,ha,rfl⟩)).trans ?_
          by_cases eq : a.1 = m.2
          · unfold mid write redirect; simp only [eq,diff,↓reduceIte]
          · unfold mid write redirect; simp only [eq,ne,↓reduceIte]

theorem schedule_sound (ms : Moves R) (t : R) (v : R → V)
    (nd : (ms.map Prod.snd).Nodup) (fresh : t ∉ ms.map Prod.snd) :
    Correct t ms v (run (schedule t ms.length ms) v) :=
  sound t _ ms v rfl nd fresh

end Copies

def parCopy (moves : Copies.Moves NativeReg) (scratch : NativeReg) :=
  Copies.schedule scratch moves.length moves

theorem parCopy_sound {V : Type} (moves : Copies.Moves NativeReg) (scratch : NativeReg)
    (v : NativeReg → V) (nd : (moves.map Prod.snd).Nodup) (fresh : scratch ∉ moves.map Prod.snd) :
    (∀ m ∈ moves, Copies.run (parCopy moves scratch) v m.2 = v m.1) ∧
    ∀ r, r ≠ scratch → r ∉ moves.map Prod.snd → Copies.run (parCopy moves scratch) v r = v r :=
  Copies.schedule_sound moves scratch v nd fresh


abbrev BlockId := Nat

def deferredLowering := "bare-metal ELF packaging requires Phase 4"

inductive T2Item where
  | raw (i : T2Instr)
  | symBranch (link : Bool) (target : T2RelocTarget)
  | symCond (c : T2Cond) (target : T2RelocTarget)
  | symMovw (d : T2ValReg) (target : T2RelocTarget)
  | symMovt (d : T2ValReg) (target : T2RelocTarget)
deriving DecidableEq

def T2Item.placeholder : T2Item → T2Instr
  | .raw i => i
  | .symBranch link _ => if link then .bl 0 else .bW 0
  | .symCond c _ => .bCondW c 0
  | .symMovw d _ => .movw d 0
  | .symMovt d _ => .movt d 0

def T2Item.fixups (off : Nat) (rev : List T2Fixup) : T2Item → List T2Fixup
  | .raw _ => rev
  | .symBranch link t => ⟨off,if link then .call24 else .branch24,t⟩ :: rev
  | .symCond _ t => ⟨off,.cond20,t⟩ :: rev
  | .symMovw _ t => ⟨off,.movw16,t⟩ :: rev
  | .symMovt _ t => ⟨off,.movt16,t⟩ :: rev

inductive NativeInstr where
  | t2 (i : T2Item)
  | t2JmpTable (idx : T2ValReg) (targets : List PC)
  | rv (i : RV32Item)
  | rvJmpTable (idx : RV32Reg) (targets : List PC)
  | a32 (i : Arm32Item)
  | a32JmpTable (idx : Arm32ValReg) (targets : List PC)
  | align16
  | x (i : PhysInstr)
  | xv (i : VecX86Instr)
  | a (i : A64Item)
  | av (i : VecA64Instr)
  | xFeatLoad (dst : X86Reg)
  | aFeatLoad (dst : A64Reg)
  | aJmpTable (idx : A64Reg) (targets : List PC)
  | dep (inputs outputs : List MVReg)
  | barrier (kind : FenceKind)

structure NativeBlock where
  id : BlockId
  code : List NativeInstr

structure FrameSlot where
  offset : Nat
  size : Nat
  align : Nat
deriving DecidableEq, Repr

structure NativeFrame where
  bytes : Nat
  align : Nat
  slots : List FrameSlot
  usesAvx2 : Bool := false
deriving DecidableEq, Repr

structure NativeFunc where
  id : FuncId
  frame : NativeFrame
  blocks : List NativeBlock

structure NativeProg where
  arch : ArchId
  funcs : List NativeFunc
  statics : List StaticDecl
  externs : List ExternDecl
  main : FuncId
  startup : Option FuncId := none

abbrev NativePhysProg := NativeProg

namespace Phys

def emptyBarrier (arch : ArchId) (k : FenceKind) := (CapMachInstr.fence k).isZeroByte arch

def xchunk : NativeInstr → Except String EncodedChunk
  | .x i => X86.encodeAt none i
  | .xFeatLoad r =>
    .ok ⟨X86.rex true r.encoding 0 0 ++ [0x8b, X86.mr 0 r.encoding 5, 0, 0, 0, 0],[]⟩
  | .xv i => .ok ⟨encodeVecX86 i,[]⟩
  | .align16 | .dep .. => .ok ⟨[],[]⟩
  | .barrier k => if emptyBarrier .x86_64 k then .ok ⟨[],[]⟩ else .error "hardware fence required"
  | _ => .error "wrong architecture for x86"

-- Keep the relocation on the whole sequence. Each component still goes
-- through its normal scalar or vector encoder and V5 inverse.
def aFeatCode (r : A64Reg) : List NativeInstr :=
  [.a (.raw (.adrp (.reg r) 0)), .a (.raw (.ldrUoff .x64 (.reg r) (.reg r) 0))]

def aTableCode (idx : A64Reg) : List NativeInstr :=
  [.a (.raw (.adrp (.reg .x16) 0)),
   .a (.raw (.addImm .w64 (.reg .x16) (.reg .x16) 0 false)),
   .av (.ldrswReg .x17 (.reg .x16) idx),
   .a (.raw (.addReg .w64 (.reg .x16) (.reg .x16) (.reg .x17))),
   .a (.raw (.br .x16))]

def aSingle : NativeInstr → Except String A64Chunk
  | .a i => encodeItems [i]
  | .av i => .ok ⟨encodeVecA64Bytes i,[]⟩
  | .align16 | .dep .. => .ok ⟨[],[]⟩
  | .barrier k => if emptyBarrier .aarch64 k then .ok ⟨[],[]⟩ else .error "hardware fence required"
  | _ => .error "wrong architecture for ARM"

private def aSequence (is : List NativeInstr) : Except String A64Chunk := do
  let mut bytes := []
  for i in is do
    let c ← aSingle i
    unless c.fixups.isEmpty do throw "unexpected fixup inside native sequence"
    bytes := c.bytes.reverseAux bytes
  return ⟨bytes.reverse,[]⟩

def achunk : NativeInstr → Except String A64Chunk
  | .aFeatLoad r => aSequence (aFeatCode r)
  | .aJmpTable r _ =>
    if r == .x16 || r == .x17 then .error "reserved table index"
    else aSequence (aTableCode r)
  | i => aSingle i

private def positions (f : NativeFunc) :=
  Array.replicate (f.blocks.foldl (fun k b => max k (b.id+1)) 0) 0

private def blockPCs (id : FuncId) (pos : Array Nat) : List (PC × Nat) :=
  pos.toList.zipIdx.map fun (n,k) => ((id,k),n)

-- NativeELF concatenates independently compiled chunks immediately after
-- the runtime at a 16-byte aligned text base. Preserve the same residue
-- for each function, including chunks produced by parallel compilation.
def pad16 (n : Nat) := (16 - n % 16) % 16

def headerPad (off : Nat) (b : NativeBlock) :=
  match b.code with
  | .align16 :: _ => pad16 (LinuxSyscalls.nativeBundle.bytes.length + off)
  | _ => 0

/-- All sites are byte offsets from function entry. x86 mask sites point
at disp32, AArch64 mask and table sites at the first word (ADRP). -/
def xfunc (f : NativeFunc) :
    Except String (FuncId × List (PC × Nat) × List Nat × EncodedChunk) := do
  let mut bs := []
  let mut fs := []
  let mut masks := []
  let mut off := 0
  let mut pos := positions f
  for b in f.blocks do
    let pad := headerPad off b
    bs := List.replicate pad 0x90 ++ bs
    off := off + pad
    pos := pos.setIfInBounds b.id off
    for i in b.code do
      let c ← xchunk i
      if let .xFeatLoad _ := i then masks := (off + 3) :: masks
      for fix in c.fixups do fs := fix.rebase off :: fs
      bs := c.bytes.reverseAux bs
      off := off + c.bytes.length
  bs := List.replicate (pad16 off) 0x90 ++ bs
  return (f.id,blockPCs f.id pos,masks.reverse,⟨bs.reverse,fs.reverse⟩)

def afunc (f : NativeFunc) :
    Except String (FuncId × List (PC × Nat) × List Nat × List (Nat × List PC) × A64Chunk) := do
  let mut bs := []
  let mut fs := []
  let mut masks := []
  let mut tables := []
  let mut off := 0
  let mut pos := positions f
  for b in f.blocks do
    pos := pos.setIfInBounds b.id off
    for i in b.code do
      let c ← achunk i
      match i with
      | .aFeatLoad _ => masks := off :: masks
      | .aJmpTable _ ts => tables := (off,ts) :: tables
      | _ => pure ()
      for fix in c.fixups do fs := { fix with off := off + fix.off } :: fs
      bs := c.bytes.reverseAux bs
      off := off + c.bytes.length
  return (f.id,blockPCs f.id pos,masks.reverse,tables.reverse,⟨bs.reverse,fs.reverse⟩)

def invert : A64Cond → A64Cond
  | .eq => .ne | .ne => .eq | .cs => .cc | .cc => .cs | .mi => .pl | .pl => .mi
  | .vs => .vc | .vc => .vs | .hi => .ls | .ls => .hi | .ge => .lt | .lt => .ge
  | .gt => .le | .le => .gt | .al => .nv | .nv => .al

/-- PC-relative long jump. The displacement is the full signed byte
difference from ADR, represented in two's complement. BR leaves LR alone. -/
def farJump (delta : Int) : List NativeInstr :=
  let n := (delta * 4 + 2^64).toNat
  [.a (.raw (.adr (.reg .x16) 0))] ++
    ((List.range 4).map fun i =>
      let half := (n >>> (16*i)) % 65536
      NativeInstr.a (.raw (if i == 0 then .movz .w64 (.reg .x17) half i
        else .movk .w64 (.reg .x17) half i))) ++
    [.a (.raw (.addReg .w64 (.reg .x16) (.reg .x16) (.reg .x17))),.a (.raw (.br .x16))]

def jump (delta : Int) : List NativeInstr :=
  if A64.fits 33554432 delta then [.a (.raw (.b delta))] else farJump delta

def conditional (delta : Int) (normal inverse : Int → A64Instr) : List NativeInstr :=
  if A64.fits 262144 delta then [.a (.raw (normal delta))]
  else
    let js := jump (delta - 1)
    .a (.raw (inverse (Int.ofNat (js.length+1)))) :: js

def rvTableCode (idx : RV32Reg) : List NativeInstr :=
  [RV32Instr.auipc .t0 0, .addi .t0 .t0 0, .sh2add .t1 idx .t0,
   .load .lw .t1 .t1 0, .add .t0 .t0 .t1, .jalr .x0 .t0 0].map fun i => .rv (.word i)

-- The table relocation covers the entire sequence. Its four address
-- words have the same lane rotations as an ordinary PC-relative symbol.
def a32TableCode (idx : Arm32ValReg) : List NativeInstr :=
  let addr := [3,2,1,0].map fun lane =>
    (Arm32Item.symPcAdd lane .r10 (.label 0)).placeholder
  (addr ++ [Arm32Instr.ldrReg .w32 .r12 (.val .r10) idx 2,
    .addReg .r12 .r10 .r12, .bx .r12]).map fun i => .a32 (.word i)

def localTarget : NativeInstr → Option BlockId
  | .a32 (.symBranch _ (.label l)) | .a32 (.symCond _ (.label l))
  | .t2 (.symBranch _ (.label l)) | .t2 (.symCond _ (.label l))
  | .rv (.symJal _ (.label l)) | .rv (.symBranch _ _ _ (.label l))
  | .a (.symBranch false (.label l)) | .a (.symCond _ (.label l))
  | .a (.symCbz _ _ _ (.label l)) => some l
  | _ => none

-- Rounding before the split accounts for sign extension of the I field,
-- including the carry beyond bit 31 for small negative constants.
def rvHiLo (n : Nat) : Nat × Int :=
  let rounded := n + 0x800
  ((rounded >>> 12) % 2^20, Int.ofNat (rounded % 4096) - 2048)

-- Layout uses words on RV32, but the B and J fields count halfwords.
def rvJump (rd : RV32Reg) (delta : Int) : Except String (List NativeInstr) := do
  if RV32.fits 524288 (2*delta) then return [.rv (.word (.jal rd (2*delta)))]
  unless RV32.fits (2^31) (4*delta) do throw "RV32 local jump out of range"
  let (hi,lo) := rvHiLo (4*delta + 2^32).toNat
  return [.rv (.word (.auipc .t0 hi)), .rv (.word (.jalr rd .t0 lo))]

private def expand32 (i : NativeInstr) (delta : Int) : Except String (List NativeInstr) := do
  match i with
  | .a32 (.symBranch link _) =>
    unless Arm32.fits 8388608 (delta-2) do throw "A32 branch out of range"
    return [.a32 (.word (if link then .bl (delta-2) else .b (delta-2)))]
  | .a32 (.symCond c _) =>
    unless Arm32.fits 8388608 (delta-2) do throw "A32 conditional out of range"
    return [.a32 (.word (.bCond c (delta-2)))]
  | .rv (.symJal rd _) => rvJump rd delta
  | .rv (.symBranch c x y _) =>
    if RV32.fits 2048 (2*delta) then return [.rv (.word (.bCond c x y (2*delta)))]
    let js ← rvJump .x0 (delta-1)
    return .rv (.word (.bCond c.invert x y (Int.ofNat (2*(js.length+1))))) :: js
  | .t2 (.symBranch link _) =>
    unless T2.fits 8388608 (delta-2) do throw "Thumb branch out of range"
    return [.t2 (.raw (if link then .bl (delta-2) else .bW (delta-2)))]
  | .t2 (.symCond c _) =>
    if T2.fits 524288 (delta-2) then return [.t2 (.raw (.bCondW c (delta-2)))]
    unless T2.fits 8388608 (delta-4) do throw "Thumb conditional out of range"
    return [.t2 (.raw (.bCondW c.invert 2)), .t2 (.raw (.bW (delta-4)))]
  | _ => throw "invalid local branch"

def expand (i : NativeInstr) (delta : Int) : List NativeInstr :=
  match i with
  | .a (.symBranch false (.label _)) => jump delta
  | .a (.symCond c (.label _)) => conditional delta (.bCond c) (.bCond (invert c))
  | .a (.symCbz w false r (.label _)) => conditional delta (.cbz w r) (.cbnz w r)
  | .a (.symCbz w true r (.label _)) => conditional delta (.cbnz w r) (.cbz w r)
  | _ => [i]

def units (a : ArchId) : NativeInstr → Nat
  | .t2 i => if a == .thumbv8m then i.placeholder.halfwords else 1
  | .t2JmpTable _ ts => 2 + ts.length
  | .rvJmpTable .. => 6
  | .a32 _ => 1
  | .a32JmpTable .. => 7
  | .align16 | .barrier .. | .dep .. => 0
  | .aFeatLoad .. => 2
  | .aJmpTable .. => 5
  | _ => 1

def tableDelta (pos : Verify.Table Nat) (base : Nat) (label : BlockId) : Option Nat := do
  let dst ← pos.get label
  guard (base ≤ dst && dst-base < 65536)
  return dst-base

/-- Recompute branch distances after each expansion. Each local branch
grows at most twice. External calls stay symbolic for the ELF islands. -/
private def relaxFor (a : ArchId) (blocks : List NativeBlock) : Except String (List NativeBlock) := do
  let count := blocks.foldl (fun k b => k + b.code.countP (fun i => (localTarget i).isSome)) 0
  let initial := if a == .thumbv8m then 2 else 1
  let mut sizes := Array.replicate count initial
  for _ in List.range (2*count+1) do
    let mut pos : Verify.Table Nat := .nil
    let mut pc := 0
    let mut j := 0
    for b in blocks do
      pos := pos.put b.id pc
      for i in b.code do
        if (localTarget i).isSome then
          pc := pc + sizes[j]?.getD initial
          j := j+1
        else pc := pc + units a i
    let mut changed := false
    let mut out := #[]
    pc := 0
    j := 0
    for b in blocks do
      let mut code : Array NativeInstr := #[]
      for i in b.code do
        if let some l := localTarget i then
          let some toPC := pos.get l | throw s!"unbound label {l}"
          let delta := Int.ofNat toPC - Int.ofNat pc
          let xs ← if a == .aarch64 then pure (expand i delta) else expand32 i delta
          let size := xs.foldl (fun k ins => k + units a ins) 0
          let old := sizes[j]?.getD initial
          if old != size then
            changed := true
            sizes := sizes.setIfInBounds j size
          pc := pc + old
          j := j+1
          code := code ++ xs.toArray
        else
          if let .t2JmpTable _ ts := i then
            if ts.isEmpty then throw "empty TBH"
            for t in ts do
              if (tableDelta pos (pc+2) t.2).isNone then throw "TBH target out of range"
          code := code.push i
          pc := pc + units a i
      out := out.push (NativeBlock.mk b.id code.toList)
    if !changed then return out.toList
  throw "local branch relaxation failed"

def relax := relaxFor .aarch64
def rv32Relax := relaxFor .riscv32
def a32Relax := relaxFor .armv6

-- TBH reads from Align(PC,4). All subsequent branch growth is even in halfwords.
def t2Relax (blocks : List NativeBlock) : Except String (List NativeBlock) := do
  let mut pc := 0
  let mut out := #[]
  for b in blocks do
    let mut code : Array NativeInstr := #[]
    for i in b.code do
      if let .t2JmpTable .. := i then
        if pc % 2 != 0 then
          code := code.push (.t2 (.raw .nop))
          pc := pc+1
      code := code.push i
      pc := pc + units .thumbv8m i
    out := out.push { b with code := code.toList }
  relaxFor .thumbv8m out.toList

def t2chunk : NativeInstr → Except String T2Chunk
  | .t2 i => do return ⟨← encodeT2Bytes i.placeholder,i.fixups 0 []⟩
  | .align16 | .dep .. => .ok ⟨[],[]⟩
  | .barrier k => if emptyBarrier .thumbv8m k then .ok ⟨[],[]⟩ else .error "hardware fence required"
  | _ => .error "expected Thumb instruction"

def rv32chunk : NativeInstr → Except String RV32Chunk
  | .rv i => encodeRV32Items [i]
  | .rvJmpTable r _ => do
    if r == .t0 || r == .t1 then throw "reserved RV32 table index"
    let items := (rvTableCode r).filterMap fun | .rv i => some i | _ => none
    encodeRV32Items items
  | .align16 | .dep .. => .ok ⟨[],[]⟩
  | .barrier k => if emptyBarrier .riscv32 k then .ok ⟨[],[]⟩ else .error "hardware fence required"
  | _ => .error "expected RV32 instruction"

def a32chunk : NativeInstr → Except String Arm32Chunk
  | .a32 i => encodeArm32Items [i]
  | .a32JmpTable r _ => do
    if r == .r10 || r == .r12 then throw "reserved Arm32 table index"
    let items := (a32TableCode r).filterMap fun | .a32 i => some i | _ => none
    encodeArm32Items items
  | .align16 | .dep .. => .ok ⟨[],[]⟩
  | .barrier k => if emptyBarrier .armv6 k then .ok ⟨[],[]⟩ else .error "hardware fence required"
  | _ => .error "expected Arm32 instruction"

/-- Positions measured in architecture units. Empty blocks alias their successor. -/
def layout (a : ArchId) (f : NativeFunc) : Verify.Table Nat × Nat := Id.run do
  let mut pos := Verify.Table.nil
  let mut pc := 0
  for b in f.blocks do
    pos := pos.put b.id pc
    for i in b.code do pc := pc + units a i
  return (pos,pc)

/-- Block locations and half-open data spans are byte offsets from function entry. -/
def t2func (f : NativeFunc) :
    Except String (FuncId × List (PC × Nat) × List (Nat × Nat) × T2Chunk) := do
  let (pos,limit) := layout .thumbv8m f
  let mut bs := []
  let mut fs := []
  let mut spans := []
  let mut pcs := []
  let mut off := 0
  for b in f.blocks do
    pcs := ((f.id,b.id),off) :: pcs
    for i in b.code do
      if let .t2JmpTable r ts := i then
        let count := ts.length
        if count == 0 || off%4 != 0 then throw "empty or unaligned TBH"
        let start := off+4
        bs := (← encodeT2Bytes (.tbhPc r)).reverseAux bs
        for t in ts do
          unless t.1 == f.id do throw "cross-function TBH"
          let some d := tableDelta pos (start/2) t.2 | throw "invalid TBH target"
          if d < count || start/2+d ≥ limit then throw "TBH target outside code"
          bs := (encodeBytesNat 2 d).reverseAux bs
        off := start + 2*count
        spans := (start,off) :: spans
      else
        let c ← t2chunk i
        for fix in c.fixups do fs := { fix with off := off+fix.off } :: fs
        bs := c.bytes.reverseAux bs
        off := off+c.bytes.length
  return (f.id,pcs.reverse,spans.reverse,⟨bs.reverse,fs.reverse⟩)

def rv32func (f : NativeFunc) :
    Except String (FuncId × List (PC × Nat) × List (Nat × List PC) × RV32Chunk) := do
  let mut bs := []
  let mut fs := []
  let mut tables := []
  let mut pcs := []
  let mut off := 0
  for b in f.blocks do
    pcs := ((f.id,b.id),off) :: pcs
    for i in b.code do
      let c ← rv32chunk i
      if let .rvJmpTable _ ts := i then tables := (off,ts) :: tables
      for fix in c.fixups do fs := { fix with off := off+fix.off } :: fs
      bs := c.bytes.reverseAux bs
      off := off+c.bytes.length
  return (f.id,pcs.reverse,tables.reverse,⟨bs.reverse,fs.reverse⟩)

def a32func (f : NativeFunc) :
    Except String (FuncId × List (PC × Nat) × List (Nat × List PC) × Arm32Chunk) := do
  let mut bs := []
  let mut fs := []
  let mut tables := []
  let mut pcs := []
  let mut off := 0
  for b in f.blocks do
    pcs := ((f.id,b.id),off) :: pcs
    for i in b.code do
      let c ← a32chunk i
      if let .a32JmpTable _ ts := i then tables := (off,ts) :: tables
      for fix in c.fixups do fs := { fix with off := off+fix.off } :: fs
      bs := c.bytes.reverseAux bs
      off := off+c.bytes.length
  return (f.id,pcs.reverse,tables.reverse,⟨bs.reverse,fs.reverse⟩)

end Phys
end LambekBackend
