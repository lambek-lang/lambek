import LambekX86Proof.ValMachAddress
import LambekX86Proof.ValMachFlow

/-! Address equations are interpreted at the source heap after the
pending effects. Each live colour carries the bit pattern of its
lexically defining stack allocation. -/
namespace LambekX86Proof.ValMach
open LambekSpec LambekBackend
open LambekBackend.ValMach (Ctx)

def projection (r : RawState) : MSSACore :=
  {heap := r.heap, funcId := r.funcId, expr := .trap, stackSlots := colours r.hwStack,
   nextAddr := r.nextAddr}

def Roots (c : Ctx) (v : Values) (r : RawState) :=
  ∀ k j, c.frames[k]? = some j → ∃ l n, (colours r.hwStack).lookup k = some (l,n) ∧
    mssaBits r.heap (.ptr l 0) = some (v j)

structure ShapeAt (v : Values) (h : RawHeap) (b : UInt64) (i : MSSAInstr) : Prop where
  base : ∀ {x d dst}, i = .leaAddr (.baseDisp x d) dst → b = v x + mssaImm d
  sib : ∀ {x y k d dst}, i = .leaAddr (.sib x y k d) dst →
    [1,2,4,8].contains k = true ∧ b = v x + v y * UInt64.ofNat k + mssaImm d
  rip : ∀ {id d dst}, i = .leaAddr (.ripStatic id d) dst →
    ∃ l x, h.staticLocs.lookup id = some l ∧ mssaBits h (.ptr l 0) = some x ∧ b = x + mssaImm d
  stack : ∀ {k n a dst}, i = .stackAlloc k n a dst → b.toNat % a = 0
  mul : ∀ {k j dst}, i = .aluImm .mul .u64 (.ofNat k) j dst → b = v j * UInt64.ofNat k

structure Tracks (c : Ctx) (v : Values) (r : RawState) : Prop where
  roots : Roots c v r
  shape : ∀ {j i}, c.facts.get j = some i → ShapeAt v r.heap (v j) i

def Tracked (x : Verify.Ctx) (c : Ctx) (r : RawState) :=
  ∀ v, Scoped r x v → Tracks c v r

variable {x y : Verify.Ctx} {c t : Ctx} {r out : RawState} {v : Values} {i : MSSAInstr}
  {j d : Nat} {b : UInt64} {h g : RawHeap}

theorem Tracks.addr (a : Tracks c v r) (facts : Facts c v) : Addresses c v (projection r) := by
  refine ⟨?_,fun get => (a.shape get).base rfl,fun get => (a.shape get).sib rfl,
    fun get => (a.shape get).rip rfl⟩
  intro j k n align root hit live
  rw [facts.copy (d := root) hit rfl]
  exact a.roots _ _ live

theorem Tracked.empty (facts : c.facts = .nil) (frames : c.frames = #[]) : Tracked x c r := by
  intro v _
  constructor
  · intro k j hit
    simp [frames] at hit
  intro j i hit
  rw [facts,tableNil] at hit
  cases hit

theorem ShapeAt.more (s : ShapeAt v h b i) (e : Extends h g) : ShapeAt v g b i := by
  refine ⟨s.base,s.sib,?_,s.stack,s.mul⟩
  intro id d dst get
  obtain ⟨l,w,loc,bits,eq⟩ := s.rip get
  exact ⟨l,w,by rw [e.statics]; exact loc,e.bits bits,eq⟩

theorem Tracks.replace (a : Tracks c v r) (facts : t.facts = c.facts)
    (frames : t.frames = c.frames) (stack : out.hwStack = r.hwStack)
    (ext : Extends r.heap out.heap) : Tracks t v out := by
  constructor
  · intro k j hit
    rw [frames] at hit
    obtain ⟨l,n,get,bits⟩ := a.roots _ _ hit
    exact ⟨l,n,by rw [stack]; exact get,ext.bits bits⟩
  intro j i hit
  rw [facts] at hit
  exact (a.shape hit).more ext

theorem Tracked.change (a : Tracked x c r) (facts : t.facts = c.facts)
    (frames : t.frames = c.frames) (stack : out.hwStack = r.hwStack)
    (heap : out.heap = r.heap) (regs : out.regs = r.regs) (grow : x.vs.size ≤ y.vs.size) :
    Tracked y t out := by
  intro v hv
  unfold Scoped at hv
  rw [regs,heap] at hv
  exact (a _ (Scoped.before hv grow)).replace facts frames stack (by rw [heap]; exact .refl _)

theorem Tracks.add (a : Tracks c v r) (val : ∀ j, i.defs = [j] → ShapeAt v r.heap (v j) (c.fact i)) :
    Tracks (c.add i) v r := by
  refine ⟨?_,?_⟩
  · unfold Roots
    rw [addFrames]
    exact a.roots
  intro j ins hit
  rw [added] at hit
  split at hit
  · rename_i d hd
    by_cases same : j = d
    · subst j
      rw [Verify.Table.get_put_same] at hit
      cases hit
      exact val _ hd
    rw [Verify.Table.get_put_ne _ _ same] at hit
    exact a.shape hit
  exact a.shape hit

theorem Tracks.noDefs (a : Tracks c v r) (ds : i.defs = []) : Tracks (c.add i) v r := by
  apply a.add
  intro j dj
  rw [ds] at dj
  cases dj

def NonAddress (i : MSSAInstr) : Prop := ∀ mode d, i ≠ .leaAddr mode d

theorem ShapeAt.nonAddress (no : NonAddress i) (hd : i.defs = [j])
    (nostack : ∀ k n a d, i ≠ .stackAlloc k n a d)
    (eq : Equation v false (fun _ => True) i) : ShapeAt v h (v j) i := by
  refine ⟨fun hit => False.elim (no _ _ hit),fun hit => False.elim (no _ _ hit),
    fun hit => False.elim (no _ _ hit),fun hit => False.elim (nostack _ _ _ _ hit),?_⟩
  intro k r d hit
  cases hit
  cases hd
  rw [Equation,immNat,IntWidth.trunc64_u64,mulWord] at eq
  exact eq

theorem Tracks.copy (a : Tracks c v r) (src : ShapeAt v r.heap (v d) i) (eq : v d = v j) :
    ShapeAt v r.heap (v d) ((c.facts.get j).getD i) := by
  cases get : c.facts.get j with
  | none => exact src
  | some op => rw [eq]; exact a.shape get

theorem ShapeAt.literal {w d} : ShapeAt v h b (.movImm w d) := by
  constructor <;> intros <;> contradiction

theorem Tracks.fold (a : Tracks c v r) (facts : Facts c v)
    (hd : i.defs = [d]) (eq : Equation v false (fun _ => True) i)
    (no : NonAddress i) (nostack : ∀ k n a d, i ≠ .stackAlloc k n a d) : ShapeAt v r.heap (v d) (c.fact i) := by
  have src : ShapeAt v r.heap (v d) i := .nonAddress no hd nostack eq
  unfold Ctx.fact
  split
  · exact False.elim (no _ _ rfl)
  · cases hd; exact a.copy src eq
  · cases hd; exact a.copy src eq
  · cases hd
    split
    · rename_i bit
      rw [Equation,bitTrunc (facts.boolean bit)] at eq
      exact a.copy src eq
    exact src
  · split
    · exact .literal
    exact src
  · rename_i k j dst
    cases c.literal j with
    | none => exact src
    | some => exact .literal
  exact src

theorem Tracks.regular (a : Tracks c v r) (facts : Facts c v)
    (eq : Equation v false (fun _ => True) i)
    (no : NonAddress i) (nostack : ∀ k n a d, i ≠ .stackAlloc k n a d) : Tracks (c.add i) v r :=
  a.add fun _ hd => a.fold facts hd eq no nostack

end LambekX86Proof.ValMach
