import LambekX86Proof.ValMachPure

/-! A back edge leaves stale entries in both physical register maps.
Only definitions below the current SSA frontier constrain the valuation. -/
namespace LambekX86Proof.ValMach
open LambekSpec LambekBackend
open LambekBackend.ValMach (Ctx)

def Scoped (r : RawState) (x : Verify.Ctx) (v : Values) : Prop :=
  ∀ i, i < x.vs.size → ∀ a, r.regs.find? i = some a → mssaBits r.heap a = some (v i) ∨ a = .zeroSlot

def Bound (c : Ctx) (x : Verify.Ctx) : Prop :=
  ∀ i, c.reg i = i ∨ i < x.vs.size ∧ c.reg i < x.vs.size

variable {r : RawState} {x y : Verify.Ctx} {c t : Ctx} {v : Values} {i : VReg}

theorem WordEnv.scoped (h : WordEnv r v) : Scoped r x v := fun i _ => h i

theorem Scoped.before (h : Scoped r y v) (le : x.vs.size ≤ y.vs.size) : Scoped r x v :=
  fun i lt => h i (Nat.lt_of_lt_of_le lt le)

theorem Bound.change (h : Bound c x) (eq : t.aliases = c.aliases)
    (le : x.vs.size ≤ y.vs.size) : Bound t y := by
  intro i
  have same : t.reg i = c.reg i := by rw [Ctx.reg,eq]; rfl
  rw [same]
  exact (h i).imp_right fun ⟨l,r⟩ => ⟨Nat.lt_of_lt_of_le l le,Nat.lt_of_lt_of_le r le⟩

theorem Bound.initial (empty : c.aliases = .nil) : Bound c x := by
  intro i
  left
  rw [Ctx.reg,empty,tableNil]
  rfl

theorem Bound.reg (h : Bound c x) (lt : i < x.vs.size) : c.reg i < x.vs.size := by
  rcases h i with eq|hit
  · rw [eq]; exact lt
  exact hit.2

theorem Bound.new (h : Bound c x) (le : x.vs.size ≤ i) : c.reg i = i :=
  (h i).resolve_right (fun b => Nat.not_lt_of_ge le b.1)

theorem Bound.notRoot (h : Bound c x) (le : x.vs.size ≤ i) {j} (ne : j ≠ i) : c.reg j ≠ i := by
  rcases h j with eq|hit
  · rw [eq]; exact ne
  exact Nat.ne_of_lt (Nat.lt_of_lt_of_le hit.2 le)

theorem Scoped.read (h : Scoped r x v) {w} (lt : i < x.vs.size)
    (hit : r.regs.find? i = some (.word w)) : v i = w := by
  rcases h i lt _ hit with eq|no
  · exact (Option.some.inj eq).symm
  cases no

theorem Scoped.word (h : Scoped r x v) (al : Aliases c r) (bound : Bound c x)
    {w} (get : RawMachine.word r i = some w) (lt : i < x.vs.size) : v (c.reg i) = w := by
  have hit : r.regs.find? i = some (.word w) := by
    obtain ⟨_,read,ok⟩ := option_bind_some get
    split at ok <;> try contradiction
    cases ok
    exact read
  rcases al.copy i with eq|⟨_,read,root⟩
  · rw [eq]; exact h.read lt hit
  rw [hit] at read
  cases read
  exact h.read (bound.reg lt) root

theorem Scoped.bits (h : Scoped r x v) (al : Aliases c r) (bound : Bound c x)
    {a w} (get : r.regs.find? i = some a) (bits : mssaBits r.heap a = some w)
    (lt : i < x.vs.size) : v (c.reg i) = w := by
  rcases al.copy i with eq|⟨u,read,root⟩
  · rw [eq]
    rcases h i lt a get with val|rfl
    · exact Option.some.inj (val.symm.trans bits)
    cases bits
  rw [get] at read
  cases read
  exact (h.read (bound.reg lt) root).trans (Option.some.inj bits)

theorem Scoped.uses (h : Scoped r x v) (al : Aliases c r) (bound : Bound c x)
    {args} (below : ∀ i ∈ args, i < x.vs.size) : Uses c v r args := by
  refine ⟨fun get mem => h.word al bound get (below _ mem),?_⟩
  intro j a get mem
  obtain ⟨_,_,read,bits⟩ := readAddr get
  exact h.bits al bound read bits (below j mem)

theorem valBound {ty} (hit : x.val i = some ty) : i < x.vs.size := by
  by_cases lt : i < x.vs.size
  · exact lt
  simp [Verify.Ctx.val,Array.getD,lt] at hit

private theorem mapBound {args ts} (ok : List.mapM x.val args = some ts) (mem : i ∈ args) :
    i < x.vs.size := by
  induction args generalizing ts with
  | nil => contradiction
  | cons j xs ih =>
    rw [List.mapM_cons] at ok
    obtain ⟨_,hit,ok⟩ := option_bind_some ok
    obtain ⟨_,tail,_⟩ := option_bind_some ok
    rcases List.mem_cons.mp mem with rfl|m
    · exact valBound hit
    exact ih tail m

theorem pureBound {env op args ty d}
    (valid : Verify.pureType env x op args = some ty) (pick : c.pureStep d op args = some t) :
    ∀ i ∈ args, i < x.vs.size := by
  intro i mem
  unfold Verify.pureType at valid
  split at valid
  · obtain ⟨_,test,_⟩ := option_bind_some valid
    have empty := (Bool.and_eq_true ..).mp (guarded test)
    rw [List.isEmpty_iff.mp empty.1] at mem
    cases mem
  · unfold Ctx.pureStep at pick
    cases pick
  · obtain ⟨_,test,_⟩ := option_bind_some valid
    obtain ⟨_,hit⟩ := argType (guarded test) mem
    exact valBound hit
  · obtain ⟨_,values,_⟩ := option_bind_some valid
    exact mapBound values mem

end LambekX86Proof.ValMach
