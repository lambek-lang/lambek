import LambekX86Proof.ValMachFacts
import LambekX86Proof.ValMachReturn

/-! Source-side accumulation. Pending equations are indexed by an epoch.
Mandatory operations are accumulated in reverse order, including dependency
markers. This is the introduction rule dual to the scan theorem. -/
namespace LambekX86Proof.ValMach
open LambekSpec LambekBackend
open LambekBackend.ValMach (Ctx)

variable {W : Type} {m : Model W} {v : Values} {s t u : W}
  {domain : W → Prop} {c : Ctx} {i : MSSAInstr}

theorem Pending.snoc {is} (ops : Pending m v domain s is t) (op : Event m v false t i u) (fits : domain u) :
    Pending m v domain s (is ++ [i]) u := by
  induction ops with
  | nil => exact .cons op fits .nil
  | cons first mid _ ih => exact .cons first mid (ih op)

theorem Pending.weaken {D : W → Prop} {is} (ops : Pending m v domain s is t)
    (imp : ∀ w, domain w → D w) : Pending m v D s is t := by
  induction ops with
  | nil => exact .nil
  | cons first mid _ ih => exact .cons first (imp _ mid) ih

theorem Pending.last {is} (ops : Pending m v domain s is t) (inside : domain s) : domain t := by
  induction ops with
  | nil => exact inside
  | cons _ mid _ ih => exact ih mid

/-- Within an epoch the stack slots, static addresses and block bases do
not change. Previous epochs preserve their own sets of scheduling states. -/
def BlockHistory (m : Model W) (v : Values) (domain : W → Prop) (s t : W) (c : Ctx) :=
  ∃ D : W → Prop, D s ∧ Pending m v D s c.effects.reverse t ∧
    (∀ x, D x → domain x ∧ m.epoch x ≤ m.epoch t ∧
      (m.epoch x = m.epoch t → m.view x = m.view t)) ∧
    (∀ x, domain x → m.epoch x = m.epoch t → m.view x = m.view t → D x) ∧
    Equations m v c D

structure Block (m : Model W) (v : Values) (domain : W → Prop) (s t : W) (c : Ctx) : Prop where
  facts : Facts c v
  history : BlockHistory m v domain s t c
  bounded : ∀ d k j, c.pending.get d = some (k,j) → k ≤ c.epoch
  epoch : m.epoch t = c.epoch

theorem Block.scan {body d e} (b : Block m v domain s t c)
    (chk : c.scan c.effects.reverse (m.epoch s) body = some (d,e)) :
    Schedule m v c s body d t e := by
  obtain ⟨_,start,ops,_,_,eqs⟩ := b.history
  exact ValMach.scan b.facts eqs start ops chk

structure Required (m : Model W) (v : Values) (domain : W → Prop)
    (t : W) (i : MSSAInstr) (u : W) : Prop where
  event : Event m v false t i u
  preserve : domain t → domain u
  stable : m.epoch u = m.epoch t → m.view u = m.view t

def chain (c : Ctx) (i : MSSAInstr) :=
  !(i.uses.filter c.dep).isEmpty || i.defs.any c.dep

def marker (c : Ctx) (i : MSSAInstr) :=
  let xs := i.uses.filter c.dep
  MSSAInstr.depPreserve (if xs.isEmpty then i.uses else xs) i.defs

def delay (c : Ctx) (i : MSSAInstr) :=
  i.pureRemovable && !(chain c i) && i.defs.length == 1

structure Obligation (m : Model W) (v : Values) (domain : W → Prop)
    (c : Ctx) (t : W) (i : MSSAInstr) (u : W) : Prop where
  fact : ∀ d, i.defs = [d] → Fact v d i
  equation : Equation v false (fun _ => True) i
  later : delay c i = true → u = t ∧
    ∀ x, domain x → m.epoch x = c.epoch → m.view x = m.view t → Event m v false x i x
  now : delay c i = false → ∃ y, Required m v domain t i y ∧
    if chain c i then Required m v domain y (marker c i) u else u = y

theorem Block.require (b : Block m v domain s t c) (req : Required m v domain t i u) :
    Block m v domain s u (c.requireOp i) := by
  obtain ⟨D,start,ops,early,full,eqs⟩ := b.history
  let next := fun x => D x ∨ (domain x ∧ m.epoch x = m.epoch u ∧ m.view x = m.view u)
  have last : domain u := req.preserve (early _ (ops.last start)).1
  have le : m.epoch t ≤ m.epoch u := req.event.2.2.symm ▸ Nat.le_add_right _ _
  have ep : m.epoch u = (c.requireOp i).epoch := req.event.2.2.trans (by rw [b.epoch]; rfl)
  have chain := (ops.weaken (D := next) (fun _ h => .inl h)).snoc req.event (.inr ⟨last,rfl,rfl⟩)
  refine ⟨{b.facts with},⟨next,.inl start,?_,?_,?_,?_⟩,?_,ep⟩
  · simpa only [Ctx.requireOp,List.reverse_cons] using chain
  · intro x hit
    rcases hit with h|⟨ok,time,view⟩
    · obtain ⟨ok,prev,same⟩ := early x h
      exact ⟨ok,Nat.le_trans prev le,fun eq => (same (by omega)).trans (req.stable (by omega)).symm⟩
    exact ⟨ok,Nat.le_of_eq time,fun _ => view⟩
  · exact fun _ ok time view => .inr ⟨ok,time,view⟩
  · intro d k j get x onPath time
    apply eqs d k j get x _ time
    rcases onPath with hit|⟨ok,eq,view⟩
    · exact hit
    have old := b.bounded _ _ _ get
    rw [← b.epoch] at old
    exact full x ok (by omega) (view.trans (req.stable (by omega)))
  · intro d k j get
    exact Nat.le_trans (b.bounded _ _ _ get) (Nat.le_add_right _ _)

private def record (c : Ctx) (i : MSSAInstr) :=
  { c with facts := (c.add i).facts }

private def later (c : Ctx) (i : MSSAInstr) (d : Nat) :=
  { record c i with pending := c.pending.put d (c.epoch,i) }

private def now (c : Ctx) (i : MSSAInstr) :=
  let a := (record c i).requireOp i
  if chain c i then a.requireOp (marker c i) else a

private theorem add_cases (c : Ctx) (i : MSSAInstr) :
    (delay c i = true ∧ ∃ d, c.add i = later c i d) ∨ (delay c i = false ∧ c.add i = now c i) := by
  unfold later now record
  rw [added]
  unfold Ctx.add delay chain marker
  dsimp only
  generalize i.defs = ds
  match ds with
  | [] | _::_::_ =>
    right
    constructor
    · simp
    · split <;> rfl
  | [d] =>
    dsimp only
    cases h : (!(i.uses.filter c.dep).isEmpty || [d].any c.dep) <;>
      cases i.pureRemovable <;> first | exact .inl ⟨rfl,d,rfl⟩ | exact .inr ⟨rfl,rfl⟩

theorem Block.add (b : Block m v domain s t c) (valid : Obligation m v domain c t i u) :
    Block m v domain s u (c.add i) := by
  have facts := b.facts.add valid.fact valid.equation
  have recorded : Block m v domain s t (record c i) :=
    ⟨{facts with},b.history,b.bounded,b.epoch⟩
  rcases add_cases c i with ⟨yes,d,eq⟩|⟨no,eq⟩
  · obtain ⟨rfl,delayed⟩ := valid.later yes
    rw [eq]
    obtain ⟨D,start,ops,early,full,eqs⟩ := b.history
    refine ⟨{recorded.facts with},⟨D,start,ops,early,full,?_⟩,?_,b.epoch⟩
    · intro x k j get
      change (c.pending.put d (c.epoch,i)).get x = some (k,j) at get
      by_cases same : x = d
      · subst x
        rw [Verify.Table.get_put_same] at get
        cases get
        intro w hit time
        obtain ⟨ok,_,stable⟩ := early w hit
        exact delayed w ok time (stable (time.trans b.epoch.symm))
      rw [Verify.Table.get_put_ne _ _ same] at get
      exact eqs x k j get
    intro x k j get
    change (c.pending.put d (c.epoch,i)).get x = some (k,j) at get
    by_cases same : x = d
    · subst x
      rw [Verify.Table.get_put_same] at get
      cases get
      exact Nat.le_refl _
    rw [Verify.Table.get_put_ne _ _ same] at get
    exact b.bounded x k j get
  · obtain ⟨y,op,next⟩ := valid.now no
    rw [eq]
    unfold now
    dsimp only
    split at next
    · rename_i yes
      rw [ite_eq_left yes]
      exact (recorded.require op).require next
    · rename_i absent
      rw [ite_eq_right absent,next]
      exact recorded.require op

theorem Block.empty (h : Facts c v) (epoch : m.epoch s = 0) (valid : domain s)
    (pending : c.pending = .nil) (effects : c.effects = []) (start : c.epoch = 0) :
    Block m v domain s s c := by
  let D := fun x => domain x ∧ m.epoch x = m.epoch s ∧ m.view x = m.view s
  refine ⟨h,⟨D,⟨valid,rfl,rfl⟩,?_,?_,fun _ a b c => ⟨a,b,c⟩,?_⟩,?_,epoch.trans start.symm⟩
  · rw [effects]
    exact .nil
  · exact fun _ h => ⟨h.1,Nat.le_of_eq h.2.1,fun _ => h.2.2⟩
  all_goals
    intro d k j get
    rw [pending,tableNil] at get
    contradiction

end LambekX86Proof.ValMach
