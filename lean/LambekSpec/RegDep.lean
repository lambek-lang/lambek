import LambekSpec.ConcView

/-! Address dependencies are local register contents. In particular a write
    replaces the previous entry. The acquisition bound also covers the live
    argument vector saved by each suspended caller. -/
namespace LambekSpec

structure RegDep (acq : View) where
  regs : SortedMap VReg View
  stack : List (List View)
  bound : ∀ r, ((regs.find? r).getD View.empty).le acq
  saved : ∀ xs ∈ stack, ∀ v ∈ xs, v.le acq
deriving DecidableEq

namespace RegDep
variable {a b : View}

def empty : RegDep a := ⟨.empty,[],fun _ => View.bot _,fun _ h => nomatch h⟩

def get (d : RegDep a) (r : VReg) := (d.regs.find? r).getD View.empty

theorem get_empty (r : VReg) : (empty : RegDep a).get r = .empty := rfl

theorem get_le (d : RegDep a) (r : VReg) : (d.get r).le a := d.bound r

def grow (d : RegDep a) (h : a.le b) : RegDep b :=
  ⟨d.regs,d.stack,fun r => View.trans (d.bound r) h,
    fun xs m v n => View.trans (d.saved xs m v n) h⟩

theorem get_grow (d : RegDep a) (h : a.le b) (r : VReg) : (d.grow h).get r = d.get r := rfl

theorem stack_grow (d : RegDep a) (h : a.le b) : (d.grow h).stack = d.stack := rfl

def erase (d : RegDep a) (r : VReg) : RegDep a :=
  ⟨d.regs.erase r,d.stack,by
    intro k
    by_cases e : k = r
    · rw [e,SortedMap.find?_erase_same]; exact View.bot _
    rw [SortedMap.find?_erase_ne _ e]; exact d.bound k,d.saved⟩

def set (d : RegDep a) (r : VReg) (v : View) (h : v.le a) : RegDep a :=
  if v = View.empty then d.erase r else
    ⟨d.regs.insert r v,d.stack,by
      intro k
      by_cases e : k = r
      · rw [e,SortedMap.find?_insert_same]; exact h
      rw [SortedMap.find?_insert_ne _ _ e]; exact d.bound k,d.saved⟩

theorem get_set (d : RegDep a) (r v h) : (d.set r v h).get r = v := by
  unfold set
  split
  · rename_i eq; subst v; dsimp only [get,erase]; rw [SortedMap.find?_erase_same]; rfl
  dsimp only [get]; rw [SortedMap.find?_insert_same]; rfl

theorem get_other (d : RegDep a) {k r} (ne : k ≠ r) (v h) :
    (d.set r v h).get k = d.get k := by
  unfold set
  split
  · dsimp only [get,erase]; rw [SortedMap.find?_erase_ne _ ne]
  dsimp only [get]; rw [SortedMap.find?_insert_ne _ _ ne]

theorem set_mono {d : RegDep a} {e : RegDep b} (de : ∀ k, (d.get k).le (e.get k))
    (r : VReg) {v w : View} (vw : v.le w) (hv : v.le a) (hw : w.le b) (k : VReg) :
    ((d.set r v hv).get k).le ((e.set r w hw).get k) := by
  by_cases eq : k = r
  · subst k
    rw [get_set, get_set]
    exact vw
  rw [get_other _ eq, get_other _ eq]
  exact de k

theorem get_erase (d : RegDep a) (r) : (d.erase r).get r = .empty := by
  dsimp only [get,erase]; rw [SortedMap.find?_erase_same]; rfl

theorem stack_set (d : RegDep a) (r v h) : (d.set r v h).stack = d.stack := by
  unfold set
  split <;> rfl

def copy (d : RegDep a) (dst src : VReg) := d.set dst (d.get src) (d.bound src)
def clear (d : RegDep a) (rs : List VReg) := rs.foldl erase d

theorem listed {k : VReg} {rs : List VReg} (m : k ∈ rs) :
    rs.any (fun r => decide (k = r)) = true := by
  induction m with
  | head => rw [List.any_cons,decide_eq_true rfl]; rfl
  | tail _ _ ih => rw [List.any_cons,ih,Bool.or_true]

theorem get_clear (d : RegDep a) (rs : List VReg) (k : VReg) :
    (d.clear rs).get k =
      if rs.any (fun r => decide (k = r)) then .empty else d.get k := by
  unfold clear
  induction rs generalizing d with
  | nil => rfl
  | cons r rs ih =>
    rw [List.foldl_cons,ih,List.any_cons]
    by_cases e : k = r
    · subst r; rw [decide_eq_true rfl,get_erase]; split <;> rfl
    rw [decide_eq_false e,Bool.false_or]
    dsimp only [get,erase]; rw [SortedMap.find?_erase_ne _ e]

theorem get_clear_of_mem (d : RegDep a) {rs : List VReg} {k : VReg} (m : k ∈ rs) :
    (d.clear rs).get k = .empty := by
  rw [get_clear, ite_eq_left (listed m)]

theorem stack_clear (d : RegDep a) (rs : List VReg) : (d.clear rs).stack = d.stack := by
  unfold clear
  induction rs generalizing d with
  | nil => rfl
  | cons r rs ih => exact ih (d.erase r)

theorem clear_le (d : RegDep a) (rs : List VReg) (k : VReg) :
    ((d.clear rs).get k).le (d.get k) := by
  rw [get_clear]
  split
  · exact View.bot _
  · exact View.le_refl _

theorem clear_mono {d : RegDep a} {e : RegDep b} (de : ∀ k, (d.get k).le (e.get k))
    (rs : List VReg) (k : VReg) : ((d.clear rs).get k).le ((e.clear rs).get k) := by
  rw [get_clear, get_clear]
  split
  · exact View.le_refl _
  · exact de k

/-- Least view covering the dependencies of all operand registers. -/
def joinDeps (d : RegDep a) : List VReg → View
  | [] => .empty
  | r :: rs => (d.get r).join (d.joinDeps rs)

theorem get_le_joinDeps (d : RegDep a) {r : VReg} {rs : List VReg} (m : r ∈ rs) :
    (d.get r).le (d.joinDeps rs) := by
  induction m with
  | head => exact View.le_join_left _ _
  | tail _ _ ih => exact View.le_trans ih (View.le_join_right _ _)

theorem joinDeps_le (d : RegDep a) (rs : List VReg) (h : ∀ r ∈ rs, (d.get r).le b) :
    (d.joinDeps rs).le b := by
  induction rs with
  | nil => exact View.bot _
  | cons r rs ih =>
    exact View.join_le (h r List.mem_cons_self) (ih fun k m => h k (.tail _ m))

theorem joinDeps_bound (d : RegDep a) (rs : List VReg) : (d.joinDeps rs).le a :=
  d.joinDeps_le rs fun r _ => d.bound r

theorem joinDeps_mono {d : RegDep a} {e : RegDep b}
    (h : ∀ r, (d.get r).le (e.get r)) (rs : List VReg) :
    (d.joinDeps rs).le (e.joinDeps rs) :=
  d.joinDeps_le rs fun r m => View.le_trans (h r) (e.get_le_joinDeps m)

theorem joinDeps_mono_regs (d : RegDep a) {rs ss : List VReg} (h : ∀ r ∈ rs, r ∈ ss) :
    (d.joinDeps rs).le (d.joinDeps ss) :=
  d.joinDeps_le rs fun r m => d.get_le_joinDeps (h r m)

theorem joinDeps_grow (d : RegDep a) (h : a.le b) (rs : List VReg) :
    (d.grow h).joinDeps rs = d.joinDeps rs := by
  induction rs with
  | nil => rfl
  | cons r rs ih => exact congrArg (d.get r).join ih

def snapshot (d : RegDep a) (rs : List VReg) := rs.map d.get

theorem snapshot_bound (d : RegDep a) (rs : List VReg) : ∀ v ∈ d.snapshot rs, v.le a := by
  intro v m
  obtain ⟨r,_,rfl⟩ := mem_map_elim m
  exact d.bound r

/-- Save the caller's live dependencies in argument order. Only the stack changes. -/
def pushFrame (d : RegDep a) (live : List VReg) : RegDep a :=
  { d with
    stack := d.snapshot live :: d.stack
    saved := by
      intro xs m
      cases m with
      | head => exact d.snapshot_bound live
      | tail _ m => exact d.saved xs m }

/-- Drop one saved vector, leaving an empty stack unchanged. -/
def popFrame (d : RegDep a) : RegDep a :=
  { d with
    stack := d.stack.tail
    saved := by
      intro xs m
      have ok := d.saved
      cases h : d.stack with
      | nil => rw [h] at m; exact nomatch m
      | cons frame rest =>
        rw [h] at m ok
        exact ok xs (.tail _ m) }

theorem get_pushFrame (d : RegDep a) (live r) : (d.pushFrame live).get r = d.get r := rfl
theorem get_popFrame (d : RegDep a) (r) : d.popFrame.get r = d.get r := rfl
theorem stack_pushFrame (d : RegDep a) (live) :
    (d.pushFrame live).stack = d.snapshot live :: d.stack := rfl
theorem stack_popFrame (d : RegDep a) : d.popFrame.stack = d.stack.tail := rfl
theorem popFrame_pushFrame (d : RegDep a) (live) : (d.pushFrame live).popFrame = d := rfl

private def bind (d : RegDep a) : List VReg → (vs : List View) →
    (∀ v ∈ vs, v.le a) → RegDep a
  | p :: ps, v :: vs, ok =>
    bind (d.set p v (ok v List.mem_cons_self)) ps vs (fun x m => ok x (.tail _ m))
  | _, _, _ => d

private theorem stack_bind (d : RegDep a) (ps vs ok) : (bind d ps vs ok).stack = d.stack := by
  induction ps generalizing d vs with
  | nil => rfl
  | cons p ps ih =>
    cases vs with
    | nil => rfl
    | cons v vs =>
      dsimp only [bind]
      rw [ih, stack_set]

/-- Snapshot the predecessor before binding any parameter in a fresh file.
    This gives simultaneous assignment even on backedges and swaps. -/
def jump (d : RegDep a) (ps args : List VReg) : RegDep a :=
  if d.regs.entries.isEmpty then d else
    bind {d with regs := .empty, bound := fun _ => View.bot _} ps
      (d.snapshot args) (d.snapshot_bound args)

theorem jump_empty (ps args : List VReg) : (empty : RegDep a).jump ps args = empty := rfl

theorem stack_jump (d : RegDep a) (ps args) : (d.jump ps args).stack = d.stack := by
  unfold jump
  split
  · rfl
  · exact stack_bind _ _ _ _

def call (d : RegDep a) (ps args live : List VReg) : RegDep a :=
  (d.pushFrame live).jump ps args

theorem stack_call (d : RegDep a) (ps args live) :
    (d.call ps args live).stack = d.snapshot live :: d.stack :=
  stack_jump (d.pushFrame live) ps args

/-- Return values precede the suspended caller's live vector in the new file. -/
def ret (d : RegDep a) (ps vals : List VReg) : RegDep a :=
  match eq : d.stack with
  | [] => empty
  | frame :: _ => by
    have ok := d.saved
    rw [eq] at ok
    exact bind {d.popFrame with regs := .empty, bound := fun _ => View.bot _} ps
      (d.snapshot vals ++ frame) (by
        intro v m
        exact (List.mem_append.mp m).elim (d.snapshot_bound vals v) (ok frame List.mem_cons_self v))

theorem stack_ret (d : RegDep a) (ps vals) : (d.ret ps vals).stack = d.stack.tail := by
  rcases d with ⟨regs, stack, bound, saved⟩
  cases stack with
  | nil => rfl
  | cons frame rest =>
    dsimp only [ret]
    rw [stack_bind]
    rfl

end RegDep
end LambekSpec
