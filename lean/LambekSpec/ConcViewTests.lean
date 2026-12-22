import LambekSpec.RegDep

/-! Byte clocks, operand dependencies and suspended call frames. -/

namespace LambekSpec.ConcViewTests

private def x := View.singleton (2, 1) 3
private def y := View.singleton (2, 2) 5
private def later := View.singleton (2, 1) 7
private def acq := x.join y

theorem zeroOmitted : View.singleton (2, 1) 0 = View.empty := rfl
theorem overlap : x.join later = later := rfl
theorem disjointBytes : (acq.get (2, 1), acq.get (2, 2), acq.get (3, 1)) = (3, 5, 0) := rfl

theorem halfOpenRange :
    let v := acq.joinRange 2 0 2 4
    (v.get (2, 0), v.get (2, 1), v.get (2, 2), v.maxRange 2 0 3) = (4, 4, 5, 5) := rfl

theorem clockAdvances : x.le later := View.singleton_le.mpr (by decide)
theorem clockCannotRetreat : ¬ later.le x :=
  fun h => (by decide : ¬ 7 ≤ 3) (h (2, 1))

theorem joinLaws (a b c : View) :
    a.join b = b.join a ∧ (a.join b).join c = a.join (b.join c) ∧
    a.join a = a ∧ a.join .empty = a :=
  ⟨View.join_comm a b, View.join_assoc a b c, View.join_idem a, View.join_empty a⟩

theorem leastUpperBound (a b c : View) :
    (a.join b).le c ↔ a.le c ∧ b.le c :=
  ⟨fun h => ⟨View.le_trans (View.le_join_left a b) h, View.le_trans (View.le_join_right a b) h⟩,
   fun h => View.join_le h.1 h.2⟩

theorem advanceOneByte : acq.le (later.join y) :=
  View.join_mono clockAdvances (View.le_refl y)

theorem advanceRange :
    (x.joinRange 2 0 2 3).maxRange 2 0 3 ≤ (later.joinRange 2 0 2 5).maxRange 2 0 3 :=
  View.maxRange_mono (View.joinRange_mono clockAdvances 2 0 2 (by decide)) 2 0 3

private def marked : RegDep acq :=
  (RegDep.empty.set 0 x (View.le_join_left x y)).set 1 y (View.le_join_right x y)

theorem overwrite : (marked.copy 0 1).snapshot [0, 1] = [y, y] := rfl
theorem eraseEmpty : (marked.set 1 .empty (View.bot _)).regs.find? 1 = none := rfl
theorem selectiveClear : (marked.clear [1, 4, 1]).snapshot [0, 1] = [x, .empty] := rfl
theorem operandJoin : marked.joinDeps [1, 0, 1, 4] = acq := rfl
theorem noOperands : marked.joinDeps [] = .empty := rfl

theorem clearWeakens {a : View} (d : RegDep a) (clearRs args : List VReg) :
    ((d.clear clearRs).joinDeps args).le (d.joinDeps args) :=
  RegDep.joinDeps_mono (d.clear_le clearRs) args

theorem growBound {a b : View} (d : RegDep a) (h : a.le b) (args : List VReg) :
    ((d.grow h).joinDeps args).le b := by
  rw [RegDep.joinDeps_grow]
  exact View.le_trans (d.joinDeps_bound args) h

theorem frameRoundTrip {a : View} (d : RegDep a) (live : List VReg) :
    (d.pushFrame live).popFrame = d := RegDep.popFrame_pushFrame d live

private def suspended := (marked.pushFrame [1, 0]).grow advanceOneByte

theorem preserveSaved :
    ((suspended.clear [0]).set 1 later (View.le_join_left _ _)).stack = [[y, x]] := rfl
theorem preserveActive : suspended.popFrame.snapshot [0, 1] = [x, y] := rfl
theorem popEmpty : marked.popFrame = marked := rfl
theorem simultaneousSwap : (marked.jump [0, 1] [1, 0]).snapshot [0, 1] = [y, x] := rfl

private def outer := marked.call [3] [1] [0]
private def inner := outer.call [4] [3] [3]

theorem freshCallee : outer.snapshot [0, 1, 3] = [.empty, .empty, y] := rfl
theorem nestedFrames : inner.stack = [[y], [x]] := rfl
theorem nestedReturns :
    let caller := ((inner.clear [4]).ret [5, 6] [4]).ret [7, 8, 9] [5, 6]
    caller.stack = [] ∧ caller.snapshot [7, 8, 9] = [.empty, y, x] := ⟨rfl, rfl⟩

theorem callReturnStack {a : View} (d : RegDep a) (ps args live dst vals : List VReg) :
    ((d.call ps args live).ret dst vals).stack = d.stack := by
  rw [RegDep.stack_ret, RegDep.stack_call]
  rfl

end LambekSpec.ConcViewTests
