import LambekLang.PSTT.ToKexpEncode

namespace LambekLang.PSTT.Quot

/-- Only one endpoint needs to vary. Transport in the lifted row of R. -/
theorem effective (A : Type) (R : A → A → Prop)
    (refl : ∀ a, R a a) (symm : ∀ a b, R a b → R b a)
    (trans : ∀ a b c, R a b → R b c → R a c)
    (a b : A) (h : Quot.mk R a = Quot.mk R b) : R a b :=
  let row : Quot R → Prop := Quot.lift (R a) fun x y hr =>
    propext ⟨fun hx => trans a x y hx hr, fun hy => trans a y x hy (symm x y hr)⟩
  Eq.subst (motive := row) h (refl a)

/-- Keep the permutation extension independent of extensionality. -/
theorem move (T : Type) (x : T) (xs ys : List T) :
    List.Perm (xs ++ x :: ys) (x :: (xs ++ ys)) := by
  induction xs with
  | nil => exact .refl _
  | cons y _ ih => exact (List.Perm.cons y ih).trans (.swap x y _)

theorem rightId (T : Type) (xs : List T) : xs ++ [] = xs := by
  induction xs with
  | nil => rfl
  | cons x _ ih => exact congrArg (List.cons x) ih

theorem commute (T : Type) (xs ys : List T) : List.Perm (xs ++ ys) (ys ++ xs) := by
  induction xs with
  | nil => exact Eq.subst (motive := List.Perm ys) (rightId T ys).symm (.refl ys)
  | cons x xs ih => exact (List.Perm.cons x ih).trans (move T x ys xs).symm

theorem length (T : Type) (xs ys : List T) (h : List.Perm xs ys) :
    xs.length = ys.length := by
  induction h with
  | nil | swap => rfl
  | cons _ _ ih => exact congrArg Nat.succ ih
  | trans _ _ ih jk => exact ih.trans jk

theorem nonempty (T : Type) (xs ys : List T) (h : List.Perm xs ys) :
    (xs.length = 0 → False) = (ys.length = 0 → False) :=
  congrArg (fun n => n = 0 → False) (length T xs ys h)

def permSlice : ByteArray := psttSlice%[List.Perm.refl, List.Perm.symm, List.Perm.trans,
  LambekLang.PSTT.Quot.commute, List.Perm.append,
  LambekLang.PSTT.Quot.length, LambekLang.PSTT.Quot.nonempty]
def primitiveSlice : ByteArray := psttSlice%[Quot]
def soundSlice : ByteArray := psttSlice%[Quot, Quot.sound]
def exactSlice : ByteArray := psttSlice%[Quot, propext, LambekLang.PSTT.Quot.effective]
def binarySlice : ByteArray := psttSlice%[Quot, Quot.sound, LambekLang.PSTT.Support.funExt]
def constructiveFullSlice : ByteArray :=
  psttSlice%[propext, Quot, Quot.sound, LambekLang.PSTT.Quot.effective, LambekLang.PSTT.Support.funExt]

end LambekLang.PSTT.Quot
