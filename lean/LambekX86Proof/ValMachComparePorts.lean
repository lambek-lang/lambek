import LambekX86Proof.ValMachCompare
import LambekX86Proof.ValMachBirth
import LambekX86Proof.ValMachCurrent

/-! Shared results are bound before the branch. Only the two strict
orderings also bind the remainder. -/
namespace LambekX86Proof.ValMach
open LambekSpec LambekBackend
open LambekBackend.ValMach (Ctx)

structure Positions (x y : Verify.Ctx) (pre one post rem : Nat) : Prop where
  start : pre = x.vs.size
  witness : one = pre + 1
  tail : post = one + 1
  last : rem = post + 1
  limit : rem < y.vs.size

structure RegisterExtension (x y : Verify.Ctx) (c : Ctx) (r out : RawState) : Prop where
  cap : Captures x c r y c out
  state : {out with regs := r.regs} = r
  range : ∀ {low}, y.vs.size ≤ low → RawRange r low → RawRange out low
  aliases : Aliases c out
  words : ∃ v, WordEnv out v

variable {x y : Verify.Ctx} {r out : RawState} {c : Ctx} {u v w : UInt64}
  {low pre one post rem i : Nat}

theorem Positions.prefix (pos : Positions x y pre one post rem)
    (al : Aliases c r) (bd : Bound c x) (words : ∃ v, WordEnv r v) (zero : c.runtime one = false) :
    RegisterExtension x y c r (idxResult r u w pre one post) := by
  obtain ⟨_,env⟩ := words
  obtain ⟨_,env'⟩ := env.put (val := .word u) (w := u) rfl pre
  obtain ⟨a,b,d,e,h⟩ := pos
  have fresh : x.vs.size ≤ pre := by omega
  have next : x.vs.size ≤ one := by omega
  have last : x.vs.size ≤ post := by omega
  have result := ((al.extra (a := .word u) bd fresh (by intros; contradiction)).extra
    (a := .zeroSlot) bd next (fun _ => zero)).extra
    (a := RawMachine.num (w.toNat-u.toNat-1)) bd last (by intros; contradiction)
  refine ⟨⟨rfl,by omega,?_,.refl _,fun _ h => h⟩,rfl,?_,result,
    (env'.zero one).put (val := RawMachine.num (w.toNat-u.toNat-1)) (w := .ofNat _) rfl post⟩
  · intro j lt
    simp only [idxResult,RawMachine.put,SortedMap.find?_insert_ne _ _ (by omega : j ≠ post),
      SortedMap.find?_insert_ne _ _ (by omega : j ≠ one),SortedMap.find?_insert_ne _ _ (by omega : j ≠ pre)]
  intro low lim range
  exact ((range.put (d := pre) (by omega)).put (d := one) (by omega)).put (by omega)

theorem Positions.full (pos : Positions x y pre one post rem)
    (al : Aliases c r) (bd : Bound c x) (words : ∃ v, WordEnv r v) (zero : c.runtime one = false) :
    RegisterExtension x y c r (fullResult r u v w pre one post rem) := by
  have first := pos.prefix (u := u) (w := w) al bd words zero
  have fresh : x.vs.size ≤ rem := by obtain ⟨_,_,_,_,_⟩ := pos; omega
  obtain ⟨_,env⟩ := first.words
  refine ⟨⟨rfl,first.cap.grows,?_,.refl _,fun _ h => h⟩,rfl,
    fun lim old => (first.range lim old).put (Nat.lt_of_lt_of_le pos.limit lim),
    first.aliases.extra bd fresh (by intros; contradiction),env.put (w := residual u v) rfl rem⟩
  intro j lt
  rw [fullResult,RawMachine.put,SortedMap.find?_insert_ne _ _ (by omega : j ≠ rem)]
  exact first.cap.regs j lt

theorem Positions.values {z : Values} (pos : Positions x y pre one post rem)
    (sc : Scoped (fullResult r u v w pre one post rem) y z) :
    z pre = u ∧ z post = UInt64.ofNat (w.toNat - u.toNat - 1) ∧ z rem = residual u v := by
  obtain ⟨a,b,d,e,h⟩ := pos
  have hp : pre < y.vs.size := by omega
  have ht : post < y.vs.size := by omega
  refine ⟨sc.read hp ?_,sc.read ht ?_,sc.read h ?_⟩
  · simp only [fullResult,idxResult,RawMachine.put,
      SortedMap.find?_insert_ne _ _ (by omega : pre ≠ rem),SortedMap.find?_insert_ne _ _ (by omega : pre ≠ post),
      SortedMap.find?_insert_ne _ _ (by omega : pre ≠ one),SortedMap.find?_insert_same]
  · rw [fullResult,RawMachine.put,SortedMap.find?_insert_ne _ _ (by omega : post ≠ rem)]
    exact SortedMap.find?_insert_same ..
  · exact SortedMap.find?_insert_same ..

theorem RegisterExtension.prior {z : Values} (h : RegisterExtension x y c r out)
    (sc : Scoped out y z) (words : ∃ v, WordEnv r v) : Scoped r x z :=
  sc.prior words h.cap.heap h.cap.grows h.cap.regs

end LambekX86Proof.ValMach
