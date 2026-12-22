import LambekX86Proof.ValMachRemainder
import LambekX86Proof.ValMachIdentity
import LambekX86Proof.ValMachCutTypes

/-! Splitting at a cut preserves the index by identity. The type model
establishes that the second subtraction cannot wrap. -/
namespace LambekX86Proof.ValMach
open LambekSpec LambekBackend
open LambekBackend.ValMach (Ctx)

variable {a b m i n : Nat} {x y : Verify.Ctx} {env : Verify.Env} {r : RawState}
  {c : Ctx} {p : Prog} {f : Func} {e : Expr} {k w : UInt64}

theorem Typed.cut (typed : Typed p r c env f x)
    (pc : r.expr = .step (.mem (.splitCut a b m i n)) e)
    (cut : RawMachine.word r i = some k) (len : RawMachine.word r n = some w) :
    k.toNat ≤ w.toNat := by
  obtain ⟨_,ok⟩ := typed.checked
  rw [pc,Verify.verifyExpr] at ok
  obtain ⟨_,act,_⟩ := option_bind_some ok
  rw [Verify.step] at act
  obtain ⟨_,_,_,_,tn,ti,_⟩ := splitTypes act
  obtain ⟨_,_,_,sat⟩ := typed.sat
  obtain ⟨v,hv,sv⟩ := sat _ _ ti
  obtain ⟨u,hu,su⟩ := sat _ _ tn
  rw [RawMachine.word,hv] at cut
  rw [RawMachine.word,hu] at len
  cases u <;> try contradiction
  cases v <;> try contradiction
  cases cut
  cases len
  obtain ⟨count,⟨b,hb,last,pos,_⟩,le⟩ := sv
  obtain ⟨_,first,last',_,_⟩ := su
  cases Option.some.inj (first.symm.trans hb)
  have same := Nat.eq_of_mul_eq_mul_left pos
    (Nat.add_left_cancel (Option.some.inj (last'.symm.trans last)))
  subst count
  exact le

theorem identityOld (c : Ctx) (i a j : VReg) (rt : c.runtime a = true) (ne : j ≠ a) :
    (c.identity i a).reg j = c.reg j := by
  rcases identityCases c i a false rt with same|same <;> rw [same]
  · rw [Ctx.reg,(stable ..).1]; rfl
  simp only [renamed,Ctx.reg,Verify.Table.get_put_ne _ _ ne]

theorem Batch.cut (ok : Verify.memory env x (.splitCut a b m i n) = some y)
    (trace : Traced env f c y e)
    (read : RawMachine.word r i = some k) (len : RawMachine.word r n = some w)
    (le : k.toNat ≤ w.toNat) :
    Batch x c r y ((c.identity i a).add (.alu .sub .u64 (c.reg n) (c.reg i) b))
      (RawMachine.put (RawMachine.put r a (.word k)) b (RawMachine.num (w.toNat-k.toNat))) := by
  obtain ⟨_,_,_,u,tn,ti,head,tail,decl⟩ := splitTypes ok
  have rt : c.runtime a = true := by simp [Ctx.runtime,trace.values decl]; rfl
  have lt : a < u.vs.size := by rw [head.size]; exact Nat.lt_succ_self _
  apply (Batch.copy head.fresh lt rt (valBound ti) read).trans
  apply Batch.slot (by rw [tail.fresh]; exact Nat.le_refl _) (by rw [tail.size]; exact Nat.lt_succ_self _)
    (w := .ofNat (w.toNat-k.toNat)) rfl (.word rfl)
  intro v hv al bound dst
  have old {j z} (small : j < x.vs.size) (word : RawMachine.word r j = some z) :
      v (c.reg j) = z := by
    rw [← head.fresh] at small
    have ne := Nat.ne_of_lt small
    rw [← identityOld c i a j rt ne]
    apply hv.word al bound _ (Nat.lt_trans small lt)
    rw [RawMachine.word,RawMachine.put,SortedMap.find?_insert_ne _ _ ne]
    exact word
  apply Arithmetic.alu
  rw [old (valBound ti) read,old (valBound tn) len,dst,subWord le,UInt64.ofNat_toNat]

end LambekX86Proof.ValMach
