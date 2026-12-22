import LambekX86Proof.ValMachBinary
import LambekX86Proof.ValMachFieldTypes

/-! Address refinement and conversion to a typed pool slice. -/
namespace LambekX86Proof.ValMach
open LambekSpec LambekSpec.Verify

variable {env : Env} {x y : Ctx} {j d a k n dl : Nat} {arms : List Arm} {t : E}

theorem alignType (ok : narrow env x k (.brAligned j a d) = some (y,arms)) :
    ∃ cell lo, y = x ∧ arms = specs d (.align cell lo a) := by
  obtain ⟨_,_,ok⟩ := option_bind_some ok
  split at ok <;> try contradiction
  obtain ⟨_,_,ok⟩ := option_bind_some ok
  cases ok
  exact ⟨_,_,rfl,rfl⟩

theorem podType (ok : narrow env x k (.brPoolCastPod t j n d dl) = some (y,arms)) :
    y = x ∧ ∃ u r dep lo hi stride, x.val j = some (.ptr u (.pool r dep) lo hi) ∧
      x.val n = some (.len 1 lo hi) ∧ t.isPod env.toProg.schema = true ∧
      env.sizeOfElem t = some stride ∧
      arms = [{vs := [(d,.ptr t (.pool r dep) lo hi),(dl,.len stride lo hi)]},{}] := by
  obtain ⟨_,get,ok⟩ := option_bind_some ok
  split at ok <;> try contradiction
  obtain ⟨_,gd,ok⟩ := option_bind_some ok
  obtain ⟨_,size,ok⟩ := option_bind_some ok
  cases ok
  have good := guarded gd
  simp only [Bool.and_eq_true] at good
  exact ⟨rfl,_,_,_,_,_,_,get,of_decide_eq_true good.1.1.1.2,good.2,size,rfl⟩

theorem podPositive {p : Prog} {stride : Nat} (idx : index p = some env)
    (sc : schemaOK env = true) (pod : t.isPod p.schema = true)
    (size : t.byteSize? p.wordWidth p.schema = some stride) : 0 < stride := by
  cases t with
  | bits rep flag =>
    cases size
    cases rep with
    | int w | float w => cases w <;> decide
    | vec sh => obtain ⟨w,_⟩ := sh; cases w <;> exact Nat.zero_lt_succ _
  | pack => cases pod
  | data id ps =>
    rw [ElemTy.byteSize?] at size
    cases get : p.schema.lookup? id <;> rw [get] at size <;> try contradiction
    cases size
    have ok := Static.layout_of_get idx sc ((index_layouts idx id).trans get)
    unfold layout at ok
    repeat rw [Bool.and_eq_true] at ok
    have ne := ok.1.1.1.2
    exact Nat.pos_of_ne_zero (fun e => by rw [e] at ne; cases ne)

end LambekX86Proof.ValMach
