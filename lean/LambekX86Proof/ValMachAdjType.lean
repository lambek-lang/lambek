import LambekX86Proof.ValMachPartition
import LambekX86Proof.ValMachBinary

/-! Address equality suffices for adjacency because both pointers have
the same nominal cell, including at the one-past endpoint. -/
namespace LambekX86Proof.ValMach
open LambekSpec LambekBackend
open LambekSpec.Verify

variable {p : Prog} {x y : Ctx} {env : Env} {f : Func} {es : List Expr}
  {a b d n k : Nat} {arms : List Arm} {r : RawState} {c : LambekBackend.ValMach.Ctx}

theorem adjType (ok : narrow env x k (.brAdj a n b d) = some (y,arms)) :
    ∃ t u cell lo hi off stop, x.val a = some (.ptr t (.cell cell) lo hi) ∧
      x.val b = some (.ptr u (.cell cell) off stop) ∧ x.val n = some (.len 1 lo hi) ∧
      y = x ∧ arms = specs d (.eqPos hi off) := by
  obtain ⟨_,left,ok⟩ := option_bind_some ok
  split at ok <;> try contradiction
  obtain ⟨_,right,ok⟩ := option_bind_some ok
  split at ok <;> try contradiction
  obtain ⟨_,gd,ok⟩ := option_bind_some ok
  cases ok
  obtain ⟨eq,len⟩ := Bool.and_eq_true_iff.mp (guarded gd)
  obtain ⟨rfl,_⟩ := of_decide_eq_true eq
  exact ⟨_,_,_,_,_,_,_,left,right,of_decide_eq_true len,rfl,rfl⟩

theorem Typed.adjacent {l i j o w}
    (ty : Typed p r c env f x) (pc : r.expr = .branch (.brAdj a n b d) es)
    (left : r.regs.find? a = some (.ptr l i)) (right : r.regs.find? b = some (.ptr j o))
    (len : RawMachine.word r n = some w) :
    l = j ∧ ∃ blk, r.heap.getBlock l = some blk ∧ i+w.toNat ≤ blk.size ∧ o ≤ blk.size := by
  obtain ⟨_,ok⟩ := ty.checked
  rw [pc,verifyExpr] at ok
  obtain ⟨⟨_,_⟩,test,_⟩ := option_bind_some ok
  obtain ⟨_,_,cell,_,_,_,_,lty,rty,nty,_⟩ := adjType test
  obtain ⟨_,_,inst,sat⟩ := ty.sat
  obtain ⟨_,one,sp⟩ := sat _ _ lty
  obtain ⟨_,two,sq⟩ := sat _ _ rty
  obtain ⟨v,three,sv⟩ := sat _ _ nty
  rw [left] at one
  rw [right] at two
  cases one
  cases two
  rw [RawMachine.word,three] at len
  cases v <;> try contradiction
  cases len
  obtain ⟨blk,_,_,_,get,cell₁,start,stop,_,limit,_⟩ := sp
  obtain ⟨blk',_,_,_,get',cell₂,_,_,le,bound,_⟩ := sq
  change inst.evalNom .cell cell = some blk.loc at cell₁
  change inst.evalNom .cell cell = some blk'.loc at cell₂
  rw [show blk.loc = l from RawHeap.loc_of_find get] at cell₁
  rw [show blk'.loc = j from RawHeap.loc_of_find get'] at cell₂
  cases Option.some.inj (cell₁.symm.trans cell₂)
  cases Option.some.inj (get.symm.trans get')
  obtain ⟨_,first,last,_⟩ := sv
  cases Option.some.inj (first.symm.trans start)
  cases Option.some.inj (last.symm.trans stop)
  exact ⟨rfl,_,get,by simpa using limit,Nat.le_trans le bound⟩

end LambekX86Proof.ValMach
