import LambekX86Proof.ValMachFieldTypes

/-! A partition gives two consecutive lengths in the same allocation. -/
namespace LambekX86Proof.ValMach
open LambekSpec LambekBackend
open LambekSpec.Verify
open LambekSpec.SoundnessMemPack (partLengths)

variable {p : Prog} {r : RawState} {c : LambekBackend.ValMach.Ctx}
  {env : Env} {x y : Ctx} {f : Func} {e : Expr}
  {d u stride ptr n k l o : Nat} {w : UInt64}

theorem partitionTypes (ok : memory env x (.ptrSplit d u stride ptr n k) = some y) :
    Segment x y [d,u] ∧ ptr < x.vs.size ∧ n < x.vs.size := by
  obtain ⟨_,hv,ok⟩ := option_bind_some ok
  split at ok <;> try contradiction
  obtain ⟨_,_,ok⟩ := option_bind_some ok
  obtain ⟨_,part,ok⟩ := option_bind_some ok
  exact ⟨Segment.bind ok,valBound hv,valBound (partLengths part).1⟩

theorem Typed.partition (ty : Typed p r c env f x)
    (pc : r.expr = .step (.mem (.ptrSplit d u stride ptr n k)) e)
    (raw : r.regs.find? ptr = some (.ptr l o))
    (len : RawMachine.word r n = some w) :
    ∃ b, r.heap.getBlock l = some b ∧ o+stride*w.toNat ≤ b.size := by
  obtain ⟨_,ok⟩ := ty.checked
  rw [pc,verifyExpr] at ok
  obtain ⟨_,act,_⟩ := option_bind_some ok
  rw [Verify.step,memory] at act
  obtain ⟨_,hv,act⟩ := option_bind_some act
  split at act <;> try contradiction
  obtain ⟨_,_,act⟩ := option_bind_some act
  obtain ⟨_,part,_⟩ := option_bind_some act
  obtain ⟨hj,hk⟩ := partLengths part
  obtain ⟨_,_,_,sat⟩ := ty.sat
  obtain ⟨_,hit,ptrSat⟩ := sat _ _ hv
  rw [raw] at hit
  cases hit
  obtain ⟨_,_,_,_,read,_,start,last,_,limit,_⟩ := ptrSat
  obtain ⟨a,ha,sa⟩ := sat _ _ hj
  obtain ⟨b,_,sb⟩ := sat _ _ hk
  rw [RawMachine.word,ha] at len
  cases a <;> try contradiction
  cases len
  cases b <;> try contradiction
  obtain ⟨_,first,mid,_,_⟩ := sa
  obtain ⟨_,mid',stop,_,_⟩ := sb
  cases Option.some.inj (first.symm.trans start)
  cases Option.some.inj (mid'.symm.trans mid)
  cases Option.some.inj (last.symm.trans stop)
  exact ⟨_,read,Nat.le_trans (Nat.le_add_right ..) limit⟩

end LambekX86Proof.ValMach
