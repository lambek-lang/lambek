import LambekX86Proof.ValMachMeasureReplay
import LambekX86Proof.ValMachSlot

/-! The selected ISA capability is a required barrier. Both machines
use the same capability map throughout the replay. -/
namespace LambekX86Proof.ValMach
open LambekSpec LambekBackend
open LambekBackend.ValMach (Ctx)

variable {v : Values} {s : MSSAState} {r : RawState} {a : MSSAMachine} {c : Ctx}
  {d n : Nat} {feat : IsaFeat}

theorem LocalOp.feature (caps : r.caps = s.caps)
    (eq : v d = if r.caps feat then 1 else 0) : LocalOp a s c r v (.hasFeat feat d) := by
  refine ⟨(fun tr facts => tr.regular facts trivial (by intro _ _ he; cases he) (by intro _ _ _ _ he; cases he)),?_⟩
  intro num
  let w := shadow s r num
  have event : Event (model a v) v false ⟨w,c.epoch⟩ (.hasFeat feat d) ⟨w,c.epoch+1⟩ := by
    refine ⟨?_,by intro h; contradiction,rfl⟩
    change Emits _ _ _ _ _
    intro t same _
    have map : t.caps = s.caps := by
      have eq := congrArg (fun z : MSSAState => z.caps) same
      exact eq
    refine ⟨t.put d (.word (v d)),[],?_,?_,updatePut (val := .word (v d)) rfl,rfl⟩
    · rw [stepMSSAInstr,map,eq,caps]
      rfl
    rw [List.append_nil]
    exact same
  refine ⟨?_,trivial,by intro h; contradiction,?_⟩
  · intro j hd
    cases hd
    refine ⟨?_,by intros; contradiction,by intros; contradiction,by intros; contradiction⟩
    intro _ h; cases h; rfl
  intro _
  refine ⟨_,⟨event,(fun h => h),fun _ => rfl⟩,?_⟩
  unfold finish Ctx.add chain marker
  dsimp only [MSSAInstr.defs,MSSAInstr.pureRemovable,Bool.false_and,Bool.false_eq_true,↓reduceIte]
  split
  · exact ⟨markerEvent ..,(fun h => h),fun _ => rfl⟩
  rfl

variable {p : Prog} {x last : Verify.Ctx} {env : Verify.Env} {f : Func} {es : List Expr}

theorem featureTest : TestInfo p c x r (.brHasFeat feat d) n (if r.caps feat then 0 else 1) := by
  apply scratchTest (op := MSSAInstr.hasFeat feat) (pred := MachCond.hasFeat feat)
    (word := if r.caps feat then 1 else 0) (fun _ => rfl)
  · intro j v _ _ _ hit
    rw [condition,hit]
    cases r.caps feat <;> rfl
  · rintro _ _ _ (eq|eq|⟨_,eq⟩) <;> cases eq
  intro types a s low high h w _ dst _
  exact LocalOp.feature h.caps dst

theorem featureInfo
    (valid : Verify.verifyExpr env f x (.branch (.brHasFeat feat d) es) = some last)
    (shape : ∀ e ∈ es, ScalarTree e) :
    BranchInfo p c env f x last r (.brHasFeat feat d) es := by
  intro k y e get narrow
  cases narrow
  rw [Verify.verifyExpr] at valid
  obtain ⟨⟨_,_⟩,nar,valid⟩ := option_bind_some valid
  obtain ⟨_,fold,arms⟩ := option_bind_some valid
  obtain ⟨mem,l,b,le,upper,good,loop,checkedAt⟩ :=
    (armsSize arms (fun e mem => (shape e mem).grows)).2 _ e get
  have tr := fun ft => fun h : TypeReplay.CheckedExpr env f ft x (.branch (.brHasFeat feat d) es) =>
    checkedAt ft (branchTrace nar fold h)
  cases nar
  refine ⟨mem,l,b,upper,good,loop.trans (reserveLoop fold),tr,rfl,rfl,?_,featureTest⟩
  intro t u z b erased _ _ _ entry
  cases erased <;> cases entry <;> exact ⟨rfl,Batch.grow r t (Nat.le_trans (reserveSize fold) le)⟩

end LambekX86Proof.ValMach
