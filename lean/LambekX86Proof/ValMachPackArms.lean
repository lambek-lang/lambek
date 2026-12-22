import LambekX86Proof.ValMachArmSlots

/-! The verifier's pack dispatch context consumes only the incoming
capability. Arm-local value and witness ports are disjoint intervals. -/
namespace LambekX86Proof.ValMach
open LambekSpec LambekBackend
open LambekSpec.Verify
open LambekSpec.SoundnessMemPack.Opening

variable {env : Env} {x y : Ctx} {pid pv k : Nat} {ps : List PoolRef}
  {tag tok : Option Nat} {xs : List Nat} {ss : List OpenPackArmSpec}
  {arms : List Arm} {spec : OpenPackArmSpec}

private theorem zipSuffix {ds zs : List Nat} {vs ws : List V} (left : ds.length = vs.length)
    (right : zs.length = ws.length) {j : Nat} (mem : j ∈ zs) :
    ∃ t ∈ ws, (j,t) ∈ (ds ++ zs).zip (vs ++ ws) := by
  induction ds generalizing vs with
  | nil =>
    cases vs with
    | nil =>
      obtain ⟨i,get⟩ := SoundnessBranch.atIndex mem
      obtain ⟨t,hit⟩ := SoundnessBranch.sized (ys := ws) get (Nat.le_of_eq right)
      exact ⟨t,List.mem_of_getElem? hit,List.mem_of_getElem? (SoundnessBranch.zipIndex get hit)⟩
    | cons => cases left
  | cons d ds ih =>
    cases vs with
    | nil => cases left
    | cons a vs =>
      obtain ⟨t,inside,m⟩ := ih (Nat.succ.inj left)
      exact ⟨t,inside,.tail _ m⟩

theorem packArms (ok : openArms env x pid ps pv tag xs tok ss = some (y,arms))
    {pd} (decl : env.packIndex.get pid = some pd)
    (valid : ∀ a ∈ pd.arms, validArm env pd a = true) (get : ss[k]? = some spec) :
    (∀ a ∈ arms, a.shared = false) ∧ ∃ a, listGet arms k = some a ∧
      a.vs.map Prod.fst = spec.valDsts ++ spec.zeroWitDsts ∧
      ∀ j ∈ spec.zeroWitDsts, ∃ t, (j,t) ∈ a.vs ∧ t.isZeroSlot = true := by
  obtain ⟨_,hit,ok⟩ := option_bind_some ok
  rw [decl] at hit
  cases hit
  obtain ⟨_,gd,ok⟩ := option_bind_some ok
  obtain ⟨⟨deps,o,_⟩,_,ok⟩ := option_bind_some ok
  obtain ⟨_,map,ok⟩ := option_bind_some ok
  cases ok
  constructor
  · intro a mem
    obtain ⟨⟨arm,s⟩,_,run⟩ := mapMHit map mem
    cases o
    case' own => dsimp only at run; obtain ⟨_,_,run⟩ := option_bind_some run
    all_goals
      obtain ⟨⟨_,_,_⟩,_,run⟩ := option_bind_some run
      obtain ⟨_,_,run⟩ := option_bind_some run
      obtain ⟨_,_,run⟩ := option_bind_some run
      cases run
      rfl
  have count := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp (guarded gd)).2
  obtain ⟨arm,atA⟩ := SoundnessBranch.sized get (Nat.le_of_eq count.symm)
  obtain ⟨a,atB,step⟩ := (mapM_inv map).2 _ _ (SoundnessBranch.zipIndex atA get)
  let bind := fun (args : List V × List V × List C) => do
    guard (spec.valDsts.length == args.1.length)
    armOf (spec.valDsts ++ spec.zeroWitDsts) (args.1 ++ args.2.1) spec.capDsts args.2.2 spec.binders
  have norm : (projectArm env arm ps spec.binders deps o >>= bind) = some a := by
    cases o with
    | ro => exact step
    | own =>
      dsimp only at step
      obtain ⟨_,ren,step⟩ := option_bind_some step
      unfold projectArm
      dsimp only
      rw [ren]
      exact step
  obtain ⟨⟨vals,zeros,caps⟩,proj,run⟩ := option_bind_some norm
  obtain ⟨_,check,run⟩ := option_bind_some run
  obtain ⟨_,sizes,eq⟩ := option_bind_some run
  cases eq
  have left : spec.valDsts.length = vals.length := Nat.beq_eq.mp (guarded check)
  have total := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp (guarded sizes)).1
  refine ⟨_,(listGet_eq ..).trans atB,List.map_fst_zip (Nat.le_of_eq total),?_⟩
  rw [List.length_append,List.length_append,left] at total
  intro j mem
  obtain ⟨t,m,port⟩ := zipSuffix left (Nat.add_left_cancel total) mem
  exact ⟨t,port,projecting (valid arm (List.mem_of_getElem? atA)) proj t m⟩

end LambekX86Proof.ValMach
