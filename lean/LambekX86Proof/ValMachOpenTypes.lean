import LambekX86Proof.ValMachPackLive

/-! Opening the only arm of a unit-discriminant pack. The slot reads
are physical and each extra witness is erased, including read-only views. -/
namespace LambekX86Proof.ValMach
open LambekSpec LambekBackend
open LambekSpec.Verify
open LambekSpec.SoundnessMemPack.Opening

variable {env : Env} {x y : Ctx} {k pv : Nat} {ps : List PoolRef}
  {q : NomQuant} {tok : Option Nat} {slots ds zs cs : List Nat}
  {deps : List Bool} {owner : PackOwner PoolRef} {pd : PackDecl} {arm : PackArm}
  {vals zeros : List V} {caps : List C}

theorem slotFrame {tag} (ok : packIn x pd k ps pv tag slots tok = some (deps,owner,y)) :
    Frame x y ∧ ∀ j ∈ slots, ∃ t, x.val j = some t ∧ t.isZeroSlot = false := by
  have checked : slotDeps x k ps pv slots owner = some deps ∧
      afterSlots x pd k ps pv tok owner deps = some (deps,owner,y) := by
    cases tag with
    | none => exact slotCheck ok
    | some j =>
      obtain ⟨_,_,ok⟩ := option_bind_some ok
      dsimp only at ok
      cases hit : x.val j <;> rw [hit] at ok <;> try contradiction
      rename_i v
      cases v <;> try contradiction
      rename_i _ _ _ o
      dsimp only [Option.bind_eq_bind,Option.bind_some] at ok
      obtain ⟨_,_,ok⟩ := option_bind_some ok
      have norm : (slotDeps x k ps pv slots o >>= afterSlots x pd k ps pv tok o) =
          some (deps,owner,y) := by
        cases o with
        | own => exact ok
        | ro => cases tok <;> exact ok
      obtain ⟨ds,map,use⟩ := option_bind_some norm
      cases o with
      | own =>
        obtain ⟨_,_,step⟩ := option_bind_some use
        obtain ⟨_,_,eq⟩ := option_bind_some step
        cases eq
        exact ⟨map,use⟩
      | ro =>
        obtain ⟨_,_,step⟩ := option_bind_some use
        cases tok <;> try cases step
        obtain ⟨_,_,eq⟩ := option_bind_some step
        cases eq
        exact ⟨map,use⟩
  obtain ⟨input,last⟩ := checked
  constructor
  · cases owner with
    | own =>
      obtain ⟨_,_,last⟩ := option_bind_some last
      obtain ⟨_,fold,out⟩ := option_bind_some last
      cases out
      cases tok with
      | none => cases fold; exact .refl _
      | some =>
        rw [Option.toList_some,List.foldlM_cons] at fold
        obtain ⟨_,use,res⟩ := option_bind_some fold
        cases res
        exact Frame.use use
    | ro =>
      obtain ⟨_,_,last⟩ := option_bind_some last
      cases tok <;> try contradiction
      obtain ⟨_,_,out⟩ := option_bind_some last
      cases out
      exact .refl _
  intro j hit
  rw [← firsts slots 0] at hit
  obtain ⟨⟨r,i⟩,m,eq⟩ := List.mem_map.mp hit
  cases eq
  clear ok last
  unfold slotDeps at input
  generalize slots.zipIdx = ls at input m
  induction ls generalizing deps with
  | nil => cases m
  | cons a ls ih =>
    rw [List.mapM_cons] at input
    obtain ⟨_,one,input⟩ := option_bind_some input
    obtain ⟨_,tail,_⟩ := option_bind_some input
    rcases List.mem_cons.mp m with e|mem
    · cases e
      obtain ⟨t,ty,one⟩ := option_bind_some one
      obtain ⟨_,test,_⟩ := option_bind_some one
      exact ⟨t,ty,by rw [of_decide_eq_true (guarded test)]; rfl⟩
    exact ih tail mem

theorem projecting (good : validArm env pd arm = true)
    (ok : projectArm env arm ps q deps owner = some (vals,zeros,caps)) :
    ∀ z ∈ zeros, z.isZeroSlot = true := by
  cases owner with
  | ro => exact roZeros (roArmTypes_sound ok).witnesses (fun _ m => nomatch m)
  | own =>
    obtain ⟨_,_,ok⟩ := option_bind_some ok
    obtain ⟨_,_,ok⟩ := option_bind_some ok
    obtain ⟨_,_,ok⟩ := option_bind_some ok
    cases ok
    obtain ⟨_,run⟩ := Option.isSome_iff_exists.mp good
    obtain ⟨_,g,_⟩ := option_bind_some run
    have check := guarded g
    simp only [Bool.and_eq_true] at check
    intro z mem
    obtain ⟨t,inside,rfl⟩ := List.mem_map.mp mem
    have eq := List.all_eq_true.mp check.1.1.2 t inside
    cases t <;> exact eq

private theorem findZero {j : Nat} (len : zs.length = zeros.length) (mem : j ∈ zs) :
    ∃ ty ∈ zeros, (zs.zip zeros).lookup j = some ty := by
  induction zs generalizing zeros with
  | nil => cases mem
  | cons d zs ih =>
    cases zeros with
    | nil => cases len
    | cons ty zeros =>
      by_cases eq : j = d
      · subst j
        exact ⟨ty,.head _,by simp⟩
      obtain ⟨v,hv,hit⟩ := ih (Nat.succ.inj len) ((List.mem_cons.mp mem).resolve_left eq)
      exact ⟨v,.tail _ hv,by rw [List.zip_cons_cons,List.lookup_cons]; rw [show (j == d) = false by simp [eq],hit]⟩

theorem openTypes (ok : memory env x (.openPack k ps pv q slots tok ds zs cs) = some y) :
    ∃ pd arm t, env.packIndex.get k = some pd ∧ pd.arms = [arm] ∧
      Segment x t ds ∧ Segment t y zs ∧
      (∀ j ∈ slots, ∃ ty, x.val j = some ty ∧ ty.isZeroSlot = false) ∧
      (validArm env pd arm = true → ∀ j ∈ zs, ∃ ty, y.val j = some ty ∧ ty.isZeroSlot = true) := by
  obtain ⟨pd,arm,_,_,_,vals,zeros,_,get,_,arms,inp,proj,bindings⟩ := openInv ok
  obtain ⟨frame,live⟩ := slotFrame inp
  obtain ⟨_,fresh,bindings⟩ := option_bind_some bindings
  obtain ⟨t,bind,bindings⟩ := option_bind_some bindings
  obtain ⟨_,proof,done⟩ := option_bind_some bindings
  have endFrame := Frame.binds done
  refine ⟨pd,arm,t,get,arms,(Segment.bind bind).before (frame.trans (Frame.fresh fresh)),
    (Segment.bind proof).after endFrame,live,?_⟩
  intro valid j mem
  have all := projecting valid proj
  obtain ⟨len,_,_,_,lookup⟩ := Ctx.bindVs_inv proof
  have found : ∃ ty ∈ zeros, (zs.zip zeros).lookup j = some ty := by
    exact findZero len mem
  obtain ⟨ty,m,hit⟩ := found
  exact ⟨ty,by rw [Ctx.val,endFrame.vs,← Ctx.val,lookup,hit]; rfl,all ty m⟩

theorem openFrame {pid : Nat} {tag : Option Nat} {xs : List Nat}
    {ss : List OpenPackArmSpec} {arms : List Arm} (ok : openArms env x pid ps pv tag xs tok ss = some (y,arms)) :
    Frame x y ∧ ∀ j ∈ xs, ∃ t, x.val j = some t ∧ t.isZeroSlot = false := by
  obtain ⟨_,_,ok⟩ := option_bind_some ok
  obtain ⟨_,_,ok⟩ := option_bind_some ok
  obtain ⟨⟨_,_,_⟩,inp,ok⟩ := option_bind_some ok
  obtain ⟨_,_,ok⟩ := option_bind_some ok
  cases ok
  exact slotFrame inp

end LambekX86Proof.ValMach
