import LambekX86Proof.ValMachOpenTypes

/-! Address provenance, input scope and output intervals for typed
memory transfers. A take or put additionally updates the memory token. -/
namespace LambekX86Proof.ValMach
open LambekSpec LambekBackend
open LambekSpec.Verify

variable {x y : Ctx} {env : Env} {t : E} {r o k : Nat} {xs ts : List Nat}
  {feat out tok : Option Nat} {pk : Option (Nat × Option Nat)}
  {write dep : Bool} {owner : PackOwner PoolRef}

theorem addressFrame (ok : access env x r o k ts feat out write = some (t,dep,owner,y)) :
    Frame x y ∧ ∃ c lo hi, x.val r = some (.ptr t c lo hi) := by
  obtain ⟨_,addr,ok⟩ := option_bind_some ok
  obtain ⟨_,get,addr⟩ := option_bind_some addr
  split at addr <;> try contradiction
  obtain ⟨_,_,addr⟩ := option_bind_some addr
  obtain ⟨_,_,addr⟩ := option_bind_some addr
  cases addr
  obtain ⟨_,_,ok⟩ := option_bind_some ok
  split at ok
  · obtain ⟨_,use,ok⟩ := option_bind_some ok
    obtain ⟨_,bind,ok⟩ := option_bind_some ok
    cases ok
    exact ⟨(Frame.use use).trans (Frame.bind bind),_,_,_,get⟩
  · obtain ⟨_,_,ok⟩ := option_bind_some ok
    split at ok <;> try contradiction
    obtain ⟨_,_,ok⟩ := option_bind_some ok
    cases ok
    exact ⟨.refl _,_,_,_,get⟩
  · split at ok
    · obtain ⟨_,_,ok⟩ := option_bind_some ok
      cases ok
      exact ⟨.refl _,_,_,_,get⟩
    split at ok <;> obtain ⟨_,_,ok⟩ := option_bind_some ok <;> cases ok <;>
      exact ⟨.refl _,_,_,_,get⟩
  contradiction

theorem dataOutSegment (ok : dataOut env x t xs pk dep owner = some y) :
    Segment x y xs := by
  unfold dataOut at ok
  split at ok
  · exact .bind ok
  · rename_i pid ps reps pv token
    obtain ⟨_,_,ok⟩ := option_bind_some ok
    obtain ⟨_,_,ok⟩ := option_bind_some ok
    obtain ⟨_,fresh,ok⟩ := option_bind_some ok
    obtain ⟨_,tags,ok⟩ := option_bind_some ok
    cases tags
    obtain ⟨z,slots,cap⟩ := option_bind_some ok
    have names := Segment.fold (xs := xs.zipIdx) (id := Prod.fst)
      (ty := fun a => .packSlot pid ps pv a.2 dep owner) slots
    rw [firsts] at names
    apply (names.before (Frame.fresh fresh)).after
    cases token with
    | none => cases cap; exact .refl _
    | some =>
      rw [Option.toList_some,List.foldlM_cons] at cap
      obtain ⟨_,act,eq⟩ := option_bind_some cap
      cases eq
      exact Frame.bind act
  contradiction

theorem dataInFrame (ok : dataIn env x t xs tok = some y) :
    Frame x y ∧ ∀ i ∈ xs, ∃ ty, x.val i = some ty ∧ ty.isZeroSlot = false := by
  unfold dataIn at ok
  split at ok
  · obtain ⟨_,g,eq⟩ := option_bind_some ok
    cases eq
    have args := (Bool.and_eq_true_iff.mp (guarded g)).2
    cases xs with
    | nil => exact ⟨.refl _,fun _ mem => nomatch mem⟩
    | cons j xs =>
      simp only [Ctx.args,List.length_cons,List.length_nil,beq_iff_eq,
        Bool.and_eq_true,Nat.succ.injEq,List.length_eq_zero_iff] at args
      obtain ⟨rfl,all⟩ := args
      rw [List.zip_cons_cons,List.all_cons] at all
      refine ⟨.refl _,?_⟩
      intro i mem
      cases List.mem_singleton.mp mem
      exact ⟨_,of_decide_eq_true (Bool.and_eq_true_iff.mp all).1,rfl⟩
  · split at ok <;> try contradiction
    obtain ⟨_,_,ok⟩ := option_bind_some ok
    split at ok <;> try contradiction
    obtain ⟨_,_,ok⟩ := option_bind_some ok
    obtain ⟨⟨_,_,_⟩,inp,ok⟩ := option_bind_some ok
    obtain ⟨_,_,ok⟩ := option_bind_some ok
    cases ok
    exact slotFrame inp
  contradiction

end LambekX86Proof.ValMach
