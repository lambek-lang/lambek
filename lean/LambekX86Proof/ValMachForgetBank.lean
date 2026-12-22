import LambekX86Proof.ValMachForget
import LambekX86Proof.ValMachSavedBank

/-! On equality the speculative subtraction has no source destination.
After the flush restore an arbitrary valuation at that name. -/
namespace LambekX86Proof.ValMach
open LambekSpec LambekBackend
open LambekBackend.ValMach (Ctx)

variable {v : Values} {x : Verify.Ctx} {c : Ctx} {r : RawState} {s : MSSACore}
  {low high i j : Nat} {w : UInt64}

theorem patchOther (v : Values) (w : UInt64) (ne : i ≠ j) : Patched v j w i = v i := by
  rw [Patched,ite_eq_right ne]

theorem Facts.forget (facts : Facts c v) : Facts (c.forget j) (Patched v j w) := by
  apply factsOf
  intro i op hit
  obtain ⟨ne,get,defs,uses⟩ := forgetFact hit
  have fact := facts.get get
  refine ⟨?_,fun eq => (patchOther _ _ ne).trans (fact.literal eq),?_,?_⟩
  · intro d defEq
    rw [defEq] at defs
    have nd : d ≠ j := by intro e; subst d; exact defs (.head _)
    rw [patchOther _ _ ne,patchOther _ _ nd,fact.copy defEq]
  · intro a b d eq
    rw [patchOther _ _ ne]
    exact fact.ptr eq
  rintro op width a b d rfl
  have ha : a ≠ j := by intro e; subst a; exact uses (.head _)
  have hb : b ≠ j := by intro e; subst b; exact uses (.tail _ (.head _))
  rw [patchOther _ _ ne,patchOther _ _ ha,patchOther _ _ hb,fact.alu rfl]

theorem Tracks.forget (tr : Tracks c v r) (roots : ∀ k : Nat, c.frames[k]? ≠ some j) :
    Tracks (c.forget j) (Patched v j w) r := by
  constructor
  · intro k i hit
    have ne : i ≠ j := by intro e; subst i; exact roots _ hit
    rw [patchOther _ _ ne]
    exact tr.roots k i hit
  intro i op hit
  obtain ⟨ne,get,_,uses⟩ := forgetFact hit
  have sh := tr.shape get
  rw [patchOther _ _ ne]
  refine ⟨?_,?_,sh.rip,sh.stack,?_⟩
  · rintro a off d rfl
    have ha : a ≠ j := by intro e; subst a; exact uses (.head _)
    rw [patchOther _ _ ha,sh.base rfl]
  · rintro a b k off d rfl
    have ha : a ≠ j := by intro e; subst a; exact uses (.head _)
    have hb : b ≠ j := by intro e; subst b; exact uses (.tail _ (.head _))
    rw [patchOther _ _ ha,patchOther _ _ hb]
    exact sh.sib rfl
  rintro k a d rfl
  have ha : a ≠ j := by intro e; subst a; exact uses (.head _)
  rw [patchOther _ _ ha,sh.mul rfl]

theorem forgotReady (hit : (c.forget j).ready.get i = some ()) :
    i ≠ j ∧ c.ready.get i = some () := by
  change (Ctx.clear c.ready j).get i = _ at hit
  rw [clearGet] at hit
  split at hit <;> try contradiction
  exact ⟨by assumption,hit⟩

theorem keepReady (hit : c.ready.get i = some ()) (ne : i ≠ j) :
    (c.forget j).ready.get i = some () := by
  change (Ctx.clear c.ready j).get i = _
  rw [clearGet,ite_eq_right ne,hit]

theorem Bank.forget (h : Bank x c (RawMachine.put r j (.word w)) s low high)
    (roots : ∀ k : Nat, c.frames[k]? ≠ some j) (al : Aliases c r) (words : ∃ v, WordEnv r v) :
    Bank x (c.forget j) r s low high := by
  refine ⟨al.change rfl rfl rfl,h.bound.change rfl (Nat.le_refl _),words,h.fits,h.room,?_,?_⟩
  · intro i hit val atI l k eq
    obtain ⟨ne,old⟩ := forgotReady hit
    obtain ⟨lt,agree⟩ := h.origin i old val atI l k eq
    rw [RawMachine.put,SortedMap.find?_insert_ne _ _ ne] at agree
    exact ⟨lt,agree⟩
  intro v hv
  have valid : Scoped (RawMachine.put r j (.word w)) x (Patched v j w) := by
    intro i lt a get
    by_cases ne : i = j
    · subst i
      rw [RawMachine.put,SortedMap.find?_insert_same] at get
      cases get
      rw [Patched,ite_eq_left rfl]
      exact .inl rfl
    rw [RawMachine.put,SortedMap.find?_insert_ne _ _ ne] at get
    rw [patchOther _ _ ne]
    exact hv _ lt _ get
  obtain ⟨z,fill,tr,facts,av⟩ := h.known _ valid
  refine ⟨Patched z j (v j),⟨?_,?_⟩,(tr.forget roots).replace rfl rfl rfl (.refl _),facts.forget,?_⟩
  · intro i lt
    by_cases ne : i = j
    · subst i; rw [Patched,ite_eq_left rfl]
    rw [patchOther _ _ ne,fill.source i lt,patchOther _ _ ne]
  · intro i lt
    by_cases ne : i = j
    · subst i; rw [Patched,ite_eq_left rfl]
    rw [patchOther _ _ ne,fill.future i lt,patchOther _ _ ne]
  intro i hit
  obtain ⟨ne,old⟩ := forgotReady hit
  rw [patchOther _ _ ne,av _ old]

end LambekX86Proof.ValMach
