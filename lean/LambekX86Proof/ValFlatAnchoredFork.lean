import LambekX86Proof.ValFlatAnchoredBinder

/-! Synchronize branch numbering with the actual arm selected by MSSA.
An unsealed fork starts one new save region per child. -/
namespace LambekX86Proof.Flat.Stitch.Live
open LambekBackend RegAlloc LambekSpec

variable {a : Seed} {m : MSSAProg} {f : MSSAFunc} {prior : List Nat} {site n : Nat}
  {env : RegAlloc.Env} {body : MSSAExpr} {es : List MSSAExpr} {q : MachCond}

def inputs (bs : List RegAlloc.Tree) :=
  bs.foldr (fun b t => unionLive b.input t) []

def branchPt (q : MachCond) (bs : List RegAlloc.Tree) : Point :=
  {uses := q.uses,ordinary := true,liveOut := inputs bs}

theorem armAt (acc : Array Point) (fork : Bool)
    (sealed : a.locked = true → fork = false)
    (lt : ∀ i ∈ a.regions, i < acc.size)
    (clear : Clear f.classes.size a.caps)
    (bounds : SizedArms f.classes.size (analyzeArms env es))
    (ok : checkScalarArms m es = true)
    (pre : (numberArms a.caps a.regions a.locked fork a.depth acc (analyzeArms env es)).toList <+:
      liveness m.arch f)
    (chosen : listGet es n = some body) :
    ∃ child : Seed, child.At m f (analyze env body) a.regions (acc.size + counts (es.take n)) ∧
      child.caps = a.caps ∧ child.locked = a.locked ∧ (a.locked = true → child.regions = a.regions ∧ child.locked = true) ∧
      (analyze env body).input ⊆ inputs (analyzeArms env es) := by
  induction es generalizing n acc with
  | nil => cases chosen
  | cons e es ih =>
    rw [analyzeArms] at bounds pre ⊢
    rw [numberArms] at pre
    obtain ⟨single,more⟩ := Bool.and_eq_true_iff.mp ok
    cases n with
    | zero =>
      cases Option.some.inj chosen
      let child : Seed := ⟨a.caps,if fork then acc.size::a.regions else a.regions,
        a.locked,a.depth,acc⟩
      refine ⟨child,⟨clear,bounds.1,rfl,lt,?_,List.IsPrefix.trans (arms ..).1 pre⟩,rfl,rfl,?_,?_⟩
      · cases fork <;> first | exact .inl rfl | exact .inr rfl
      · intro locked
        exact ⟨by simp [child,sealed locked],locked⟩
      intro i hit
      exact (union ..).mpr (.inl hit)
    | succ k =>
      let rs := if fork then acc.size::a.regions else a.regions
      let t := numberTree a.caps rs a.locked a.depth acc (analyze env e)
      have le : acc.size ≤ t.size := (tree ..).le
      obtain ⟨child,pos,caps,sealedEq,locked,sub⟩ := ih (n := k) t
        (fun i hit => Nat.lt_of_lt_of_le (lt _ hit) le) bounds.2 more pre chosen
      rw [show t.size = acc.size + count e by unfold t; rw [number,analysis _ _ single],
        Nat.add_assoc] at pos
      refine ⟨child,?_,caps,sealedEq,locked,?_⟩
      · rw [List.take_succ_cons,counts]; exact pos
      intro i hit
      exact (union ..).mpr (.inr (sub hit))

theorem Here.arm (pos : Here a m f env (.branch q es) prior site)
    (ok : checkScalarArms m es = true) (chosen : listGet es n = some body) :
    let bs := analyzeArms env es
    let pt := branchPt q bs
    a.At m f (.node pt bs) prior site ∧
    ∃ child : Seed, Here child m f env body a.regions (site+1+counts (es.take n)) ∧
      child.caps = a.caps ∧ child.locked = a.locked ∧ (a.locked = true → child.regions = a.regions ∧ child.locked = true) ∧
      child.input (analyze env body) ⊆ (a.stamp pt).liveOut := by
  have loc := pos.toAt
  rw [analyze.eq_def] at loc
  have pre := loc.pre
  rw [Seed.number,numberTree.eq_def] at pre
  dsimp only at pre
  simp only [Bool.or_false] at pre
  obtain ⟨child,h,caps,locked,same,sub⟩ := armAt _ _ (a := a) (by intro h; simp [h])
    (by simpa only [Array.size_push,loc.index] using loc.earlier)
    loc.clear loc.bounds.2 ok pre chosen
  rw [Array.size_push,loc.index] at h
  refine ⟨loc,child,⟨h,pos.arch,pos.cold,pos.bound⟩,caps,locked,same,?_⟩
  intro i hit
  rw [Seed.input,caps] at hit
  obtain ⟨z,mem,q⟩ := member.mp hit
  exact member.mpr ⟨_,sub mem,q⟩

end LambekX86Proof.Flat.Stitch.Live
