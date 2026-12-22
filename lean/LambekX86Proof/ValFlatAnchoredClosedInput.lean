import LambekX86Proof.ValFlatAnchoredFreeVars

namespace LambekX86Proof.Flat.Stitch.Live
open LambekBackend RegAlloc LambekSpec

variable {x n : Nat} {cs : Classes} {env : RegAlloc.Env} {t : ScopeTable}
  {ds : List Nat} {ps : MPorts} {p : Point} {bs : List RegAlloc.Tree}

structure Absent (x : Nat) (env : RegAlloc.Env) : Prop where
  lt : x < env.key
  joins : ∀ j dst, env.joins.get j = some dst → x ∉ dst.captures
  loop : ∀ dst, env.back = some dst → x ∉ dst.captures

def addNames (ds : List Nat) (t : ScopeTable) :=
  ds.foldl (fun u i => u.put i ()) t

theorem absentAdd (miss : t.get x = none) (outside : x ∉ ds) :
    (addNames ds t).get x = none := by
  induction ds generalizing t with
  | nil => exact miss
  | cons d ds ih =>
    have ne : x ≠ d := fun h => outside (h.symm ▸ List.mem_cons_self)
    exact ih (t := t.put d ()) (by rw [Verify.Table.get_put_ne _ _ ne,miss])
      (fun h => outside (.tail _ h))

theorem absentNode (miss : t.get x = none) (ok : V3.scopedTree cs t (.node p bs) = true)
    (out : V3.scopedArms cs (addNames p.defs t) bs = true →
      (addNames p.defs t).get x = none → x ∉ p.liveOut) :
    x ∉ (RegAlloc.Tree.node p bs).input := by
  rw [V3.scopedTree] at ok
  simp only [Bool.and_eq_true,List.all_eq_true] at ok
  intro hit
  rcases memInput.mp hit with used|kept
  · have := ok.1.1.2 x used
    rw [miss] at this
    contradiction
  obtain ⟨after,other⟩ := memThrough.mp kept
  exact out ok.2 (absentAdd miss other) after

theorem absentJoin {j : Nat} {b : MSSAExpr} (old : Absent x env)
    (no : x ∉ (binder ps (analyze env b)).input) :
    Absent x {env with joins := env.joins.put j ⟨ps,(binder ps (analyze env b)).input⟩} := by
  refine ⟨old.lt,?_,old.loop⟩
  intro i dst h
  dsimp only at h
  by_cases eq : i = j
  · rw [eq,Verify.Table.get_put_same] at h; cases h; exact no
  rw [Verify.Table.get_put_ne _ _ eq] at h
  exact old.joins _ _ h

mutual
theorem Absent.expression {env : RegAlloc.Env} {t : ScopeTable} (e : MSSAExpr)
    (old : Absent x env) (miss : t.get x = none)
    (ok : V3.scopedTree cs t (analyze env e) = true) (valid : checkScalarExpr m e = true) :
    x ∉ (analyze env e).input := by
  cases e <;> try contradiction
  all_goals
    rw [analyze.eq_def] at ok ⊢
    apply absentNode miss ok
    intro arms absent
  case step op e =>
    exact expression e old absent (Bool.and_eq_true_iff.mp arms).1 (Bool.and_eq_true_iff.mp valid).2
  case call k xs ds a e =>
    have v : checkScalarExpr m e = true := by
      cases k <;> first | contradiction | exact (Bool.and_eq_true_iff.mp valid).2
    exact expression e old absent (Bool.and_eq_true_iff.mp arms).1 v
  case jp j ps b e =>
    obtain ⟨cont,body⟩ := Bool.and_eq_true_iff.mp arms
    obtain ⟨vb,ve⟩ := Bool.and_eq_true_iff.mp valid
    have no : x ∉ (binder ps (analyze env b)).input :=
      absentNode absent (Bool.and_eq_true_iff.mp body).1 fun inner away =>
        expression b old away (Bool.and_eq_true_iff.mp inner).1 vb
    exact expression e (absentJoin (j := j) old no) absent cont ve
  case loop xs ps b =>
    have more : Absent x {env with key := env.key+1,back := some ⟨ps,[env.key]⟩} := by
      refine ⟨Nat.lt_succ_of_lt old.lt,old.joins,?_⟩
      intro dst eq; cases eq
      exact fun h => (Nat.ne_of_lt old.lt) (List.mem_singleton.mp h)
    exact fun h => expression b more absent (Bool.and_eq_true_iff.mp arms).1 valid
      (List.mem_of_mem_erase h)
  case branch q es => exact branches es old absent arms valid
  case jmp j xs =>
    unfold transfer
    split
    · exact List.not_mem_nil
    exact old.joins _ _ (by assumption)
  case contLoop xs =>
    dsimp only
    unfold transfer
    split
    · exact List.not_mem_nil
    exact old.loop _ (by assumption)
  all_goals exact List.not_mem_nil

theorem Absent.branches {env : RegAlloc.Env} {t : ScopeTable} (es : List MSSAExpr)
    (old : Absent x env) (miss : t.get x = none)
    (ok : V3.scopedArms cs t (analyzeArms env es) = true) (valid : checkScalarArms m es = true) :
    x ∉ ((analyzeArms env es).foldr (fun b t => unionLive b.input t) []) := by
  cases es with
  | nil => rw [analyzeArms]; exact List.not_mem_nil
  | cons e es =>
    rw [analyzeArms] at ok ⊢
    obtain ⟨one,rest⟩ := Bool.and_eq_true_iff.mp valid
    obtain ⟨left,right⟩ := Bool.and_eq_true_iff.mp ok
    exact fun h => (union .. |>.mp h).elim (expression e old miss left one)
      (branches es old miss right rest)
end

theorem parameters {m : MSSAProg} {fn : MSSAFunc} {view : ElfView}
    (ok : checkFlatX86 view m = true) (mem : fn ∈ m.funcs) :
    (analyze (envFor m.arch fn) fn.body).input ⊆ fn.params.map Prod.fst := by
  have alloc := checkFlatX86_alloc ok
  have valid := List.all_eq_true.mp (Bool.and_eq_true_iff.mp alloc).2 _ mem
  have v3 := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp valid).1).1
  simp only [V3.valid,Bool.and_eq_true] at v3
  have scope : V3.scopeOK m.arch fn = true := v3.1.1.1.1.1.1.1.1.1
  have scalar := (scalarFunc ok mem).2.2.2
  intro x hit
  by_cases defined : x ∈ fn.params.map Prod.fst
  · exact defined
  have names := Names.expression fn.body (Nat.le_refl _) (Targets.initial m.arch fn)
    (checked alloc mem) scalar
  have old : Absent x (envFor m.arch fn) :=
    ⟨names.range _ hit,by simp [envFor,nilGet],by simp [envFor]⟩
  exact (old.expression fn.body (absentAdd (nilGet _) defined)
    (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp scope).2).1 scalar hit).elim

end LambekX86Proof.Flat.Stitch.Live
