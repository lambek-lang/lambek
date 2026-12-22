import LambekX86Proof.ValFlatAnchoredNumber

/-! Independent counts of the allocation sites consumed by numbering
and lowering, including the join binder after the continuation. -/
namespace LambekX86Proof.Flat.Stitch.Live
open LambekBackend RegAlloc NativeLower

mutual
def count : MSSAExpr → Nat
  | .step _ e | .call _ _ _ _ e | .loop _ _ e | .join _ _ e => 1 + count e
  | .jp _ _ b e => 1 + count e + 1 + count b
  | .branch _ es => 1 + counts es
  | .spawn _ _ _ b e => 2 + count b + count e
  | _ => 1

def counts : List MSSAExpr → Nat
  | [] => 0
  | e::es => count e + counts es
end

mutual
def size : RegAlloc.Tree → Nat
  | .node _ bs => 1 + sizes bs

def sizes : List RegAlloc.Tree → Nat
  | [] => 0
  | b::bs => size b + sizes bs
end

mutual
theorem number (env : Captures) (rs : List Nat) (locked : Bool) (depth : Nat)
    (acc : Array Point) (b : RegAlloc.Tree) :
    (numberTree env rs locked depth acc b).size = acc.size + size b := by
  cases b with
  | node p bs =>
    rw [numberTree.eq_def]
    dsimp only
    rw [numbers,Array.size_push,size,Nat.add_assoc]

theorem numbers (env : Captures) (rs : List Nat) (locked split : Bool)
    (depth : Nat) (acc : Array Point) (bs : List RegAlloc.Tree) :
    (numberArms env rs locked split depth acc bs).size = acc.size + sizes bs := by
  cases bs with
  | nil => rw [numberArms]; rfl
  | cons b bs => rw [numberArms,numbers,number,sizes,Nat.add_assoc]
end

variable {m : MSSAProg}

mutual
theorem analysis (env : RegAlloc.Env) (e : MSSAExpr) (valid : checkScalarExpr m e = true) :
    size (analyze env e) = count e := by
  cases e <;> try contradiction
  all_goals rw [analyze.eq_def,size]; simp only [count]
  case step => rw [sizes,sizes,analysis env _ (Bool.and_eq_true_iff.mp valid).2,Nat.add_zero]
  case call k xs ds a e =>
    have ok : checkScalarExpr m e = true := by
      cases k <;> first | contradiction | exact (Bool.and_eq_true_iff.mp valid).2
    rw [sizes,sizes,analysis env _ ok,Nat.add_zero]
  case loop _ _ b => rw [sizes,sizes,analysis _ b valid,Nat.add_zero]
  case jp =>
    obtain ⟨body,cont⟩ := Bool.and_eq_true_iff.mp valid
    simp only [sizes,RegAlloc.binder,size,analysis _ _ body,analysis _ _ cont,Nat.add_zero,
      Nat.add_assoc]
  case branch => rw [analyses _ _ valid]
  all_goals rfl

theorem analyses (env : RegAlloc.Env) (es : List MSSAExpr) (valid : checkScalarArms m es = true) :
    sizes (analyzeArms env es) = counts es := by
  cases es with
  | nil => rw [analyzeArms]; rfl
  | cons e es =>
    obtain ⟨head,tail⟩ := Bool.and_eq_true_iff.mp valid
    rw [analyzeArms,sizes,counts,analysis _ _ head,analyses _ _ tail]
end

variable {c d : Ctx} {s t : Out} {env : Scope} {e : MSSAExpr}

theorem entered (ok : NativeLower.enter c s = .ok (d,t)) : t.site = s.site+1 := by
  obtain ⟨_,_,_,_,_,_,rfl⟩ := enterPoint ok
  rfl

theorem stepped {i : MSSAInstr} (valid : checkScalarInstr i = true)
    (ok : NativeLower.step c s i = .ok t) : t.site = s.site := by
  rcases Listing.unfoldStep valid ok with ⟨_,rfl⟩|rest
  · rfl
  obtain ⟨part,_,rest⟩ := bindResult rest
  obtain ⟨_,_,rest⟩ := bindResult rest
  obtain ⟨_,_,last⟩ := bindResult rest
  cases Except.ok.inj last
  dsimp only [Out.emit]
  split <;> rfl

theorem transferCount {l ps xs} (ok : transferCode c env s l ps xs = .ok t) : t.site = s.site := by
  unfold transferCode at ok
  split at ok <;> try contradiction
  obtain ⟨_,_,last⟩ := bindResult ok
  cases last
  rfl

theorem emitted (valid : checkScalarExpr m e = true)
    (ok : expr c env s e = .ok t) : t.site = s.site + count e := by
  induction e using MSSAExpr.rec (motive_2 := fun es =>
    checkScalarArms m es = true → ∀ {c env s ls t}, NativeLower.arms c env s ls es = .ok t →
      t.site = s.site + counts es) generalizing c env s t
  case nil _ c env s ls t ok =>
    rw [NativeLower.arms] at ok
    cases ok
    rfl
  case cons a es one rest valid c env s ls t ok =>
    cases ls with
    | nil => rw [NativeLower.arms] at ok <;> first | contradiction | simp
    | cons l ls =>
      rw [NativeLower.arms] at ok
      obtain ⟨_,first,last⟩ := bindResult ok
      obtain ⟨h,hs⟩ := Bool.and_eq_true_iff.mp valid
      rw [rest hs last,one h first,counts,Nat.add_assoc]
      rfl
  case spawn | join => contradiction
  all_goals
    rw [expr] at ok
    obtain ⟨⟨d,u⟩,atSite,run⟩ := bindResult ok
    have start := entered atSite
    dsimp only at run
    simp only [count]
  case step ih =>
    obtain ⟨_,step,tail⟩ := bindResult run
    obtain ⟨single,more⟩ := Bool.and_eq_true_iff.mp valid
    rw [ih more tail,stepped single step,start,Nat.add_assoc]
  case call k xs ds abi n ih =>
    obtain ⟨_,_,run⟩ := bindResult run
    obtain ⟨_,_,run⟩ := bindResult run
    obtain ⟨_,_,run⟩ := bindResult run
    have yes : checkScalarExpr m n = true := by
      cases k <;> first | contradiction | exact (Bool.and_eq_true_iff.mp valid).2
    rw [ih yes run,← Nat.add_assoc,← start]
    rfl
  case jp body cont =>
    obtain ⟨_,next,run⟩ := bindResult run
    obtain ⟨⟨_,_⟩,binder,run⟩ := bindResult run
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp valid
    rw [body a run,entered binder]
    dsimp only [Out.start]
    rw [cont b next,start]
    omega
  case loop ih =>
    obtain ⟨_,_,body⟩ := bindResult run
    rw [ih valid body,← Nat.add_assoc,← start]
    cases d.arch <;> rfl
  case branch ih =>
    obtain ⟨_,_,run⟩ := bindResult run
    obtain ⟨_,_,run⟩ := bindResult run
    rw [ih valid run,← Nat.add_assoc,← start]
    rfl
  case jmp | contLoop =>
    split at run <;> try contradiction
    exact (transferCount run).trans start
  all_goals
    repeat' first
      | contradiction
      | obtain ⟨_,_,run⟩ := bindResult run
      | split at run
    all_goals
      cases Except.ok.inj run
      exact start

end LambekX86Proof.Flat.Stitch.Live
