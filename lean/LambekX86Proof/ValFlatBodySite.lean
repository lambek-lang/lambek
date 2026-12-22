import LambekX86Proof.ValFlatPreserve

/-! Synchronize an expression with its point in the numbered allocation
tree. The point before the expression is distinct from the parameter
binder, including for an empty list of parameters. -/
namespace LambekX86Proof.Flat.Stitch
open LambekBackend RegAlloc

mutual
private theorem treePrefix (env : Captures) (rs : List Nat) (locked : Bool) (depth : Nat)
    (acc : Array Point) (tree : RegAlloc.Tree) :
    acc.toList <+: (numberTree env rs locked depth acc tree).toList := by
  cases tree with
  | node p cs =>
    rw [numberTree.eq_def]
    apply List.IsPrefix.trans _ (armsPrefix ..)
    simp only [Array.toList_push]
    exact ⟨_,rfl⟩

private theorem armsPrefix (env : Captures) (rs : List Nat) (locked split : Bool)
    (depth : Nat) (acc : Array Point) (cs : List RegAlloc.Tree) :
    acc.toList <+: (numberArms env rs locked split depth acc cs).toList := by
  cases cs with
  | nil => rw [numberArms]; exact ⟨[],by simp⟩
  | cons b bs =>
    rw [numberArms]
    exact List.IsPrefix.trans (treePrefix ..) (armsPrefix ..)
end

def Position (arch : ArchId) (fn : MSSAFunc) (e : MSSAExpr) (i : Nat) : Prop :=
  ∃ env captures rs locked depth, ∃ acc : Array Point,
    i = acc.size ∧
    (numberTree captures rs locked depth acc (analyze env e)).toList <+: liveness arch fn

variable {arch : ArchId} {fn : MSSAFunc} {e : MSSAExpr} {i : Nat} {pt : Point}

theorem Position.first (arch : ArchId) (fn : MSSAFunc) : Position arch fn fn.body 1 := by
  unfold Position liveness
  dsimp only
  rw [numberTree.eq_def]
  dsimp only
  rw [numberArms,numberArms]
  have reflPrefix (xs : List Point) : xs <+: xs := ⟨[],List.append_nil _⟩
  exact ⟨envFor arch fn,_,_,_,_,_,by rfl,reflPrefix _⟩

theorem Position.point (whereAt : Position arch fn e i) :
    ∃ pt env p children, (liveness arch fn)[i]? = some pt ∧ pt.site = i ∧
      analyze env e = .node p children ∧ pt.uses = p.uses ∧ pt.defs = p.defs ∧
      pt.ordinary = p.ordinary ∧ pt.terminal = p.terminal ∧ pt.valid = p.valid := by
  obtain ⟨env,caps,rs,locked,d,acc,rfl,pre⟩ := whereAt
  cases eq : analyze env e with
  | node p cs =>
    rw [eq,numberTree.eq_def] at pre
    have head := List.IsPrefix.trans (armsPrefix ..) pre
    obtain ⟨tail,seq⟩ := head
    rw [Array.toList_push,List.append_assoc,List.singleton_append] at seq
    rw [← seq, List.getElem?_append_right (by simp)]
    simp only [Array.length_toList,Nat.sub_self,List.getElem?_cons_zero]
    exact ⟨_,env,p,cs,rfl,rfl,eq,rfl,rfl,rfl,rfl,rfl⟩

theorem Position.ret {xs abi} (whereAt : Position arch fn (.ret xs abi) i)
    (hit : (liveness arch fn)[i]? = some pt) : pt.uses = xs ∧ pt.terminal = true := by
  obtain ⟨q,_,_,_,get,_,eq,uses,_,_,last,_⟩ := whereAt.point
  cases Option.some.inj (get.symm.trans hit)
  rw [analyze.eq_def] at eq
  cases eq
  exact ⟨uses,last⟩

theorem Position.step {op next} (whereAt : Position arch fn (.step op next) i)
    (hit : (liveness arch fn)[i]? = some pt) :
    pt.uses = op.uses ∧ pt.defs = op.defs ∧ pt.ordinary = true ∧
      Position arch fn next (i+1) := by
  obtain ⟨q,_,_,_,get,_,eq,uses,defs,ordinary,_⟩ := whereAt.point
  cases Option.some.inj (get.symm.trans hit)
  rw [analyze.eq_def] at eq
  cases eq
  refine ⟨uses,defs,ordinary,?_⟩
  obtain ⟨env,caps,rs,locked,d,acc,rfl,pre⟩ := whereAt
  rw [analyze.eq_def] at pre
  dsimp only at pre
  rw [numberTree.eq_def] at pre
  dsimp only at pre
  rw [numberArms,numberArms] at pre
  exact ⟨env,_,_,_,_,_,by simp,pre⟩

theorem Position.call {k xs ds abi next} (whereAt : Position arch fn (.call k xs ds abi next) i)
    (hit : (liveness arch fn)[i]? = some pt) :
    pt.uses = targetRegs k ++ xs ∧ pt.defs = ds ∧ Position arch fn next (i+1) := by
  obtain ⟨q,_,_,_,get,_,eq,uses,defs,_⟩ := whereAt.point
  cases Option.some.inj (get.symm.trans hit)
  rw [analyze.eq_def] at eq
  cases eq
  refine ⟨uses,defs,?_⟩
  obtain ⟨env,caps,rs,locked,d,acc,rfl,pre⟩ := whereAt
  rw [analyze.eq_def] at pre
  dsimp only at pre
  rw [numberTree.eq_def] at pre
  dsimp only at pre
  rw [numberArms,numberArms] at pre
  exact ⟨env,_,_,_,_,_,by simp,pre⟩

theorem Position.loop {xs ps body} (whereAt : Position arch fn (.loop xs ps body) i)
    (hit : (liveness arch fn)[i]? = some pt) :
    pt.uses = xs ∧ pt.defs = ps.map Prod.fst ∧ Position arch fn body (i+1) := by
  obtain ⟨q,_,_,_,get,_,eq,uses,defs,_⟩ := whereAt.point
  cases Option.some.inj (get.symm.trans hit)
  rw [analyze.eq_def] at eq
  cases eq
  refine ⟨uses,defs,?_⟩
  obtain ⟨env,caps,rs,locked,d,acc,rfl,pre⟩ := whereAt
  rw [analyze.eq_def] at pre
  dsimp only at pre
  rw [numberTree.eq_def] at pre
  dsimp only at pre
  rw [numberArms,numberArms] at pre
  exact ⟨_,_,_,_,_,_,by simp,pre⟩

theorem Position.jp {j ps body next} (whereAt : Position arch fn (.jp j ps body next) i) :
    Position arch fn next (i+1) := by
  obtain ⟨env,caps,rs,locked,d,acc,rfl,pre⟩ := whereAt
  rw [analyze.eq_def] at pre
  dsimp only at pre
  rw [numberTree.eq_def] at pre
  dsimp only at pre
  rw [numberArms] at pre
  have subtree := List.IsPrefix.trans (armsPrefix ..) pre
  exact ⟨_,_,_,_,_,_,by simp,subtree⟩

theorem Position.branch {q arms} (whereAt : Position arch fn (.branch q arms) i)
    (hit : (liveness arch fn)[i]? = some pt) : pt.uses = q.uses ∧ pt.ordinary = true := by
  obtain ⟨_,_,_,_,get,_,eq,uses,_,ordinary,_⟩ := whereAt.point
  cases Option.some.inj (get.symm.trans hit)
  rw [analyze.eq_def] at eq
  cases eq
  exact ⟨uses,ordinary⟩

theorem Position.tailCall {k xs abi} (whereAt : Position arch fn (.tailCall k xs abi) i)
    (hit : (liveness arch fn)[i]? = some pt) :
    pt.uses = targetRegs k ++ xs ∧ pt.terminal = true := by
  obtain ⟨_,_,_,_,get,_,eq,uses,_,_,last,_⟩ := whereAt.point
  cases Option.some.inj (get.symm.trans hit)
  rw [analyze.eq_def] at eq
  cases eq
  exact ⟨uses,last⟩

theorem Position.exit {x} (whereAt : Position arch fn (.exit x) i)
    (hit : (liveness arch fn)[i]? = some pt) : pt.uses = [x] ∧ pt.terminal = true := by
  obtain ⟨_,_,_,_,get,_,eq,uses,_,_,last,_⟩ := whereAt.point
  cases Option.some.inj (get.symm.trans hit)
  rw [analyze.eq_def] at eq
  cases eq
  exact ⟨uses,last⟩

private theorem armAt {arms : List MSSAExpr} {n : Nat} {body : MSSAExpr}
    {env : Env} {caps rs locked split d acc}
    (pre : (numberArms caps rs locked split d acc (analyzeArms env arms)).toList <+:
      liveness arch fn)
    (chosen : LambekSpec.listGet arms n = some body) :
    ∃ j, Position arch fn body j := by
  induction arms generalizing n acc with
  | nil => cases chosen
  | cons a rest ih =>
    rw [analyzeArms,numberArms] at pre
    cases n with
    | zero =>
      cases Option.some.inj chosen
      exact ⟨_,env,_,_,_,_,_,rfl,List.IsPrefix.trans (armsPrefix ..) pre⟩
    | succ n => exact ih (n := n) pre chosen

theorem Position.arm {q arms n body} (pos : Position arch fn (.branch q arms) i)
    (chosen : LambekSpec.listGet arms n = some body) :
    ∃ j, Position arch fn body j := by
  obtain ⟨env,caps,rs,locked,d,acc,rfl,pre⟩ := pos
  rw [analyze.eq_def] at pre
  dsimp only at pre
  rw [numberTree.eq_def] at pre
  exact armAt pre chosen

end LambekX86Proof.Flat.Stitch
