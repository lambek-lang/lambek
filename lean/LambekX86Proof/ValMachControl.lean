import LambekX86Proof.ValMachStack
import LambekX86Proof.ValMachArms

/-! Edges carry the lexical frame shape of their destination. Loop targets
are saved by a join and restored independently of the jumping context. -/
namespace LambekX86Proof.ValMach
open LambekSpec LambekBackend LambekBackend.ValMach

variable {c t : Ctx} {u z : Cursor} {me : MSSAExpr} {xs cs : List Nat} {w : ExistsWits}
  {j : JoinId}

theorem jumpChecked (chk : checkExpr c u (.jmp j xs cs w) me = some z) :
    ∃ t, c.flush me = some (t,.jmp j (t.live xs)) ∧
      t.joinFrames.get j = some t.frames ∧ t.available (t.live xs) = true := by
  rw [checkExpr] at chk <;> try (intros; contradiction)
  obtain ⟨⟨t,e⟩,flush,rest⟩ := option_bind_some chk
  obtain ⟨_,ok,_⟩ := option_bind_some rest
  have good := guarded ok
  cases e <;> try contradiction
  simp only [Bool.and_eq_true,beq_iff_eq] at good
  obtain ⟨⟨⟨frames,rfl⟩,rfl⟩,ready⟩ := good
  exact ⟨t,flush,frames,ready⟩

theorem continueChecked (chk : checkExpr c u (.contLoop xs cs w) me = some z) :
    ∃ t, c.flush me = some (t,.contLoop (t.live xs)) ∧
      t.loopFrames = some t.frames ∧ t.available (t.live xs) = true := by
  rw [checkExpr] at chk <;> try (intros; contradiction)
  obtain ⟨⟨t,e⟩,flush,rest⟩ := option_bind_some chk
  obtain ⟨_,ok,_⟩ := option_bind_some rest
  have good := guarded ok
  cases e <;> try contradiction
  simp only [Bool.and_eq_true,beq_iff_eq] at good
  obtain ⟨⟨frames,rfl⟩,ready⟩ := good
  exact ⟨t,flush,frames,ready⟩

theorem returnChecked (chk : checkExpr c u (.ret xs cs w) me = some z) :
    ∃ t, c.flush me = some (t,.ret (t.live xs) t.abi) ∧
      t.frames.size = 0 ∧ t.available (t.live xs) = true := by
  rw [checkExpr] at chk <;> try (intros; contradiction)
  obtain ⟨⟨t,e⟩,flush,rest⟩ := option_bind_some chk
  obtain ⟨_,ok,_⟩ := option_bind_some rest
  have good := guarded ok
  cases e <;> try contradiction
  simp only [Bool.and_eq_true,beq_iff_eq,Array.isEmpty,decide_eq_true_iff] at good
  obtain ⟨⟨⟨empty,rfl⟩,rfl⟩,ready⟩ := good
  exact ⟨t,flush,empty,ready⟩

theorem tailChecked {k σ} (chk : checkExpr c u (.tailCall k xs cs σ w) me = some z) :
    ∃ t h ys abi, c.flush me = some (t,.tailCall h ys abi) ∧
      t.frames.size = 0 ∧ t.callOK k xs h ys abi = true := by
  rw [checkExpr] at chk <;> try (intros; contradiction)
  obtain ⟨⟨t,e⟩,flush,rest⟩ := option_bind_some chk
  obtain ⟨_,ok,_⟩ := option_bind_some rest
  have good := guarded ok
  cases e <;> try contradiction
  simp only [Bool.and_eq_true,Array.isEmpty,decide_eq_true_iff] at good
  exact ⟨t,_,_,_,flush,good⟩

theorem joinChecked {ps ks q body next} (chk : checkExpr c u (.jp j ps ks q body next) me = some z) :
    ∃ t a b v, c.flush me = some (t,.jp j (ports ps) a b) ∧
      checkExpr (t.bind ((ports ps).map Prod.fst)).child u body a = some v ∧
      checkExpr { t.child 1 with joinFrames := t.joinFrames.put j t.frames } v next b = some z := by
  rw [checkExpr] at chk
  obtain ⟨⟨t,e⟩,flush,rest⟩ := option_bind_some chk
  cases e <;> try contradiction
  obtain ⟨_,ok,afterGuard⟩ := option_bind_some rest
  have good := guarded ok
  simp only [Bool.and_eq_true,beq_iff_eq] at good
  obtain ⟨rfl,rfl⟩ := good
  obtain ⟨v,left,right⟩ := option_bind_some afterGuard
  exact ⟨t,_,_,v,flush,left,right⟩

theorem keptLoop {ps ks q body}
    (chk : checkExpr c u (.loop xs cs w ps ks q body) me = some z)
    (kept : atLoop (ports ps) me = true) :
    ∃ t b, c.flush me = some (t,.loop (t.live xs) (ports ps) b) ∧
      t.available (t.live xs) = true ∧
      checkExpr { (t.bind ((ports ps).map Prod.fst)).child with loopFrames := some t.frames }
        u body b = some z := by
  rw [checkExpr] at chk
  dsimp only at chk
  rw [ite_eq_left kept] at chk
  obtain ⟨⟨t,e⟩,flush,rest⟩ := option_bind_some chk
  cases e <;> try contradiction
  obtain ⟨_,ok,body⟩ := option_bind_some rest
  have good := guarded ok
  simp only [Bool.and_eq_true,beq_iff_eq] at good
  obtain ⟨⟨rfl,ready⟩,rfl⟩ := good
  exact ⟨t,_,flush,ready,body⟩

theorem erasedLoop {ps ks q body}
    (chk : checkExpr c u (.loop xs cs w ps ks q body) me = some z)
    (gone : atLoop (ports ps) me = false) :
    let t := c.moves (xs.filter c.runtime) ((ports ps).map Prod.fst)
    checkExpr { t.child with loopFrames := none } u body me = some z := by
  rw [checkExpr] at chk
  dsimp only at chk
  rw [gone] at chk
  exact chk

/-- A saved target bears the frame shape at its definition. The source and
target lookups record their respective lexical loops, including the case
where a single-entry source loop has no machine binder. -/
structure Joins (c : Ctx) (r : RawState) (s : MSSACore)
    (valid : Array VReg → JoinTarget → Option JoinTarget → MSSATarget → MSSALoop → Prop) : Prop where
  target : ∀ j roots, c.joinFrames.get j = some roots →
    ∃ a b loop saved, r.joins.find? j = some a ∧ r.joinLoops.find? j = some loop ∧
      s.joins.find? j = some (b,saved) ∧ valid roots a loop b saved

variable {valid : Array VReg → JoinTarget → Option JoinTarget → MSSATarget → MSSALoop → Prop}
  {r : RawState} {s : MSSACore}

theorem Joins.insert {a b next cont} (js : Joins c r s valid)
    (body : valid c.frames a r.loopTarget b s.loopTarget) :
    Joins {c with joinFrames := c.joinFrames.put j c.frames}
      {r with joins := r.joins.insert j a, joinLoops := r.joinLoops.insert j r.loopTarget, expr := next}
      {s with joins := s.joins.insert j (b,s.loopTarget), expr := cont} valid := by
  constructor
  intro k roots get
  dsimp only at get ⊢
  by_cases eq : k = j
  · subst k
    rw [Verify.Table.get_put_same] at get
    cases get
    exact ⟨_,_,_,_,SortedMap.find?_insert_same ..,SortedMap.find?_insert_same ..,
      SortedMap.find?_insert_same ..,body⟩
  rw [Verify.Table.get_put_ne _ _ eq] at get
  simp only [SortedMap.find?_insert_ne _ _ eq]
  exact js.target _ _ get

theorem Joins.jump {a : MSSAMachine} (js : Joins c r s valid)
    (frames : c.joinFrames.get j = some c.frames) (pc : s.expr = .jmp j (c.live xs)) :
    ∃ src dst loop saved, r.joins.find? j = some src ∧
      (r.joinLoops.find? j).getD none = loop ∧ valid c.frames src loop dst saved ∧
      s.control a = MSSACore.jump {s with loopTarget := saved} dst (c.live xs) := by
  obtain ⟨src,dst,loop,saved,hit,restore,target,ok⟩ := js.target _ _ frames
  refine ⟨src,dst,loop,saved,hit,by rw [restore]; rfl,ok,?_⟩
  simp only [MSSACore.control,pc,target,Option.bind_eq_bind,Option.bind_some]

end LambekX86Proof.ValMach
