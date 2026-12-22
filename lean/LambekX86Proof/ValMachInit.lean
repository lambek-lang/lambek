import LambekX86Proof.ValMachRel

/-! Program lookup and the ABI at a word-valued entry point. -/
namespace LambekX86Proof.ValMach
open LambekSpec LambekBackend LambekBackend.ValMach

variable {p : Prog} {m : MSSAProg} {plan : CertLivePlan} {env : Verify.Env}
  {f : Func} {g : MSSAFunc}

theorem anySome {α : Type} {x : Option α} {q : α → Bool} (h : x.any q = true) :
    ∃ a, x = some a ∧ q a = true := by
  cases x with
  | none => contradiction
  | some a => exact ⟨a,rfl,h⟩

theorem guarded {P : Prop} [Decidable P] {u : Unit} (h : (guard P : Option Unit) = some u) : P := by
  by_cases hp : P
  · exact hp
  simp [guard,hp] at h

structure Checked (p : Prog) (m : MSSAProg) (plan : CertLivePlan) (env : Verify.Env) : Prop where
  arch : m.arch = .x86_64
  width : p.wordWidth = .w64
  statics : m.statics = p.statics
  main : m.main = p.main
  index : Verify.index p = some env
  lookup : ∀ {id f}, p.lookupFunc? id = some f →
    ∃ g, m.funcs.find? (·.id == id) = some g ∧ checkFunc env plan f g = true

theorem checked (h : checkMach p m plan = true) : ∃ env, Checked p m plan env := by
  unfold checkMach at h
  obtain ⟨base,hs⟩ := Bool.and_eq_true _ _ |>.mp h
  obtain ⟨e,idx,tests⟩ := anySome hs
  obtain ⟨_,hits⟩ := Bool.and_eq_true _ _ |>.mp tests
  obtain ⟨targets,made,all⟩ := anySome hits
  simp only [Bool.and_eq_true,beq_iff_eq] at base
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨arch,width⟩,_⟩,_⟩,_⟩,_⟩,_⟩,statics⟩,main⟩,_⟩,_⟩ := base
  refine ⟨e,arch,width,statics,main,idx,?_⟩
  intro id f hit
  unfold Prog.lookupFunc? at hit
  have found := List.find?_some hit
  have eq : f.id = id := beq_iff_eq.mp found
  have ok := List.all_eq_true.mp all f (List.mem_of_find?_eq_some hit)
  rw [Verify.Table.make_find MSSAFunc.id made,eq] at ok
  exact anySome ok

def initialCtx (env : Verify.Env) (plan : CertLivePlan) (f : Func) (ft : RawFuncTypes) :
    LambekBackend.ValMach.Ctx :=
  let types : FuncTypes := ⟨ft.vs,ft.cs⟩
  let ps := ports f.paramVals
  let c : LambekBackend.ValMach.Ctx := {
    p := env.toProg, ft, fid := f.id, plan := plan.filter (·.1 == f.id)
    abi := callABI .x86_64 f.cc (ps.map Prod.snd) (classes f.retVals)
    immutable := (ISel.CellUses.scan types {} f.body).immutableCells types
    aligns := (RichFacts.funcFacts env f types).alignFacts }
  c.bind (ps.map Prod.fst)

theorem functionChecked (h : checkFunc env plan f g = true) :
    g.id = f.id ∧ g.params = ports f.paramVals ∧
    ∃ ft u, RawFuncTypes.build env f = some ft ∧
      checkExpr (initialCtx env plan f ft) ⟨f.numVals,0⟩ f.body g.body = some u := by
  unfold checkFunc at h
  obtain ⟨_,h⟩ := Option.isSome_iff_exists.mp h
  obtain ⟨ft,build,h⟩ := option_bind_some h
  obtain ⟨_,test,h⟩ := option_bind_some h
  obtain ⟨u,body,_⟩ := option_bind_some h
  have ok := guarded test
  simp only [Bool.and_eq_true,beq_iff_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨id,_⟩,_⟩,ps⟩,_⟩,_⟩,_⟩,_⟩ := ok
  exact ⟨id.symm,ps,ft,u,build,body⟩

/-- A proof port would require a zero-slot argument. The external entry
point supplies only words, so erasure leaves every argument in place. -/
theorem wordPorts {ps : ValPorts} {h log i} {xs : List UInt64}
    (sat : ListMatches (ValSat p h log i) (ps.map Prod.snd) (xs.map RawVal.word)) :
    (ports ps).map Prod.fst = ps.map Prod.fst := by
  induction ps generalizing xs with
  | nil => rfl
  | cons pair ps ih =>
    obtain ⟨r,t⟩ := pair
    cases xs with
    | nil => contradiction
    | cons x xs =>
      have rt : t.isZeroSlot = false := by
        have v : ValSat p h log i t (.word x) := sat.1
        cases t <;> first | rfl | cases v
      simp only [ports,List.filterMap_cons,rt,Bool.false_eq_true,↓reduceIte,List.map_cons]
      exact congrArg (r :: ·) (ih sat.2)

private theorem imageHeap (ck : Checked p m plan env) (code start) :
    RawHeap.initStaticHeap
      { schema := [], packs := [], sigs := [], funcs := [], main := m.main,
        statics := m.statics, externs := m.externs } code start =
      RawHeap.initStaticHeap p code start := by
  unfold RawHeap.initStaticHeap RawHeap.staticsOk
  rw [ck.statics,ck.width]

def startState (r : RawState) (g : MSSAFunc) (choices : Nat → RawChoice)
    (caps : IsaFeat → Bool) : MSSAState :=
  { heap := r.heap, funcId := r.funcId, expr := g.body, regs := r.regs,
    nextAddr := r.nextAddr, choices, caps }

theorem init (ck : Checked p m plan env) {args : List UInt64} {code start r log i w₀ w}
    (main : p.lookupFunc? p.main = some f)
    (raw : initRawState p (args.map RawVal.word) code start = some r)
    (entry : InitEntryOk p f (args.map RawVal.word) r.heap log i w₀ w)
    (choices : Nat → RawChoice) (caps : IsaFeat → Bool) :
    ∃ g, checkFunc env plan f g = true ∧
      initMSSAStateWith m args code start choices caps = some (startState r g choices caps) := by
  obtain ⟨g,found,h⟩ := ck.lookup main
  obtain ⟨id,params,_⟩ := functionChecked h
  have ps := wordPorts entry.argsSat
  unfold initRawState at raw
  obtain ⟨_,guardedStart,raw⟩ := option_bind_some raw
  have pos := guarded guardedStart
  rw [main] at raw
  obtain ⟨_,eq,raw⟩ := option_bind_some raw
  cases eq
  obtain ⟨heap,heapOk,raw⟩ := option_bind_some raw
  obtain ⟨regs,bound,raw⟩ := option_bind_some raw
  cases raw
  refine ⟨g,h,?_⟩
  unfold initMSSAStateWith
  rw [← ck.main] at found
  simp only [ck.arch,found,imageHeap ck,heapOk,Option.bind_eq_bind,Option.bind_some,params,ps,bound,id]
  simp [guard,pos,startState]

end LambekX86Proof.ValMach
