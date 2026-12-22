import LambekX86Proof.ValMachPorts
import LambekX86Proof.ValMachAddress

/-! Recover the exact function type table used during replay, and seed
the register interpretation at the initial machine state. -/
namespace LambekX86Proof.ValMach
open LambekSpec LambekBackend LambekBackend.ValMach

variable {p : Prog} {types : RawProgTypes} {env : Verify.Env} {f : Func} {ft : RawFuncTypes}
  {m : MSSAProg} {plan : CertLivePlan} {r : RawState} {g : MSSAFunc}

private theorem folded {fs : List Func} {start : RawProgTypes}
    (fold : fs.foldlM (fun t fn => do return t.put fn.id (← RawFuncTypes.build env fn))
      start = some types)
    (agree : ∀ a ∈ fs, a.id = f.id → a = f)
    (build : RawFuncTypes.build env f = some ft)
    (mem : f ∈ fs ∨ start.get f.id = some ft) : types.get f.id = some ft := by
  induction fs generalizing start with
  | nil =>
    cases fold
    exact mem.resolve_left (by simp)
  | cons a fs ih =>
    rw [List.foldlM_cons] at fold
    cases ha : RawFuncTypes.build env a with
    | none => rw [ha] at fold; cases fold
    | some t =>
      rw [ha] at fold
      apply ih (start := start.put a.id t) fold (fun b m => agree b (.tail _ m))
      by_cases eq : f.id = a.id
      · obtain rfl := agree a (.head _) eq.symm
        rw [build] at ha
        cases ha
        exact .inr (Verify.Table.get_put_same ..)
      rw [Verify.Table.get_put_ne _ _ eq]
      exact mem.imp_left fun m => (List.mem_cons.mp m).resolve_left (fun h => eq (h ▸ rfl))

theorem lookupTypes (idx : Verify.index p = some env)
    (all : RawProgTypes.build p = some types) (mem : f ∈ p.funcs)
    (build : RawFuncTypes.build env f = some ft) : types.get f.id = some ft := by
  rw [RawProgTypes.build,idx] at all
  refine folded (fs := p.funcs) (start := .nil) all ?_ build (.inl mem)
  intro a ma eq
  have indexed := Verify.Table.make_get_mem (Verify.index_sound idx).funcs f.id
  have left := (indexed a).mpr (List.mem_map.mpr ⟨a,ma,by simp [eq]⟩)
  have right := (indexed f).mpr (List.mem_map.mpr ⟨f,mem,rfl⟩)
  exact Option.some.inj (left.symm.trans right)

theorem tableNil {α : Type} (r : Nat) : (Verify.Table.nil : Verify.Table α).get r = none := by
  unfold Verify.Table.get
  cases (r+1).log2 <;> rfl

theorem initialFacts (v : Values) : Facts (initialCtx env plan f ft) v := by
  constructor
  · intro x n get
    change (match (Verify.Table.nil : Verify.Table MSSAInstr).get x with
      | some (.movImm w _) => some w | _ => none) = some n at get
    rw [tableNil] at get
    cases get
  · intro x get
    unfold Ctx.boolean at get
    simp only [initialCtx,Ctx.bind,tableNil] at get
    contradiction
  · intro x i d get
    simp only [initialCtx,Ctx.bind,tableNil] at get
    contradiction
  · intro x op w a b d get
    simp only [initialCtx,Ctx.bind,tableNil] at get
    contradiction

private theorem boundWord {args : List UInt64} {xs : List VReg} {regs out : RegEnv}
    (bound : RawMachine.bindVals regs xs (args.map RawVal.word) = some out) {x}
    (mem : x ∈ xs ∨ ∃ w, regs.find? x = some (.word w)) :
    ∃ w, out.find? x = some (.word w) := by
  induction xs generalizing args regs with
  | nil =>
    cases args <;> cases bound
    exact mem.resolve_left (by simp)
  | cons y ys ih =>
    cases args with
    | nil => cases bound
    | cons a args =>
      apply ih (args := args) (regs := regs.insert y (.word a)) bound
      by_cases eq : x = y
      · subst x
        exact .inr ⟨_,SortedMap.find?_insert_same ..⟩
      rw [SortedMap.find?_insert_ne _ _ eq]
      exact mem.imp_left fun h => (List.mem_cons.mp h).resolve_left eq

def initialValues (r : RawState) : Values :=
  fun x => ((r.regs.find? x).bind (mssaBits r.heap)).getD 0

theorem initialRegs {args : List UInt64} {code start log i w₀ w}
    (main : p.lookupFunc? p.main = some f)
    (raw : initRawState p (args.map RawVal.word) code start = some r)
    (entry : InitEntryOk p f (args.map RawVal.word) r.heap log i w₀ w)
    (choices caps) :
    Available (initialCtx env plan f ft) (initialValues r) (startState r g choices caps).toMSSACore := by
  unfold initialCtx
  dsimp only
  apply Available.bind (x := (startState r g choices caps).toMSSACore)
  · intro j hit
    simp only [tableNil] at hit
    contradiction
  refine ⟨?_,fun _ _ h => h⟩
  rw [wordPorts entry.argsSat]
  intro x mem
  unfold initRawState at raw
  rw [main] at raw
  obtain ⟨_,_,raw⟩ := option_bind_some raw
  obtain ⟨_,eq,raw⟩ := option_bind_some raw
  cases eq
  obtain ⟨_,_,raw⟩ := option_bind_some raw
  obtain ⟨_,bound,raw⟩ := option_bind_some raw
  cases raw
  obtain ⟨w,hit⟩ := boundWord bound (x := x) (.inl mem)
  simp only [MSSACore.word,startState,initialValues,hit]
  rfl

end LambekX86Proof.ValMach
