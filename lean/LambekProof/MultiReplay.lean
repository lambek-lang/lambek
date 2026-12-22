import LambekProof.Examples

namespace LambekProof.MultiReplay
open LambekSpec Verify

variable {env : Env} {fn : Func} {calls : List FuncId} {slots : RawFuncTypes}

theorem call {before after verified collected : Ctx} {prev current : RawFuncTypes}
    (go : caller env before target args caps outs outCaps subst quant = some after)
    (record : prev.record before = current)
    (rest : Examples.Replay.Checked env fn after current next verified collected slots) :
    Examples.Replay.Checked env fn before prev
      (.call target args caps outs outCaps subst quant next) verified collected slots := by
  constructor
  · rw [verifyExpr,go]; exact rest.1
  · rw [RawFuncTypes.collect,go,record]; exact rest.2

/-- A function contributes one adjacency list and one slot table. Neither
projection needs to reduce its body once this certificate is proved. -/
def Checked (env : Env) (fn : Func) (calls : List FuncId) (slots : RawFuncTypes) : Prop :=
  checkFunc env fn = some (fn.id, calls) ∧ RawFuncTypes.build env fn = some slots

theorem Checked.ofBody {scope : NomScope} {params start verified collected : Ctx}
    (sigOk : validSig env (signature fn) = true)
    (names : fn.quant.scope? = some scope)
    (dense : decide (scope.noms.pack = List.range scope.noms.pack.length) = true)
    (args : bindPorts env {names := scope.addNom .stack 0, nextPack := scope.noms.pack.length}
      fn.paramVals fn.paramCaps {} = some params)
    (stack : params.bindC params.cs.size (.stackTop 0 0) = some start)
    (body : Examples.Replay.Checked env fn start {} fn.body verified collected slots)
    (counts : (verified.vs.size == fn.numVals && verified.cs.size == fn.numCaps &&
      verified.nextPack == fn.numPacks) = true)
    (sizes : (slots.vs.size == fn.numVals && slots.cs.size == fn.numCaps &&
      collected.nextPack == fn.numPacks) = true)
    (edges : verified.calls = calls) : Checked env fn calls slots := by
  constructor
  · unfold checkFunc
    rw [sigOk,names]
    dsimp only [Option.bind_eq_bind,Option.bind_some]
    rw [dense,args,Option.bind_some,stack,Option.bind_some,body.1,Option.bind_some,counts,edges]
    rfl
  · unfold RawFuncTypes.build
    simp only [names,Option.bind_eq_bind,Option.bind_some,args,stack,body.2,sizes]
    rfl

abbrev Graph := List (FuncId × List FuncId)

/-- Thread the actual sparse table accumulator in program order. The graph
is built in the same order, not by inspecting the finished table. -/
def CheckedFuncs (env : Env) (funcs : List Func) (graph : Graph)
    (start types : RawProgTypes) : Prop :=
  funcs.mapM (checkFunc env) = some graph ∧
  funcs.foldlM (fun acc func => do return acc.put func.id (← RawFuncTypes.build env func))
    start = some types

variable {funcs : List Func} {graph : Graph} {start types : RawProgTypes}

theorem CheckedFuncs.nil : CheckedFuncs env [] [] start start := ⟨rfl,rfl⟩

theorem CheckedFuncs.cons (head : Checked env fn calls slots)
    (tail : CheckedFuncs env funcs graph (start.put fn.id slots) types) :
    CheckedFuncs env (fn :: funcs) ((fn.id, calls) :: graph) start types := by
  constructor
  · rw [Verify.mapM_cons,head.1,tail.1]; rfl
  · rw [List.foldlM_cons,head.2]; exact tail.2

theorem replayProg {prog : Prog} (idx : index prog = some env)
    (schema : schemaOK env = true) (packs : packsOK env = true)
    (main : (env.functions.get env.main).isNone = false)
    (sigs : env.sigs.all (fun entry => validSig env entry.2) = true)
    (statics : env.statics.all (staticOK env) = true)
    (externs : ((!env.hasExtern && !env.externs.isEmpty) ||
      !env.externs.all (fun decl => validSig env decl.sig)) = false)
    (iface : env.iface.all (links env) = true)
    (checked : CheckedFuncs env prog.funcs graph .nil types)
    (recOk : (!env.hasRec && !acyclic graph) = false) :
    verifyProg prog = .ok () ∧ RawProgTypes.build prog = some types := by
  constructor
  · have funcsEq : env.funcs = prog.funcs := congrArg Prog.funcs (index_sound idx).prog
    rw [verifyProg,idx]
    dsimp only
    rw [schema,packs,main,sigs,statics,externs,iface,funcsEq,checked.1]
    dsimp only
    rw [recOk]
    rfl
  · rw [RawProgTypes.build,idx,Option.bind_eq_bind,Option.bind_some]
    exact checked.2

namespace Example
open Examples.Replay

def invoke (target : FuncId) : Expr := .call (.direct target) [] [] [] [] {} {} (.ret [] [] {})

def function (id : FuncId) (body : Expr) : Func :=
  {id, paramVals := [], paramCaps := [], retVals := [], retCaps := [], body,
   numVals := 0, numCaps := 1, numPacks := 0}

def main := function 0 (invoke 1)
def helper (recursive : Bool) := function 1 (if recursive then invoke 0 else .ret [] [] {})

def program (width : WordWidth) (recursive : Bool) : Prog :=
  {schema := [], packs := [], sigs := [], statics := [], externs := [],
   funcs := [main,helper recursive], main := 0, hasRec := recursive, wordWidth := width}

def indexed (width : WordWidth) (recursive : Bool) : Env :=
  ⟨program width recursive,.nil,.nil,.nil,.nil,
    (Table.nil.put 0 main).put 1 (helper recursive),.nil,.nil⟩

def layout : RawFuncTypes := ⟨#[],#[.stackTop 0 0]⟩
def table : RawProgTypes := (Table.nil.put 0 layout).put 1 layout

theorem invokeChecked {target : FuncId} (body : fn.body = invoke target)
    (go : caller env initial (.direct target) [] [] [] [] {} {} =
      some {initial with calls := [target]})
    (ret : verifyExpr env fn {initial with calls := [target]} (.ret [] [] {}) =
      some {initial with calls := [target]}) :
    Examples.Replay.Checked env fn initial {} fn.body
      {initial with calls := [target]} {initial with calls := [target]} layout := by
  rw [body]
  exact call (current := layout) go rfl ⟨ret,rfl⟩

theorem mainChecked (width : WordWidth) (recursive : Bool) :
    MultiReplay.Checked (indexed width recursive) main [1] layout :=
  Checked.ofBody (scope := {}) (params := emptyCtx) (start := initial)
    (verified := {initial with calls := [1]}) (collected := {initial with calls := [1]})
    rfl rfl rfl rfl rfl (invokeChecked rfl rfl rfl) rfl rfl rfl

theorem helperChecked (width : WordWidth) (recursive : Bool) :
    MultiReplay.Checked (indexed width recursive) (helper recursive)
      (if recursive then [0] else []) layout := by
  cases recursive
  · exact ⟨rfl,rfl⟩
  · exact Checked.ofBody (scope := {}) (params := emptyCtx) (start := initial)
      (verified := {initial with calls := [0]}) (collected := {initial with calls := [0]})
      rfl rfl rfl rfl rfl (invokeChecked rfl rfl rfl) rfl rfl rfl

/-- The enabled case has a genuine back edge to main. -/
theorem twoFunctions (width : WordWidth) (recursive : Bool) :
    verifyProg (program width recursive) = .ok () ∧
    RawProgTypes.build (program width recursive) = some table := by
  refine replayProg (env := indexed width recursive) (by cases recursive <;> rfl)
    rfl rfl rfl rfl rfl rfl rfl
    (CheckedFuncs.cons (mainChecked width recursive)
      (.cons (helperChecked width recursive) .nil)) ?_
  cases recursive <;> rfl

end Example
end LambekProof.MultiReplay
