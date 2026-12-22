import LambekProof.ConcDeadBranch

/-! A worker computes 7 / 7. The parent consumes its linear handle and
receives the quotient. A failed spawn returns without a handle. -/
namespace LambekProof.ConcDeadBranchTests
open LambekSpec

def wordTy (w : WordWidth) : Verify.V := .bits (.int w.intWidth)
def guardNz := NarrowCond.brNz 0 1
def divide := Expr.step (.pure (.divNz false false) [0,1] 2) (.ret [2] [] {})
def guardedDiv := Expr.branch guardNz [divide,.ret [0] [] {}]

def worker (w : WordWidth) : Func :=
  {id := 1, paramVals := [], paramCaps := [], retVals := [wordTy w], retCaps := [],
   body := .step (.pure (.const w.intWidth 7) [] 0) guardedDiv,
   numVals := 3, numCaps := 1, numPacks := 0}

def fork := NarrowCond.brSpawn 1 [] [] 0 0 0 2 {}
def finish := Expr.ret [] [0] {}
def waitForChild := Expr.threadJoin 0 2 [1] [] {} finish

def parent : Func :=
  {id := 0, paramVals := [], paramCaps := [(0,.effect .sync)], retVals := [],
   retCaps := [.effect .sync], body := .branch fork [waitForChild,finish],
   numVals := 2, numCaps := 3, numPacks := 0}

def program (w : WordWidth) : Prog :=
  {schema := [], packs := [], sigs := [], statics := [], externs := [],
   funcs := [parent,worker w], main := 0, wordWidth := w}

def entry : DeadArmEntry := ⟨1,[0],guardNz,0⟩

theorem valid (w : WordWidth) : entry.Valid (program w) :=
  ⟨.nz,worker w,[divide,.ret [0] [] {}],divide,rfl,rfl,rfl⟩

section Replay
open Verify Examples Examples.Replay

def indexed (w : WordWidth) : Env :=
  ⟨program w,.nil,.nil,.nil,.nil,(Table.nil.put 0 parent).put 1 (worker w),.nil,.nil⟩

def workerSlots (w : WordWidth) : RawFuncTypes := ⟨#[wordTy w,.nz,wordTy w],#[top]⟩
def handleTy : Verify.C := .threadHandle 0 1 {}
def parentSlots (w : WordWidth) : RawFuncTypes :=
  ⟨#[.threadId 0,wordTy w],#[.effect .sync,top,handleTy]⟩
def rawTable (w : WordWidth) : RawProgTypes :=
  (Table.nil.put 0 (parentSlots w)).put 1 (workerSlots w)

theorem checkWorker (w : WordWidth) :
    MultiReplay.Checked (indexed w) (worker w) [] (workerSlots w) := by
  let arg := add initial 0 (wordTy w)
  let reserved := {arg with vs := arg.vs.push none}
  let success := add {arg with undo := []} 1 .nz
  let done := {reserved with vs := reserved.vs.push none}
  let slots : RawFuncTypes := ⟨#[wordTy w,.nz],#[top]⟩
  refine MultiReplay.Checked.ofBody (scope := {}) (params := emptyCtx) (start := initial)
    (verified := done) (collected := done) (by cases w <;> rfl) rfl rfl rfl rfl ?_ rfl rfl rfl
  refine instr (a := arg) (v := ⟨#[],#[top]⟩) (by cases w <;> rfl) rfl ?_
  refine binaryReturn (arm := {vs := [(1,.nz)]}) (a := reserved) (b := success)
    (v := slots) (y := add success 2 (wordTy w)) (z := add success 2 (wordTy w))
    (last := {done with undo := []}) (by cases w <;> rfl) rfl rfl rfl ?_ rfl rfl rfl (by cases w <;> rfl) rfl rfl
  refine instr (a := add success 2 (wordTy w)) (v := slots) (by cases w <;> rfl) rfl ?_
  cases w <;> exact ⟨rfl,rfl⟩

def params : Ctx := {emptyCtx with cs := #[some (.effect .sync)],live := 1,undo := [.cap 0 none]}
def start : Ctx :=
  {params with
    cs := params.cs.push (some top),live := 2,top := some 1,
    undo := .cap 1 none :: params.undo}
def spawnArm : Arm :=
  {q := {handles := [0]},vs := [(0,.threadId 0)],cs := [(2,handleTy)]}
def reserved : Ctx := {start with calls := [1],vs := #[none],cs := start.cs.push none}
def spawned : Ctx :=
  {reserved with
    names := start.names.addNom .handle 0,vs := #[some (.threadId 0)],
    cs := start.cs.push (some handleTy),live := 3,undo := [.cap 2 none,.val 0]}
def done : Ctx := {reserved with vs := #[none,none]}
def forkSlots : RawFuncTypes := ⟨#[.threadId 0],#[.effect .sync,top,handleTy]⟩

def consumeSync (x : Ctx) : Ctx :=
  {x with cs := x.cs.setIfInBounds 0 none,live := 1,undo := .cap 0 (some (.effect .sync)) :: x.undo}

theorem checkJoin (w : WordWidth) :
    let joined := add {spawned with
      cs := reserved.cs,live := 2,
      undo := .cap 2 (some handleTy) :: spawned.undo} 1 (wordTy w)
    Checked (indexed w) parent spawned forkSlots waitForChild
      (consumeSync joined) joined (parentSlots w) := by
  intro joined
  have rest : Checked (indexed w) parent joined forkSlots finish
      (consumeSync joined) joined (parentSlots w) := ⟨rfl,rfl⟩
  constructor
  · rw [waitForChild,verifyExpr]; exact rest.1
  · rw [waitForChild,RawFuncTypes.collect]; exact rest.2

theorem checkParent (w : WordWidth) :
    MultiReplay.Checked (indexed w) parent [1] (parentSlots w) := by
  refine MultiReplay.Checked.ofBody (scope := {}) (params := params) (start := start)
    (verified := done) (collected := done) rfl rfl rfl rfl rfl ?_ rfl rfl rfl
  have split : Verify.narrow (indexed w) start 2 fork =
      some ({start with calls := [1]},[spawnArm,{}]) := rfl
  have alloc : [spawnArm,{}].foldlM reserve {start with calls := [1]} = some reserved := rfl
  have enter : activate reserved spawnArm = some spawned := rfl
  have layout : [spawnArm,{}].foldl RawFuncTypes.recordArm
      ((({} : RawFuncTypes).record start).record {start with calls := [1]}) = forkSlots := rfl
  have fail : Checked (indexed w) parent {done with undo := []} (parentSlots w) finish
      (consumeSync {done with undo := []}) {done with undo := []} (parentSlots w) := ⟨rfl,rfl⟩
  have pc : parent.body = .branch fork [waitForChild,finish] := rfl
  rw [pc]
  constructor
  · rw [verifyExpr,show [waitForChild,finish].length = 2 from rfl,split]
    dsimp only [Option.bind_eq_bind,Option.bind_some]
    rw [alloc,Option.bind_some,verifyArms,enter,Option.bind_eq_bind,Option.bind_some,
      (checkJoin w).1,Option.bind_some,verifyArms]
    change (do
      let y ← verifyExpr (indexed w) parent {done with undo := []} finish
      verifyArms (indexed w) parent (y.unwind done.toScope done.undo) [] []) = _
    rw [fail.1]; rfl
  · rw [RawFuncTypes.collect,show [waitForChild,finish].length = 2 from rfl,split]
    dsimp only [Option.bind_eq_bind,Option.bind_some]
    rw [alloc,Option.bind_some,layout,RawFuncTypes.collectArms,enter,Option.bind_eq_bind,
      Option.bind_some,(checkJoin w).2]
    dsimp only [Option.bind_eq_bind,Option.bind_some]
    rw [RawFuncTypes.collectArms]
    change (do
      let (t,y) ← RawFuncTypes.collect (indexed w) (parentSlots w) {done with undo := []} finish
      RawFuncTypes.collectArms (indexed w) t (y.unwind done.toScope done.undo) [] []) = _
    rw [fail.2]; rfl

theorem replay (w : WordWidth) :
    verifyProg (program w) = .ok () ∧ RawProgTypes.build (program w) = some (rawTable w) :=
  MultiReplay.replayProg (env := indexed w) (by cases w <;> rfl) rfl rfl rfl rfl rfl rfl rfl
    (.cons (checkParent w) (.cons (checkWorker w) .nil)) (by
      change (!false && !acyclic [(0,[1]),(1,[])]) = false
      rfl)

end Replay

def mainThread : ThreadState := {tid := 0,funcId := 0,expr := parent.body}
def initial : ConcState :=
  {heap := {raw := {}},threads := SortedMap.empty.insert 0 mainThread,nextAddr := 4096}

theorem init (w : WordWidth) : initConcState (program w) = some initial := by
  have heap : ViewHeap.initStatic (program w) [] 4096 = some {raw := {}} := rfl
  unfold initConcState
  rw [heap]; rfl

def machine (w : WordWidth) (types : ProgTypes) (mmio : MmioOracle) (limit : Nat) :
    ConcMachine := ⟨program w,types,mmio,noConcExtern,limit⟩

variable {w : WordWidth} {types : ProgTypes} {mmio : MmioOracle} {limit : Nat}

/-- Only the worker guard needs a register fact. No thread invariant
mentions another thread's registers, its view, or the scheduler. -/
inductive Phase (w : WordWidth) (fid : FuncId) (regs : RegEnv) : Expr → Prop where
  | spawn : Phase w fid regs parent.body
  | join : Phase w fid regs waitForChild
  | beginWorker (id : fid = 1) : Phase w fid regs (worker w).body
  | check (id : fid = 1) (read : regs.find? 0 = some (.word 7)) : Phase w fid regs guardedDiv
  | quotient : Phase w fid regs divide
  | ret : Phase w fid regs (.ret rs cs wit)

def Safe (w : WordWidth) : ThreadAssertion := fun _ t =>
  t.callStack = [] ∧ Phase w t.funcId t.regs t.expr

theorem initialSafe (s : ConcState) (pre : ConcEntryCaps (machine w types mmio limit) s) :
    AllThreads (Safe w) s := by
  obtain ⟨args,code,addr,caps,h⟩ := pre
  cases initEq : initConcState (machine w types mmio limit).prog args code addr <;>
    rw [initEq] at h <;> cases h
  unfold initConcState at initEq
  obtain ⟨_,_,initEq⟩ := option_bind_some initEq
  obtain ⟨f,found,initEq⟩ := option_bind_some initEq
  have eq : f = parent := Option.some.inj (found.symm.trans rfl)
  subst f
  obtain ⟨heap,_,initEq⟩ := option_bind_some initEq
  obtain ⟨t,startEq,initEq⟩ := option_bind_some initEq
  cases initEq
  cases args with
  | cons => contradiction
  | nil =>
    have eq : t = mainThread := Option.some.inj (startEq.symm.trans rfl)
    subst t
    exact AllThreads.singleton (s := {
      heap,threads := .empty,caps,
      nextAddr := Conc.highWater heap.raw addr}) (u := mainThread) ⟨rfl,.spawn⟩ 0

def refined (t : ThreadState) : ThreadState :=
  {t with regs := t.regs.insert 1 (.word 7),
          deps := t.deps.set 1 (t.deps.get 0) (t.deps.get_le 0)}

def workerTypes (w : WordWidth) : FuncTypes := ⟨(workerSlots w).vs,(workerSlots w).cs⟩
def parentTypes (w : WordWidth) : FuncTypes := ⟨(parentSlots w).vs,(parentSlots w).cs⟩

theorem hit (w : WordWidth) (s : ConcState) (c : SchedChoice) {t : ThreadState}
    (read : t.regs.find? 0 = some (.word 7)) :
    Conc.narrow (program w) (workerTypes w) c s t guardNz =
      some (0,s,refined t,.branch 0) := by
  have n : t.nat 0 = some 7 := by
    unfold ThreadState.nat ThreadState.word
    rw [read]; rfl
  have move : t.moves [1] [0] = some (refined t) := by
    unfold ThreadState.moves
    dsimp only [List.zip,List.zipWith]
    rw [List.foldlM_cons]
    dsimp only
    rw [read]; rfl
  unfold guardNz Conc.narrow
  dsimp only
  rw [n,move]; rfl

theorem workerLookup (agree : TypesAgree types (rawTable w)) :
    types.get 1 = some (workerTypes w) :=
  MultiReplay.concLookup agree (ft := workerSlots w) rfl

theorem parentLookup (agree : TypesAgree types (rawTable w)) :
    types.get 0 = some (parentTypes w) :=
  MultiReplay.concLookup agree (ft := parentSlots w) rfl

theorem bindStack {t u : ThreadState} {ds : List VReg} {vs : List RawVal}
    (h : t.bindVals ds vs = some u) : u.callStack = t.callStack := by
  unfold ThreadState.bindVals at h
  obtain ⟨_,_,h⟩ := option_bind_some h
  cases h
  suffices ∀ (pairs : List (VReg × RawVal)) (v : ThreadState),
      (pairs.foldl (fun u p => u.set p.1 p.2) v).callStack = v.callStack from this _ t
  intro pairs
  induction pairs with
  | nil => intro v; rfl
  | cons pair _ ih => intro v; exact ih (v.set pair.1 pair.2)

theorem invariant (agree : TypesAgree types (rawTable w)) :
    ConcInvariant (machine w types mmio limit) (ConcEntryCaps (machine w types mmio limit))
      (AllThreads (Safe w)) := by
  refine .ofThreads initialSafe ?_
  rintro s all _ c t _ _ ⟨empty,phase⟩ ft ty y u ev go _
  change Conc.transition (program w) ft mmio noConcExtern limit s t c = _ at go
  change types.get t.funcId = some ft at ty
  generalize pc : t.expr = e at phase
  rw [Conc.transition,pc] at go
  cases phase with
  | spawn =>
    have body : parent.body = .branch fork [waitForChild,finish] := rfl
    rw [body] at go
    dsimp only [fork,Conc.narrow] at go
    split at go
    · cases go
      exact ⟨all.others _,empty,.ret⟩
    · cases go
      exact ⟨(all.insert _ ⟨rfl,.beginWorker rfl⟩).others _,empty,.join⟩
  | join =>
    dsimp only [waitForChild] at go
    obtain ⟨k,_,go⟩ := option_bind_some go
    obtain ⟨child,get,go⟩ := option_bind_some go
    obtain ⟨_,_,go⟩ := option_bind_some go
    obtain ⟨_,_,go⟩ := option_bind_some go
    obtain ⟨_,bound,go⟩ := option_bind_some go
    cases go
    have safe : Safe w s.heap {child with joined := true} := all k child get
    exact ⟨(all.insert k safe).others _,(bindStack bound).trans empty,.ret⟩
  | beginWorker id =>
    have value : Conc.evalPure (program w).wordWidth ft s.heap.raw t [] (.const w.intWidth 7) =
        some (.word 7) := by cases w <;> rfl
    dsimp only [worker] at go
    rw [value] at go
    cases go
    exact ⟨all.others _,empty,.check id (SortedMap.find?_insert_same ..)⟩
  | check id read =>
    rw [id,workerLookup agree] at ty
    cases ty
    dsimp only [guardedDiv] at go
    rw [hit w s c read] at go
    cases go
    exact ⟨all.others _,empty,.quotient⟩
  | quotient =>
    dsimp only [divide] at go
    obtain ⟨_,_,go⟩ := option_bind_some go
    cases go
    exact ⟨all.others _,empty,.ret⟩
  | ret =>
    dsimp only [Conc.resume] at go
    obtain ⟨_,_,go⟩ := option_bind_some go
    obtain ⟨_,_,go⟩ := option_bind_some go
    rw [empty] at go
    cases go
    exact ⟨all.others _,rfl,pc.symm ▸ Phase.ret⟩

theorem live (agree : TypesAgree types (rawTable w)) :
    ConcLiveAt (machine w types mmio limit) (ConcEntryCaps (machine w types mmio limit)) entry := by
  apply (invariant agree).liveAt
  intro s all c t get _ fid arms pc ft ty
  change t.funcId = 1 at fid
  change types.get t.funcId = some ft at ty
  rw [fid,workerLookup agree] at ty
  cases ty
  have phase := (all _ _ get).2
  rw [pc] at phase
  cases phase with
  | check _ read => exact ⟨_,hit w s c read⟩

theorem cert (built : collectProgTypes (program w) = some types) :
    ConcDeadArmCert (machine w types mmio limit) [entry] := by
  refine ⟨(replay w).1,built,?_,?_⟩
  · intro a mem
    cases List.mem_singleton.mp mem
    exact valid w
  · intro a mem
    cases List.mem_singleton.mp mem
    exact live (collectRawProgTypes_agree built (replay w).2)

theorem bundle (w : WordWidth) : ConcDeadArmBundle (program w) [(1,[0],0)] := by
  obtain ⟨types,built,_⟩ := MultiReplay.collectConc (replay w).2
  refine ⟨rfl,types,[entry],rfl,?_⟩
  intro mmio limit
  exact ⟨⟨initial,ConcEntryCaps.of_initConcState (m := machine w types mmio limit) (init w)⟩,
    cert built⟩

def childChoice : SchedChoice := {tid := 1}
def schedule : List SchedChoice := [{},childChoice,childChoice,childChoice,childChoice,{},{}]

theorem erased_sound (w : WordWidth) (mmio : MmioOracle) (limit : Nat) (caps : IsaFeat → Bool) :
    ∃ (types : ProgTypes) (plan : DeadArmPlan),
      collectProgTypes (program w) = some types ∧
      plan.map (fun a => (a.funcId,a.path,a.liveArm)) = [(1,[0],0)] ∧
      let m := machine w types mmio limit
      let s := {initial with caps}
      (runErasedConc m plan schedule (.ofConc s)).conc = m.run schedule s := by
  obtain ⟨types,plan,built,mapped,sound⟩ := (bundle w).erased_sound
  exact ⟨types,plan,built,mapped,sound mmio limit _
    (ConcEntryCaps.of_initConcState (m := machine w types mmio limit) (init w) caps) schedule⟩

/-! Replay the seven scheduled instructions to witness both the actual
plan lookup and the transfer of the quotient into the parent. -/

def waiting : ThreadState := {mainThread.number 0 1 with expr := waitForChild}
def child (w : WordWidth) : ThreadState := {tid := 1,funcId := 1,expr := (worker w).body}

def forked (w : WordWidth) : ErasedConcMachine :=
  {conc := {initial with
     threads := (initial.threads.insert 1 (child w)).insert 0 waiting,nextTid := 2}
   paths := (SortedMap.empty.insert 1 {}).insert 0 {path := [0]}}

def atGuard (w : WordWidth) : ThreadState :=
  {(child w).derived 0 (.word 7) [] with expr := guardedDiv}

def install (z : ErasedConcMachine) (t : ThreadState) (p : BranchPath) : ErasedConcMachine :=
  {conc := {z.conc with threads := z.conc.threads.insert t.tid t}
   paths := z.paths.insert t.tid {path := p}}

def checking (w : WordWidth) := install (forked w) (atGuard w) [0]

theorem toGuard (agree : TypesAgree types (rawTable w)) :
    runErasedConc (machine w types mmio limit) [] [{},childChoice] (.ofConc initial) =
      checking w := by
  let m := machine w types mmio limit
  have spawn : stepErasedConc m [] {} (.ofConc initial) = forked w :=
    stepErasedConc_of_transition (t := mainThread) rfl rfl rfl (parentLookup agree) (by cases w <;> rfl)
  have constant : stepErasedConc m [] childChoice (forked w) = checking w :=
    stepErasedConc_of_transition (t := child w) rfl rfl rfl (workerLookup agree) (by cases w <;> rfl)
  rw [runErasedConc,spawn,runErasedConc,constant]; rfl

theorem reachedSite (built : collectProgTypes (program w) = some types) :
    let m := machine w types mmio limit
    let z := checking w
    ConcReached m (ConcEntryCaps m) z ∧ z.conc.status = .running ∧
      z.conc.threads.find? 1 = some (atGuard w) ∧ EnabledThread childChoice (atGuard w) ∧
      (atGuard w).expr = .branch guardNz [divide,.ret [0] [] {}] ∧
      [entry].find? (site (atGuard w).funcId (z.pc 1).path guardNz) = some entry := by
  intro m z
  exact ⟨⟨initial,[{},childChoice],ConcEntryCaps.of_initConcState (m := m) (init w),
    toGuard (collectRawProgTypes_agree built (replay w).2)⟩,rfl,rfl,rfl,rfl,rfl⟩

def dividing (w : WordWidth) : ThreadState := {refined (atGuard w) with expr := divide}
def returning (w : WordWidth) : ThreadState :=
  {(dividing w).derived 2 (.word 1) [0,1] with expr := .ret [2] [] {}}
def completed (w : WordWidth) : ThreadState := {returning w with completed := some [.word 1]}
def received : ThreadState := {waiting.set 1 (.word 1) with expr := finish}

theorem completes (built : collectProgTypes (program w) = some types) :
    let m := machine w types mmio limit
    let z := runErasedConc m [entry] schedule (.ofConc initial)
    z.conc = m.run schedule initial ∧ z.conc.status = .halted [] ∧
      (z.conc.threads.find? 0).bind (fun t => t.regs.find? 1) = some (.word 1) ∧
      (z.conc.threads.find? 1).map ThreadState.joined = some true := by
  intro m z
  have startOk : ConcEntryCaps m initial := ConcEntryCaps.of_initConcState (m := m) (init w)
  have agree := collectRawProgTypes_agree built (replay w).2
  refine ⟨concDeadArmPlan_sound (cert built) startOk schedule,?_⟩
  have reach : ConcReached m (ConcEntryCaps m) (.ofConc initial) := ⟨initial,[],startOk,rfl⟩
  let a := install (checking w) (dividing w) [0,0]
  let b := install a (returning w) [0,0,0]
  let d := install b (completed w) [0,0,0]
  let e := install {d with conc := {d.conc with
    threads := d.conc.threads.insert 1 {completed w with joined := true}}} received [0,0]
  let f := install {e with conc := {e.conc with status := .halted []}}
    {received with completed := some []} [0,0]
  have branch : stepErasedConc m [entry] childChoice (checking w) = a :=
    stepErasedConc_of_transition (t := atGuard w) rfl rfl rfl (workerLookup agree) rfl
  have div : stepErasedConc m [entry] childChoice a = b :=
    stepErasedConc_of_transition (t := dividing w) rfl rfl rfl (workerLookup agree) rfl
  have ret : stepErasedConc m [entry] childChoice b = d :=
    stepErasedConc_of_transition (t := returning w) rfl rfl rfl (workerLookup agree) rfl
  have join : stepErasedConc m [entry] {} d = e :=
    stepErasedConc_of_transition (t := waiting) rfl rfl rfl (parentLookup agree) rfl
  have halt : stepErasedConc m [entry] {} e = f :=
    stepErasedConc_of_transition (t := received) rfl rfl rfl (parentLookup agree) rfl
  have first : stepErasedConc m [entry] childChoice (stepErasedConc m [entry] {} (.ofConc initial)) =
      checking w := by
    change runErasedConc m [entry] [{},childChoice] (.ofConc initial) = _
    rw [runErasedConc_eq (cert built) reach]
    exact toGuard agree
  have result : z = f := by
    unfold z schedule
    rw [runErasedConc,runErasedConc,first,
      runErasedConc,branch,runErasedConc,div,runErasedConc,ret,runErasedConc,join,
      runErasedConc,halt]
    rfl
  rw [result]
  exact ⟨rfl,rfl,rfl⟩

end LambekProof.ConcDeadBranchTests
