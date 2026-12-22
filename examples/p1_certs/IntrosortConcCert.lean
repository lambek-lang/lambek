import LambekProof.ConcDeadBranch

/-! A closed fork of two insertion-sort leaves. In the smoke extraction
function 9 splits the mutable slice, transfers a fragment to a worker,
then joins the returned permission. Here both halves run as children.
We specialize the shift_spec loop (functions 22 and 25) to two words.
The hole starts at 1. Moving the predecessor opens hole 0, where the
next iteration installs the key. Each store uses the checked index.
A failed fork reports failure and still joins any outstanding child. -/
namespace IntrosortConcCert
open LambekSpec LambekProof Verify

def elt : E := .bits (.int .u64)
def wordTy : V := .bits (.int .u64)
def mem (a b : Nat) (init := false) : C :=
  .mem elt 0 (.var a) (.var b) (if init then full else .uninit)
def top : C := .stackTop 0 0
def quant : FuncQuant := {forallNoms := ⟨[0],[],[],[],[],[]⟩,forallPos := [0,1]}

def bounds := NarrowCond.brLt 19 22 23

def release (c fresh out : Nat) : Expr :=
  .step (.ghost (.dropMem c fresh)) <|
  .step (.ghost (.joinMem fresh 10 (fresh+1))) (.ret [out] [fresh+1] {})

def closeHole : Expr :=
  .step (.mem (.store 31 25 14 [] none [3])) <|
  .step (.ghost (.joinMem 14 15 16)) <|
  .step (.ghost (.joinMem 12 16 17)) <|
  .step (.pure (.select .u64) [19,16,3] 35) (release 17 18 35)

def back := Expr.contLoop [36] [21,10,11] {}
def shift : Expr :=
  .step (.mem (.store 31 25 14 [] none [16])) <|
  .step (.ghost (.joinMem 14 15 20)) <|
  .step (.ghost (.joinMem 12 20 21)) <|
  .step (.pure (.const .u64 0) [] 36) back

def storeHole : Expr :=
  .step (.mem (.splitIdxPos 24 25 26 4 5 23 22)) <|
  .step (.mem (.oneLen 27 25)) <|
  .step (.mem (.lenJoin 28 27 26)) <|
  .step (.mem (.ptrSplit 29 30 8 17 24 28)) <|
  .step (.mem (.ptrSplit 31 32 8 30 27 26)) <|
  .step (.ghost (.memSplit 9 12 13 24 28)) <|
  .step (.ghost (.memSplit 13 14 15 27 26)) <|
  .step (.pure (.alu .lt) [3,16] 33) <|
  .step (.pure (.alu .and) [19,33] 34) <|
  .branch (.brSwitch 34 1) [closeHole,shift]

def guardHole := Expr.branch bounds [storeHole,release 9 22 3]
def sizePair := Expr.step (.mem (.lenJoin 22 20 21)) guardHole
def secondLen := Expr.step (.mem (.oneLen 21 8)) sizePair
def header := Expr.step (.mem (.oneLen 20 5)) secondLen
def insertion := Expr.loop [18] [8,5,1] {} [(19,wordTy)]
  [(9,mem 0 3 true),(10,mem 3 1),(11,top)] {} header

def prepare : Expr :=
  .step (.mem (.oneLen 10 5)) <|
  .step (.mem (.oneLen 11 8)) <|
  .step (.mem (.ptrSplit 12 13 8 0 10 6)) <|
  .step (.mem (.ptrSplit 14 15 8 13 11 9)) <|
  .step (.ghost (.memSplit 0 2 3 10 6)) <|
  .step (.ghost (.memSplit 3 4 5 11 9)) <|
  .step (.mem (.put 12 5 2 6 [] none [2] none)) <|
  .step (.mem (.put 14 8 4 7 [] none [3] none)) <|
  .step (.mem (.load 12 5 6 [] none [16] none)) <|
  .step (.ghost (.joinMem 6 7 8)) <|
  .step (.mem (.ptrJoin 17 12 14)) <|
  .step (.pure (.const .u64 1) [] 18) insertion

def worker : Func :=
  {id := 1,quant, paramVals := [(0,.ptr elt (.cell 0) (.var 0) (.var 1)),
    (1,.len 8 (.var 0) (.var 1)),(2,wordTy),(3,wordTy)],
   paramCaps := [(0,mem 0 1)],retVals := [wordTy],retCaps := [mem 0 1],
   numVals := 37,numCaps := 24,numPacks := 0,
   body := .branch (.brUnconsLen 1 2 4 5 6) [.ret [2] [0] {},
     .branch (.brUnconsLen 6 3 7 8 9) [.ret [2] [0] {},prepare]]}

def sub (a b : Nat) : CallSubst := {cells := [(0,0)],pos := [(0,.var a),(1,.var b)]}
def pop (r c j x y : Nat) := Expr.step (.mem (.popStack r 2 3 c j)) (.ret [x,y] [0] {})
def restore (a b fresh d x y : Nat) : Expr :=
  .step (.ghost (.joinMem a b fresh)) <|
  .step (.ghost (.uncastMem d 4 (some (fresh,fresh+1)))) (pop d (fresh+1) (fresh+2) x y)

def forks : Expr :=
  .step (.mem (.splitCut 7 8 2 6 3)) <|
  .step (.mem (.ptrSplit 9 10 8 4 7 8)) <|
  .step (.ghost (.memSplit 5 6 7 7 8)) <|
  .step (.pure (.const .u64 9) [] 11) <|
  .step (.pure (.const .u64 4) [] 12) <|
  .step (.pure (.const .u64 5) [] 13) <|
  -- Each stack loan must carry a provably nonempty fragment.
  .branch (.brNz 7 14) [
  .branch (.brNz 8 15) [
  .branch (.brSpawn 1 [9,7,13,12] [6] 0 0 16 8 (sub 0 2)) [
    .branch (.brSpawn 1 [10,8,11,13] [7] 0 1 17 9 (sub 2 1)) [
      .threadJoin 16 8 [18] [10] {} <| .threadJoin 17 9 [19] [11] {} (restore 10 11 12 20 18 19),
      .threadJoin 16 8 [21] [15] {} (restore 15 7 16 22 5 5)],
    restore 6 7 19 23 5 5],
    restore 6 7 22 24 5 5],
    restore 6 7 25 25 5 5]

def parent : Func :=
  {id := 0,paramVals := [],paramCaps := [(0,.effect .sync)],retVals := [wordTy,wordTy],
   retCaps := [.effect .sync], numVals := 28,numCaps := 31,numPacks := 0,
   body := .step (.mem (.pushStack 32 8 0 0 1 1 0 1 2 1 2 3 4)) <|
     .branch (.brDivLen 0 8 3) [
       .step (.ghost (.castMem elt 4 1 2 3 4 5)) <|
       .step (.pure (.const .u64 2) [] 5) <|
       .branch (.brLe 5 3 6) [forks,
         .step (.ghost (.uncastMem 26 4 (some (5,28)))) (pop 26 28 29 5 5)],
       .step (.pure (.const .u64 2) [] 27) (pop 1 4 30 27 27)]}

def introsortProg : Prog :=
  {schema := [],packs := [],sigs := [],statics := [],externs := [],main := 0,
   funcs := [parent,worker],wordWidth := .w64}

def path : BranchPath := [1,1] ++ List.replicate 16 0
def introsortSites : List (Nat × List Nat × Nat) := [(1,path,0)]
def entry : DeadArmEntry := ⟨1,path,bounds,0⟩

theorem threaded : introsortProg.usesThreads = true := rfl
theorem valid : entry.Valid introsortProg :=
  ⟨.lt,worker,[storeHole,release 9 22 3],storeHole,rfl,rfl,rfl⟩

def machine (types : ProgTypes) (mmio : MmioOracle) (limit : Nat) : ConcMachine :=
  ⟨introsortProg,types,mmio,noConcExtern,limit⟩

-- Only these instructions occur between cut points. In particular no
-- ordinary instruction can install a continuation or a new loop target.
inductive Plain : Instr → Prop where
  | pure : Plain (.pure op args d)
  | split : Plain (.ghost (.memSplit i a b x y))
  | join : Plain (.ghost (.joinMem a b d))
  | drop : Plain (.ghost (.dropMem a b))
  | cast : Plain (.ghost (.castMem ty d r a n i j))
  | uncast : Plain (.ghost (.uncastMem d r opt))
  | one : Plain (.mem (.oneLen d r))
  | add : Plain (.mem (.lenJoin d i j))
  | ptr : Plain (.mem (.ptrSplit a b stride r n k))
  | combine : Plain (.mem (.ptrJoin d a b))
  | cut : Plain (.mem (.splitCut a b v r n))
  | idx : Plain (.mem (.splitIdxPos a b d i j r n))
  | load : Plain (.mem (.load r o c [] none [d] none))
  | put : Plain (.mem (.put r o c j [] none [v] none))
  | store : Plain (.mem (.store r o c [] none [v]))
  | push : Plain (.mem (.pushStack 32 8 0 0 1 1 0 1 2 1 2 3 4))
  | pop : Plain (.mem (.popStack r i f m j))

def Hole (r : RegEnv) := ∃ x : UInt64, r.find? 19 = some (.word x) ∧ x.toNat < 2

inductive Phase : RegEnv → Expr → Prop where
  | step (plain : Plain i) (next : ∀ s, Phase s k) : Phase r (.step i k)
  | ret : Phase r (.ret vs cs {})
  | wait (next : ∀ s, Phase s k) : Phase r (.threadJoin d h vs cs {} k)
  | spawn (left : ∀ s, Phase s a) (right : ∀ s, Phase s b) :
      Phase r (.branch (.brSpawn 1 vs cs sync h d tok σ) [a,b])
  | div (left : ∀ s, Phase s a) (right : ∀ s, Phase s b) :
      Phase r (.branch (.brDivLen n stride d) [a,b])
  | nz (left : ∀ s, Phase s a) (right : ∀ s, Phase s b) :
      Phase r (.branch (.brNz n d) [a,b])
  | le (left : ∀ s, Phase s a) (right : ∀ s, Phase s b) :
      Phase r (.branch (.brLe i n d) [a,b])
  | uncons (left : ∀ s, Phase s a) (right : ∀ s, Phase s b) :
      Phase r (.branch (.brUnconsLen n m eq one rest) [a,b])
  | choose (left : ∀ s, Phase s a) (right : ∀ s, Phase s b) :
      Phase r (.branch (.brSwitch i 1) [a,b])
  | start : Phase r (.step (.pure (.const .u64 1) [] 18) insertion)
  | enter (val : r.find? 18 = some (.word 1)) : Phase r insertion
  | zero : Phase r (.step (.pure (.const .u64 0) [] 36) back)
  | repeatAt (val : r.find? 36 = some (.word 0)) : Phase r back
  | first (j : Hole r) : Phase r header
  | second (j : Hole r) (a : r.find? 20 = some (.word 1)) : Phase r secondLen
  | sum (j : Hole r) (a : r.find? 20 = some (.word 1)) (b : r.find? 21 = some (.word 1)) :
      Phase r sizePair
  | check (j : Hole r) (len : r.find? 22 = some (.word 2)) : Phase r guardHole

def Safe : ThreadAssertion := fun _ t =>
  t.callStack = [] ∧ (t.loopTarget = none ∨ t.loopTarget = some ([19],header)) ∧ Phase t.regs t.expr

theorem workerCode (r : RegEnv) : Phase r worker.body :=
  .uncons (fun _ => .ret) fun _ => .uncons (fun _ => .ret) fun _ =>
    .step .one fun _ => .step .one fun _ => .step .ptr fun _ => .step .ptr fun _ =>
    .step .split fun _ => .step .split fun _ => .step .put fun _ => .step .put fun _ =>
    .step .load fun _ => .step .join fun _ => .step .combine fun _ => .start

theorem bodyCode (r : RegEnv) : Phase r storeHole :=
  .step .idx fun _ => .step .one fun _ => .step .add fun _ => .step .ptr fun _ =>
  .step .ptr fun _ => .step .split fun _ => .step .split fun _ => .step .pure fun _ =>
  .step .pure fun _ => .choose
    (fun _ => .step .store fun _ => .step .join fun _ => .step .join fun _ =>
      .step .pure fun _ => .step .drop fun _ => .step .join fun _ => .ret)
    (fun _ => .step .store fun _ => .step .join fun _ => .step .join fun _ => .zero)

theorem restoreCode (a b c d x y : Nat) (r : RegEnv) : Phase r (restore a b c d x y) :=
  .step .join fun _ => .step .uncast fun _ => .step .pop fun _ => .ret

theorem parentCode (r : RegEnv) : Phase r parent.body :=
  .step .push fun _ => .div
    (fun _ => .step .cast fun _ => .step .pure fun _ => .le
      (fun _ => .step .cut fun _ => .step .ptr fun _ => .step .split fun _ =>
        .step .pure fun _ => .step .pure fun _ => .step .pure fun _ =>
        .nz (fun _ => .nz (fun _ => .spawn (fun _ => .spawn
          (fun _ => .wait fun _ => .wait (restoreCode 10 11 12 20 18 19))
          (fun _ => .wait (restoreCode 15 7 16 22 5 5))) (restoreCode 6 7 19 23 5 5))
          (restoreCode 6 7 22 24 5 5)) (restoreCode 6 7 25 25 5 5))
      (fun _ => .step .uncast fun _ => .step .pop fun _ => .ret))
    (fun _ => .step .pure fun _ => .step .pop fun _ => .ret)

def env : Env :=
  ⟨introsortProg,.nil,.nil,.nil,.nil,(Table.nil.put 0 parent).put 1 worker,.nil,.nil⟩

variable {types : ProgTypes} {mmio : MmioOracle} {limit : Nat}
  {s : ConcState} {t u : ThreadState} {ft : FuncTypes} {c : SchedChoice}

-- The control data relevant to this worker is unchanged by register
-- updates, including parallel moves and result bindings at a join.
def control (v : ThreadState) := (v.callStack,v.loopTarget,v.expr)

theorem bindControl {ds vs} (h : t.bindVals ds vs = some u) : control u = control t := by
  obtain ⟨_,_,h⟩ := option_bind_some h
  cases Option.some.inj h
  suffices ∀ (ps : List (VReg × RawVal)) (v : ThreadState),
      control (ps.foldl (fun w p => w.set p.1 p.2) v) = control v from this _ _
  intro ps
  induction ps with
  | nil => intro v; rfl
  | cons p _ ih => intro v; exact ih (v.set p.1 p.2)

theorem moveControl {ds rs} (h : t.moves ds rs = some u) : control u = control t := by
  obtain ⟨_,_,h⟩ := option_bind_some h
  obtain ⟨_,_,h⟩ := option_bind_some h
  cases Option.some.inj h
  rfl

def Post {α : Type} (P : α → Prop) (x : Option α) := ∀ v, x = some v → P v

theorem takeArg {α β} {x : Option α} {f : α → Option β} {P : β → Prop}
    (k : ∀ a, x = some a → Post P (f a)) : Post P (x >>= f) := by
  intro v h
  obtain ⟨a,ok,h⟩ := option_bind_some h
  exact k a ok _ h

theorem done {α} {a : α} {P : α → Prop} (h : P a) : Post P (some a) :=
  fun _ e => Option.some.inj e ▸ h

theorem failed {α} {P : α → Prop} : Post P none := by intro _ e; cases e

def Stable (s : ConcState) (t : ThreadState) (ch : Conc.Change) :=
  ch.1.threads = s.threads ∧ control ch.2.1 = control t

theorem loadStable {r d} : Post (Stable s t) (Conc.load .w64 ft s t r [d]) := by
  refine takeArg ?_
  intro ty _
  cases ty <;> try exact failed
  iterate 4 (refine takeArg ?_; intro _ _)
  refine takeArg ?_
  intro v bind
  have h := bindControl bind
  exact done ⟨rfl,h⟩

theorem storeStable {r bs} : Post (Stable s t) (Conc.store s t r 0 bs) := by
  iterate 2 (refine takeArg ?_; intro _ _)
  exact done ⟨rfl,rfl⟩

theorem popStable {r} : Post (Stable s t) (Conc.free s t r true) := by
  refine takeArg ?_
  rintro ⟨l,_|o⟩ _ <;> try exact failed
  iterate 3 (refine takeArg ?_; intro _ _)
  split
  · exact done ⟨rfl,rfl⟩
  split <;> try exact failed
  refine takeArg ?_
  intro _ _
  exact done ⟨rfl,rfl⟩

theorem Plain.stable {i k} (h : Plain i) (pc : t.expr = .step i k) :
    Post (Stable s {t with expr := k})
      (Conc.transition introsortProg ft mmio noConcExtern limit s t c) := by
  rw [Conc.transition,pc]
  cases h <;> dsimp only [Conc.memory,Conc.ghost]
  case pure =>
    refine takeArg ?_
    intro _ _
    exact done ⟨rfl,rfl⟩
  case split | join | drop | one => exact done ⟨rfl,rfl⟩
  case cast | uncast | combine =>
    refine takeArg ?_
    intro _ move
    exact done ⟨rfl,moveControl move⟩
  case add | cut | idx =>
    iterate 2 (refine takeArg ?_; intro _ _)
    exact done ⟨rfl,rfl⟩
  case ptr =>
    refine takeArg ?_
    rintro ⟨_,_⟩ _
    refine takeArg ?_
    intro _ move
    refine takeArg ?_
    intro _ _
    have h := moveControl move
    exact done ⟨rfl,h⟩
  case load => exact loadStable
  case put | store =>
    refine takeArg ?_
    intro ty _
    cases ty <;> try exact failed
    iterate 2 (refine takeArg ?_; intro _ _)
    exact storeStable
  case push =>
    split
    · exact done ⟨rfl,rfl⟩
    · refine takeArg ?_
      rintro ⟨_,_⟩ _
      exact done ⟨rfl,rfl⟩
  case pop => exact popStable

def mainThread : ThreadState := {tid := 0,funcId := 0,expr := parent.body}
def initial : ConcState :=
  {heap := {raw := {}},threads := SortedMap.empty.insert 0 mainThread,nextAddr := 4096}

theorem init : initConcState introsortProg = some initial := by
  have heap : ViewHeap.initStatic introsortProg [] 4096 = some {raw := {}} := rfl
  unfold initConcState
  rw [heap]; rfl

theorem initialSafe (s : ConcState) (pre : ConcEntryCaps (machine types mmio limit) s) :
    AllThreads Safe s := by
  obtain ⟨args,code,addr,caps,h⟩ := pre
  cases initEq : initConcState (machine types mmio limit).prog args code addr <;>
    rw [initEq] at h <;> cases h
  unfold initConcState at initEq
  obtain ⟨_,_,initEq⟩ := option_bind_some initEq
  obtain ⟨f,found,initEq⟩ := option_bind_some initEq
  have eq : f = parent := Option.some.inj (found.symm.trans rfl)
  subst f
  obtain ⟨heap,_,initEq⟩ := option_bind_some initEq
  obtain ⟨v,startEq,initEq⟩ := option_bind_some initEq
  cases initEq
  cases args with
  | cons => contradiction
  | nil =>
    have eq : v = mainThread := Option.some.inj (startEq.symm.trans rfl)
    subst v
    exact AllThreads.singleton (s := {
      heap,threads := .empty,caps,nextAddr := Conc.highWater heap.raw addr})
      (u := mainThread) ⟨rfl,.inl rfl,parentCode _⟩ 0

def copyReg (t : ThreadState) (d r : Nat) (x : UInt64) : ThreadState :=
  {t with regs := t.regs.insert d (.word x),
          deps := t.deps.set d (t.deps.get r) (t.deps.get_le r)}

theorem copyWord {r x} (h : t.regs.find? r = some (.word x)) (d : Nat) :
    t.moves [d] [r] = some (copyReg t d r x) := by
  unfold ThreadState.moves
  dsimp only [List.zip,List.zipWith]
  rw [List.foldlM_cons]
  dsimp only
  rw [h]; rfl

theorem numberAt {r x} (h : t.regs.find? r = some (.word x)) : t.nat r = some x.toNat := by
  unfold ThreadState.nat ThreadState.word
  rw [h]; rfl

theorem hit (j : Hole t.regs) (len : t.regs.find? 22 = some (.word 2)) :
    ∃ v, Conc.narrow introsortProg ft c s t bounds = some (0,s,v,.branch 0) ∧
      control v = control t := by
  obtain ⟨x,read,lt⟩ := j
  refine ⟨copyReg t 23 19 x,?_,rfl⟩
  have n : t.nat 22 = some 2 := numberAt len
  unfold bounds Conc.narrow
  dsimp only
  rw [numberAt read,n,copyWord read]
  simp only [Option.bind_eq_bind,Option.bind_some,lt,decide_true,ite_true]
  rfl

def Frame (t : ThreadState) :=
  t.callStack = [] ∧ (t.loopTarget = none ∨ t.loopTarget = some ([19],header))

theorem Frame.of_control (h : Frame t) (eq : control u = control t) : Frame u := by
  obtain ⟨a,b,_⟩ := And.imp_right Prod.mk.inj (Prod.mk.inj eq)
  unfold Frame
  rw [a,b]
  exact h

theorem workerSafe {vs k v} (h : Conc.startThread k worker vs = some v) :
    Safe s.heap v := by
  have eq := bindControl h
  obtain ⟨a,b,pc⟩ := And.imp_right Prod.mk.inj (Prod.mk.inj eq)
  refine ⟨a,.inl b,?_⟩
  rw [pc]
  exact workerCode _

-- The scheduler may observe either result of the fork. A successful
-- spawn adds one fresh worker to the invariant before the parent resumes.
theorem spawnSafe {vs cs sync hv d tok σ a b}
    (all : AllThreads Safe s) (frame : Frame t)
    (left : ∀ r, Phase r a) (right : ∀ r, Phase r b)
    (pc : t.expr = .branch (.brSpawn 1 vs cs sync hv d tok σ) [a,b]) :
    Post (fun ch => OtherThreads Safe c.tid ch.1 ∧ Safe ch.1.heap ch.2.1)
      (Conc.transition introsortProg ft mmio noConcExtern limit s t c) := by
  rw [Conc.transition,pc]
  dsimp only [Conc.narrow]
  split
  · exact done ⟨all.others _,frame.1,frame.2,right _⟩
  · refine takeArg ?_
    intro _ narrow
    obtain ⟨_,fork,narrow⟩ := option_bind_some narrow
    cases narrow
    unfold Conc.spawn at fork
    obtain ⟨f,found,fork⟩ := option_bind_some fork
    have eq : f = worker := Option.some.inj (found.symm.trans rfl)
    subst f
    obtain ⟨_,_,fork⟩ := option_bind_some fork
    obtain ⟨child,start,fork⟩ := option_bind_some fork
    cases fork
    have safe := workerSafe (s := s) start
    exact done ⟨(all.insert _ (u := {child with
      curView := t.curView, storeView := .empty, storeBound := View.bot _
      acqView := t.curView, deps := .empty}) safe).others _,frame.1,frame.2,left _⟩

theorem Hole.insert {r : RegEnv} (j : Hole r) {d : Nat} (ne : 19 ≠ d) (v : RawVal) :
    Hole (r.insert d v) := by
  obtain ⟨x,read,lt⟩ := j
  exact ⟨x,(SortedMap.find?_insert_ne _ _ ne).trans read,lt⟩

theorem parentChecked : checkFunc env parent = some (0,[1,1]) := by decide +kernel
theorem workerChecked : checkFunc env worker = some (1,[]) := by decide +kernel
theorem parentLayout : (RawFuncTypes.build env parent).isSome = true := by decide +kernel
theorem workerLayout : (RawFuncTypes.build env worker).isSome = true := by decide +kernel

theorem replay : verifyProg introsortProg = .ok () ∧
    ∃ types, collectProgTypes introsortProg = some types := by
  obtain ⟨p,hp⟩ := Option.isSome_iff_exists.mp parentLayout
  obtain ⟨w,hw⟩ := Option.isSome_iff_exists.mp workerLayout
  have checked := MultiReplay.replayProg (prog := introsortProg) (env := env)
    rfl rfl rfl rfl rfl rfl rfl rfl
    (.cons (show MultiReplay.Checked env parent [1,1] p from ⟨parentChecked,hp⟩)
      (.cons (show MultiReplay.Checked env worker [] w from ⟨workerChecked,hw⟩) .nil)) rfl
  obtain ⟨types,built,_⟩ := MultiReplay.collectConc checked.2
  exact ⟨checked.1,types,built⟩

theorem invariant : ConcInvariant (machine types mmio limit)
    (ConcEntryCaps (machine types mmio limit)) (AllThreads Safe) := by
  refine .ofThreads initialSafe ?_
  rintro s all _ c t _ _ ⟨empty,target,phase⟩ ft _ y u ev go _
  change Conc.transition introsortProg ft mmio noConcExtern limit s t c = _ at go
  have frame : Frame t := ⟨empty,target⟩
  generalize pc : t.expr = e at phase
  cases phase with
  | step plain next =>
    rename_i i k
    obtain ⟨threads,eq⟩ := plain.stable pc _ go
    have hu : Frame u := Frame.of_control (t := {t with expr := k}) frame eq
    have expr := (Prod.mk.inj (Prod.mk.inj eq).2).2
    refine ⟨?_,hu.1,hu.2,?_⟩
    · intro j _ v get
      rw [threads] at get
      exact all _ _ get
    · change Phase u.regs u.expr
      rw [expr]
      exact next _
  | spawn left right => exact spawnSafe all frame left right pc _ go
  | wait next =>
    rw [Conc.transition,pc] at go
    obtain ⟨k,_,go⟩ := option_bind_some go
    obtain ⟨child,get,go⟩ := option_bind_some go
    obtain ⟨_,_,go⟩ := option_bind_some go
    obtain ⟨_,_,go⟩ := option_bind_some go
    obtain ⟨v,bound,go⟩ := option_bind_some go
    cases go
    have safe : Safe s.heap {child with joined := true} := all k child get
    have hv : Frame v := Frame.of_control (t := t.advance child.curView) frame (bindControl bound)
    exact ⟨(all.insert k safe).others _,hv.1,hv.2,next _⟩
  | ret =>
    rw [Conc.transition,pc] at go
    dsimp only [Conc.resume] at go
    obtain ⟨_,_,go⟩ := option_bind_some go
    obtain ⟨_,_,go⟩ := option_bind_some go
    rw [empty] at go
    cases go
    exact ⟨all.others _,rfl,target,pc.symm ▸ Phase.ret⟩
  | div left right | uncons left right =>
    rw [Conc.transition,pc] at go
    dsimp only [Conc.narrow] at go
    obtain ⟨_,n,narrow⟩ := option_bind_some go
    obtain ⟨_,_,n⟩ := option_bind_some n
    try dsimp only at n
    split at n <;> cases n <;> cases narrow
    · exact ⟨all.others _,empty,target,left _⟩
    · exact ⟨all.others _,empty,target,right _⟩
  | le left right =>
    rw [Conc.transition,pc] at go
    dsimp only [Conc.narrow] at go
    obtain ⟨_,n,narrow⟩ := option_bind_some go
    iterate 2 obtain ⟨_,_,n⟩ := option_bind_some n
    obtain ⟨v,mv,n⟩ := option_bind_some n
    have hv := frame.of_control (moveControl mv)
    try dsimp only at n
    split at n <;> cases n <;> cases narrow
    · exact ⟨all.others _,hv.1,hv.2,left _⟩
    · exact ⟨all.others _,empty,target,right _⟩
  | nz left right =>
    rw [Conc.transition,pc] at go
    dsimp only [Conc.narrow] at go
    obtain ⟨_,n,narrow⟩ := option_bind_some go
    obtain ⟨_,_,n⟩ := option_bind_some n
    obtain ⟨ty,tyEq,n⟩ := option_bind_some n
    clear tyEq
    cases ty <;> try contradiction
    case bits b =>
      cases b <;> try contradiction
      obtain ⟨v,mv,n⟩ := option_bind_some n
      have hv := frame.of_control (moveControl mv)
      try dsimp only at n
      split at n <;> cases n <;> cases narrow
      · exact ⟨all.others _,hv.1,hv.2,left _⟩
      · exact ⟨all.others _,empty,target,right _⟩
    case len =>
      try dsimp only at n
      split at n <;> cases n <;> cases narrow
      · exact ⟨all.others _,empty,target,left _⟩
      · exact ⟨all.others _,empty,target,right _⟩
  | choose left right =>
    rw [Conc.transition,pc] at go
    dsimp only [Conc.narrow] at go
    obtain ⟨_,n,narrow⟩ := option_bind_some go
    obtain ⟨x,_,n⟩ := option_bind_some n
    cases n
    cases x with
    | zero => cases narrow; exact ⟨all.others _,empty,target,left _⟩
    | succ x =>
      rw [Nat.min_eq_right (Nat.succ_pos x)] at narrow
      cases narrow
      exact ⟨all.others _,empty,target,right _⟩
  | start =>
    rw [Conc.transition,pc] at go
    cases go
    exact ⟨all.others _,empty,target,.enter (SortedMap.find?_insert_same ..)⟩
  | zero =>
    rw [Conc.transition,pc] at go
    cases go
    exact ⟨all.others _,empty,target,.repeatAt (SortedMap.find?_insert_same ..)⟩
  | enter val =>
    rw [Conc.transition,pc] at go
    let v := {t with expr := insertion, loopTarget := some ([19],header)}
    have mv : v.moves [19] [18] = some (copyReg v 19 18 1) := copyWord (t := v) val 19
    change Conc.jump s v ([19],header) [18] = _ at go
    unfold Conc.jump at go
    dsimp only at go
    rw [mv] at go
    cases go
    exact ⟨all.others _,empty,.inr rfl,.first ⟨1,SortedMap.find?_insert_same ..,by decide⟩⟩
  | repeatAt val =>
    rw [Conc.transition,pc] at go
    rcases target with h | h <;> rw [h] at go
    · contradiction
    change Conc.jump s t ([19],header) [36] = _ at go
    unfold Conc.jump at go
    dsimp only at go
    rw [copyWord val 19] at go
    cases go
    exact ⟨all.others _,empty,.inr h,.first ⟨0,SortedMap.find?_insert_same ..,by decide⟩⟩
  | first j =>
    rw [Conc.transition,pc] at go
    cases go
    exact ⟨all.others _,empty,target,.second (j.insert (d := 20) (by decide) _)
      (SortedMap.find?_insert_same ..)⟩
  | second j a =>
    rw [Conc.transition,pc] at go
    cases go
    exact ⟨all.others _,empty,target,.sum (j.insert (d := 21) (by decide) _)
      ((SortedMap.find?_insert_ne _ _ (by decide : 20 ≠ 21)).trans a)
      (SortedMap.find?_insert_same ..)⟩
  | sum j a b =>
    rw [Conc.transition,pc] at go
    dsimp only [sizePair,Conc.memory] at go
    rw [numberAt (t := {t with expr := guardHole}) a,
        numberAt (t := {t with expr := guardHole}) b] at go
    cases go
    exact ⟨all.others _,empty,target,.check (j.insert (d := 22) (by decide) _)
      (SortedMap.find?_insert_same ..)⟩
  | check j len =>
    obtain ⟨v,h,eq⟩ := hit (ft := ft) (c := c) (s := s) j len
    rw [Conc.transition,pc] at go
    dsimp only [guardHole] at go
    rw [h] at go
    cases go
    have hv := frame.of_control eq
    exact ⟨all.others _,hv.1,hv.2,bodyCode _⟩

theorem live : ConcLiveAt (machine types mmio limit)
    (ConcEntryCaps (machine types mmio limit)) entry := by
  apply invariant.liveAt
  intro s all c t get _ _ arms pc ft _
  have phase := (all _ _ get).2.2
  rw [pc] at phase
  cases phase with
  | check j len =>
    obtain ⟨v,h,_⟩ := hit (ft := ft) (c := c) (s := s) j len
    exact ⟨_,h⟩

theorem cert (built : collectProgTypes introsortProg = some types) :
    ConcDeadArmCert (machine types mmio limit) [entry] := by
  refine ⟨replay.1,built,?_,?_⟩
  · intro a ha
    cases List.mem_singleton.mp ha
    exact valid
  · intro a ha
    cases List.mem_singleton.mp ha
    exact live

theorem introsort_conc_cert : ConcDeadArmBundle introsortProg introsortSites := by
  obtain ⟨types,built⟩ := replay.2
  refine ⟨rfl,types,[entry],rfl,?_⟩
  intro mmio limit
  exact ⟨⟨initial,ConcEntryCaps.of_initConcState (m := machine types mmio limit) init⟩,
    cert built⟩

theorem erased (built : collectProgTypes introsortProg = some types)
    (start : ConcEntryCaps (machine types mmio limit) s) (schedule : List SchedChoice) :
    (runErasedConc (machine types mmio limit) [entry] schedule (.ofConc s)).conc =
      (machine types mmio limit).run schedule s :=
  concDeadArmPlan_sound (cert built) start schedule

end IntrosortConcCert
