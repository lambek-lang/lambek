import LambekProof.DeadBranch
import LambekProof.SeedX86Compose

namespace LambekProof.Tests
open LambekSpec RawMachine Examples Erasure

/-! The scalar model and the erased program share the same entry contract. -/

def inputs (f : Func) (a b : UInt64) : RawState :=
  {heap := {}, funcId := f.id, expr := f.body, nextAddr := 4096,
   regs := ((SortedMap.empty : RegEnv).insert 0 (.word a)).insert 1 (.word b)}

def scalar := certifyFunc Divide.mach Divide.fn Divide.cert.verified
  ⟨rfl,rfl⟩ Divide.cert.built rfl

theorem scalar_divide (a d : UInt64) (nz : d.toNat ≠ 0) :
    Returns {} (a.toNat / d.toNat) (scalar.model [{},{},{}] (inputs Divide.fn a d)) := by
  apply (scalar.refines _ _ rfl rfl _).mp
  refine WP.branch rfl rfl rfl (Divide.hit rfl nz _) rfl ?_
  refine WP.pureStep rfl rfl rfl (Eval.divNz (a := a) rfl rfl nz) ?_
  exact WP.halt (vs := [num (a.toNat / d.toNat)]) rfl rfl rfl rfl rfl rfl ⟨rfl,rfl⟩

/-- The immutable pool is framed across every iteration of the byte sum. -/
def poolRo := certifyFunc Ro.machine roMain roSumVerified ⟨rfl,rfl⟩ roSumBuilt rfl

theorem poolRo_sum : Returns roHeap 266 (poolRo.model roSchedule roStart) :=
  (poolRo.refines roSchedule roStart rfl rfl (Returns roHeap 266)).mp roSum_raw_ok

namespace Cell
open Examples.Replay

/-- Swap a byte through a linear cell. Taking consumes the full capability,
and putting consumes the uninitialized one and returns full ownership. -/
def elem : Verify.E := .bits (.int .u8) false
def addr : Verify.V := .ptr elem (.cell 0) (.var 0) (.var 1)
def one : Verify.V := .isOne 1 (.var 0) (.var 1)
def octet : Verify.V := .bits (.int .u8)
def cap (perm : MemPerm) : Verify.C := .mem elem 0 (.var 0) (.var 1) perm
def scope : NomScope := {noms := ⟨[0],[],[],[],[],[]⟩, pos := [0,1]}

def refill : Expr :=
  .step (.mem (.put 0 1 2 3 [] none [2])) <|
  .ret [3] [3] {}

def body := Expr.step (.mem (.take 0 1 0 2 [] none [3])) refill

def fn : Func := {mainFn body 4 4 with
  quant := {forallNoms := scope.noms, forallPos := scope.pos}
  paramVals := [(0,addr),(1,one),(2,octet)], paramCaps := [(0,cap Verify.full)]
  retVals := [octet], retCaps := [cap Verify.full]}

def slots : RawFuncTypes :=
  ⟨#[addr,one,octet,octet],#[cap Verify.full,top,cap .uninit,cap Verify.full]⟩
def mach := machine (singleton fn) slots

def args : Verify.Ctx :=
  {names := scope.addNom .stack 0, nonempty := [(.var 0,.var 1)],
   vs := #[some addr,some one,some octet], cs := #[some (cap Verify.full)], live := 1,
   undo := [.cap 0 none,.val 2,.val 1,.val 0]}
def start : Verify.Ctx :=
  {args with cs := args.cs.push (some top), live := 2, top := some 1, undo := .cap 1 none :: args.undo}
def taken : Verify.Ctx :=
  {start with
   cs := #[none,some top,some (cap .uninit)], vs := start.vs.push (some octet),
   undo := .val 3 :: .cap 2 none :: .cap 0 (some (cap Verify.full)) :: start.undo}
def filled : Verify.Ctx :=
  {taken with
   cs := #[none,some top,none,some (cap Verify.full)],
   undo := .cap 3 none :: .cap 2 (some (cap .uninit)) :: taken.undo}
def doneCtx : Verify.Ctx :=
  {filled with
   cs := #[none,some top,none,none], live := 1,
   undo := .cap 3 (some (cap Verify.full)) :: filled.undo}

theorem checked : Checked (envOf fn) fn start {} body doneCtx filled slots := by
  refine instr (a := taken) (v := ⟨#[addr,one,octet],#[cap Verify.full,top]⟩) rfl rfl ?_
  refine instr (a := filled) (v := ⟨slots.vs,#[cap Verify.full,top,cap .uninit]⟩) rfl rfl ?_
  exact ⟨rfl,rfl⟩

def swap : CertifiedFunc mach fn :=
  let replay := replaySingleton (s := scope) (a := args)
    rfl rfl rfl rfl rfl rfl rfl checked rfl rfl rfl rfl
  certifyFunc mach fn replay.1 ⟨rfl,rfl⟩ replay.2 rfl

def heap (b : UInt8) : RawHeap :=
  {blocks := [⟨0,4096,3,1,[some 5,some b,some 9],false,false,true⟩], nextLoc := 1}

def entry : RawState :=
  {heap := heap 17, funcId := 0, expr := body, nextAddr := 4099,
   regs := (((SortedMap.empty : RegEnv).insert 0 (.ptr 0 1)).insert 1 .zeroSlot).insert 2 (num 42)}

theorem update : Returns (heap 42) 17 (swap.model [{},{},{}] entry) := by
  apply (swap.refines _ _ rfl rfl _).mp
  refine WP.memStep (y := put entry 3 (num 17)) rfl rfl rfl (Eval.take rfl) ?_
  refine WP.memStep (y := {put entry 3 (num 17) with heap := heap 42, expr := refill})
    rfl rfl rfl (Eval.putCell rfl) ?_
  exact WP.halt (vs := [num 17]) rfl rfl rfl rfl rfl rfl ⟨rfl,rfl⟩

end Cell

def fib (n : Nat) := certifyFunc (fibMachine n) (fibMain n)
  (fibVerified n) (fibSolo n) (fibBuilt n) rfl

theorem fib_loop (n : Nat) (bound : n < 2^64) :
    ((fib n).model (fibSchedule n) (fibStart n)).outcome? =
      some (.halted [num (natFib n)] [] []) :=
  ((fib n).refines (fibSchedule n) (fibStart n) rfl rfl
    (fun s => s.outcome? = some (.halted [num (natFib n)] [] []))).mp (fib_raw_ok n bound)

open LambekBackend SeedX86 in
/-- The physical witness and the lifted result agree on the same schedule,
including the heap used to interpret the ABI return values. -/
theorem fib_seed (n : Nat) (bound : n < 2^64)
    {q : PhysProg} {m : PhysMem} {rt : SoloRuntimeContract} {rsp : UInt64}
    (lowered : lowerSeedX86 (fibProg n) = .ok q)
    (image : SeedHeap (fibStart n).heap m rt.zone)
    (budget : ∀ cs, ((fib n).model cs (fibStart n)).outcome? =
        some (.halted [num (natFib n)] [] []) →
      PhysRunBudget (fibProg n) q (table fibTypes) zeroMmio rt 0 cs (fibStart n)
        (seedStart (fibStart n) m rsp)) :
    ∃ cs out, ((fib n).model cs (fibStart n)).outcome? = some (.halted [num (natFib n)] [] []) ∧
      PhysExec q zeroMmio rt (seedStart (fibStart n) m rsp) out ∧
      SeedOutcome ((fib n).model cs (fibStart n)).heap (.halted [num (natFib n)] [] []) out := by
  have eq (cs : Fuel) : runRaw (fibProg n) (table fibTypes) zeroMmio noRawExtern 0 cs
      (fibStart n) = (fib n).model cs (fibStart n) :=
    liftFunc_sound (fibMachine n) (fibMain n) cs (fibStart n) rfl rfl
  obtain ⟨cs,out,halt,exec,result⟩ := fib_seedX86_ok n bound lowered image
    (fun cs h => budget cs (by rw [← eq]; exact h))
  rw [eq] at halt result
  exact ⟨cs,out,halt,exec,result⟩

/-! Each test supplies an actual entry satisfying the erasure contract. -/

theorem erased_divide (a d : UInt64) (nz : d.toNat ≠ 0) (cs : Fuel) :
    (runErased Divide.mach Divide.plan cs {raw := inputs Divide.fn a d}).raw =
      scalar.model cs (inputs Divide.fn a d) := by
  have init : Divide.pre (inputs Divide.fn a d) := ⟨rfl,rfl,rfl,d,rfl,nz⟩
  rw [deadArmPlan_sound Divide.cert init]
  exact liftFunc_sound Divide.mach Divide.fn cs _ rfl rfl

def indexStart : RawState :=
  {roStart with
    expr := Index.fn.body,
    regs := (inputs Index.fn 3 4).regs.insert 2 (.ptr 0 0)}

/-- The last valid index leaves an empty suffix after the middle byte. -/
theorem erased_index :
    Returns roHeap 7 (runErased Index.mach Index.plan (List.replicate 11 {})
      {raw := indexStart}).raw := by
  have init : Index.pre indexStart := ⟨rfl,rfl,rfl,3,4,rfl,rfl,by decide⟩
  rw [deadArmPlan_sound Index.cert init]
  unfold Returns
  decide +kernel

/-- This includes the boundary where the entire slice is one chunk. -/
theorem erased_chunk (n : UInt64) (ge : 16 ≤ n.toNat) :
    Returns {} (n.toNat - 16) (runErased Chunk.mach Chunk.plan [{},{},{}]
      {raw := inputs Chunk.fn 0 n}).raw := by
  have init : Chunk.pre (inputs Chunk.fn 0 n) := ⟨rfl,rfl,rfl,n,rfl,ge⟩
  rw [deadArmPlan_sound Chunk.cert init]
  change WP Chunk.mach [{},{},{}] (inputs Chunk.fn 0 n) (Returns {} (n.toNat - 16))
  refine WP.branch (i := 0)
    (y := put (put (inputs Chunk.fn 0 n) 2 .zeroSlot) 3 (num (n.toNat - 16)))
    rfl rfl rfl ?_ rfl ?_
  · rw [Chunk.test,Eval.brTakeBytes (w := n) rfl,ite_eq_left ge]
  refine WP.pureStep (v := num (n.toNat - 16)) rfl rfl rfl rfl ?_
  exact WP.halt (vs := [num (n.toNat - 16)]) rfl rfl rfl rfl rfl rfl ⟨rfl,rfl⟩

namespace Narrow

/-- Check both evaluators against the entire expected state, including
untouched registers, zero-slot witnesses and the original heap. -/
def Agrees (p : Prog) (t : RawFuncTypes) (s : RawState) (test : NarrowCond)
    (i : Nat) (y : RawState) : Prop :=
  Erasable test i ∧ narrow p t {} s test = some (i,y) ∧ erasedNarrow p t s test i = some y

def peel := NarrowCond.brUnconsLen 0 2 1 2 3
def lenInput (n : UInt64) := put roStart 0 (.word n)

example : Agrees roSumProg {} (lenInput 0) peel 0 (put (lenInput 0) 1 .zeroSlot) :=
  ⟨.empty,rfl,rfl⟩

example : Agrees roSumProg {} (lenInput 1) peel 1
    (put (put (lenInput 1) 2 .zeroSlot) 3 (num 0)) := ⟨.uncons,rfl,rfl⟩

def compareIdx := NarrowCond.brLtIdx 0 1 2 2 3 3 4 5 6
def indices (a b : UInt64) := put (inputs Index.fn a b) 2 (num 8)
def splitAtTwo (s : RawState) := put (put (put s 3 (num 2)) 4 .zeroSlot) 5 (num 5)

example : Agrees roSumProg {} (indices 2 6) compareIdx 0
    (put (splitAtTwo (indices 2 6)) 6 (num 3)) := ⟨.ltIdx,rfl,rfl⟩

-- Equality binds only the split. Register 6 stays absent.
example : Agrees roSumProg {} (indices 2 2) compareIdx 1
    (splitAtTwo (indices 2 2)) := ⟨.eqIdx,rfl,rfl⟩

example : Agrees roSumProg {} (indices 6 2) compareIdx 2
    (put (splitAtTwo (indices 6 2)) 6 (num 3)) := ⟨.gtIdx,rfl,rfl⟩

def bytes := put (put roStart 0 (.ptr 0 0)) 1 (num 4)
def adjacent := put bytes 2 (.ptr 0 4)

example : Agrees roSumProg {} adjacent (.brAdj 0 1 2 3) 0 (put adjacent 3 .zeroSlot) :=
  ⟨.adj,rfl,rfl⟩

def castResult := put (put bytes 2 (.ptr 0 0)) 3 (num 2)

example : Agrees roSumProg {} bytes (.brPoolCastPod (.bits (.int .u16)) 0 1 2 3) 0
    castResult := ⟨.poolCastPod,rfl,rfl⟩

def layouts : Prog := {roSumProg with schema := [
  (0,{byteSize := 2, align := 1, disc := .unit,
      arms := [⟨[⟨0,.bits (.int .u16) true⟩],[]⟩]}),
  (1,{byteSize := 2, align := 1, disc := .tag 0 .u8,
      arms := [⟨[],[(1,1)]⟩,⟨[⟨1,.bits (.int .u8)⟩],[]⟩]})]}

example : Agrees layouts {} bytes (.brPoolCastPod (.data 0) 0 1 2 3) 0
    castResult := ⟨.poolCastPod,rfl,rfl⟩

def tagged := {Cell.entry with heap := Cell.heap 1}
def matchTypes (o : Owner PoolRef) : RawFuncTypes :=
  ⟨#[.ptr (.data 1) o (.var 0) (.var 1)],#[]⟩

example : Agrees layouts (matchTypes (.cell 0)) tagged
    (.brMatch 1 0 1 0 (.cell [⟨1,[],[2]⟩,⟨3,[4],[]⟩])) 1 tagged :=
  ⟨.matchArm,rfl,rfl⟩

def poolMatch := NarrowCond.brMatch 1 0 1 0 (.pool [[],[(3,4)]])
def fields (s : RawState) := put (put s 3 (.ptr 0 2)) 4 .zeroSlot

-- Both the scrutinee and the field have nonzero offsets.
example : Agrees layouts (matchTypes (.pool .static)) tagged poolMatch 1
    (fields tagged) := ⟨.matchArm,rfl,rfl⟩

-- Even an absent heap cannot interfere with erased field address formation.
example : erasedNarrow layouts {} {tagged with heap := {}} poolMatch 1 =
    some (fields {tagged with heap := {}}) := rfl

def packed : Prog := {roSumProg with packs := [
  (0,{disc := .tag, slotCount := 1, arms := [{valTypes := []},{
    existsQuant := {pos := [0]}, valTypes := [.bits (.int .u64)],
    zeroValWits := [.eqPos (.var 0) (.var 0)]}]}),
  (1,{disc := .nicheZero 0, slotCount := 1, arms := [{valTypes := []},{valTypes := [.nz]}]})]}
def openTest := NarrowCond.brOpenPack 0 [] 0 (some 0) [1] none
  [⟨{},[],[],[]⟩,⟨{pos := [0]},[2],[3],[]⟩]
def payload := inputs Index.fn 1 42

example : Agrees packed {} payload openTest 1 (put (put payload 2 (num 42)) 3 .zeroSlot) :=
  ⟨.openPack,rfl,rfl⟩

-- A zero niche selects an empty arm with no payload moves.
example : Agrees packed {} (lenInput 0)
    (.brOpenPack 1 [] 0 none [0] none [⟨{},[],[],[]⟩,⟨{},[1],[],[]⟩]) 0 (lenInput 0) :=
  ⟨.openPack,rfl,rfl⟩

end Narrow

namespace Feature
open Examples.Replay

def test := NarrowCond.brHasFeat .avx2 1
def body := Expr.step (.ghost (.dropImm 1)) (.ret [1] [] {})
def fn := {mainFn (guarded test body) 2 2 with paramVals := [(0,(ValTy.bits (P := PoolRef) (.int .u64))),(1,(ValTy.bits (P := PoolRef) (.int .u64)))]}
def slots : RawFuncTypes := ⟨#[(ValTy.bits (P := PoolRef) (.int .u64)),(ValTy.bits (P := PoolRef) (.int .u64))],#[top,.feat .avx2]⟩
def mach := machine (singleton fn) slots
def plan := [rootSite test]
def pre := Requires test body fun s => s.caps .avx2 = true

example : Narrow.Agrees mach.prog slots (inputs fn 13 42) test 1 (inputs fn 13 42) :=
  ⟨.noFeat,rfl,rfl⟩

def args := add (add emptyCtx 0) 1
def start := withStack args
def reserved := {start with cs := start.cs.push none}
def success := {start with
  cs := start.cs.push (some (.feat .avx2)), live := 2, undo := [.cap 1 none]}
def dropped := {reserved with undo := [.cap 1 (some (.feat .avx2)),.cap 1 none]}

theorem checked : Checked (envOf fn) fn start {} fn.body reserved reserved slots := by
  refine binaryReturn (arm := {cs := [(1,.feat .avx2)]}) (a := reserved) (b := success)
    (v := slots) (y := dropped) (z := dropped) (last := {reserved with undo := []})
    rfl rfl rfl rfl ?_ rfl rfl rfl rfl rfl rfl
  refine instr (a := dropped) (v := slots) rfl rfl ?_
  exact ⟨rfl,rfl⟩

theorem cert : DeadArmCert mach plan pre := by
  have replay := replaySingleton (s := {}) (a := args)
    rfl rfl rfl rfl rfl rfl rfl checked rfl rfl rfl rfl
  refine ⟨replay.1,replay.2,?_,?_⟩
  · intro a ha
    obtain rfl := List.mem_singleton.mp ha
    exact ⟨.hasFeat,fn,[body,.ret [0] [] {}],body,rfl,rfl,rfl⟩
  intro a ha
  obtain rfl := List.mem_singleton.mp ha
  refine root_live (t := slots) rfl (.step KeepsStack.ghostOp .ret) ?_
  intro s enabled c
  refine ⟨s,?_,rfl⟩
  rw [test,narrow,enabled]
  rfl

def entry := {inputs fn 13 42 with caps := fun f => f == IsaFeat.avx2}

theorem erased_feature : Returns {} 42 (runErased mach plan [{},{},{}] {raw := entry}).raw := by
  have init : pre entry := ⟨rfl,rfl,rfl,rfl⟩
  rw [deadArmPlan_sound cert init]
  exact ⟨rfl,rfl⟩

end Feature

namespace Closed
open Examples.Replay

def test := NarrowCond.brNz 0 1
def body := Expr.step (.pure (.const .u64 42) [] 2) (.ret [2] [] {})
def fn := mainFn (.step (.pure (.const .u64 1) [] 0) (guarded test body)) 3 1
def site : DeadArmEntry := ⟨0,[0],test,0⟩
def slots : RawFuncTypes := ⟨#[.bits (.int .u64),.nz,.bits (.int .u64)],#[top]⟩
def mach (mmio : RawMmioOracle) (limit : Nat) : Machine :=
  ⟨singleton fn,table slots,mmio,noRawExtern,limit⟩

def before := add initial 0
def reserved := {before with vs := before.vs.push none}
def success := add {before with undo := []} 1 .nz
def doneCtx := {reserved with vs := reserved.vs.push none}

theorem checked : Checked (envOf fn) fn initial {} fn.body doneCtx doneCtx slots := by
  let v : RawFuncTypes := ⟨#[.bits (.int .u64),.nz],#[top]⟩
  refine instr (a := before) (v := ⟨#[],#[top]⟩) rfl rfl ?_
  refine binaryReturn (arm := {vs := [(1,.nz)]}) (a := reserved) (b := success)
    (v := v) (y := add success 2) (z := add success 2) (last := {doneCtx with undo := []})
    rfl rfl rfl rfl ?_ rfl rfl rfl rfl rfl rfl
  refine instr (a := add success 2) (v := v) rfl rfl ?_
  exact ⟨rfl,rfl⟩

def entry (heap : RawHeap) (nextAddr : PhysAddr) (caps : IsaFeat → Bool) : RawState :=
  {heap,funcId := 0,expr := fn.body,nextAddr,caps}

theorem entryCaps (mmio limit caps) :
    EntryCaps (mach mmio limit) (entry {} 4096 caps) :=
  EntryCaps.of_initRawState (m := mach mmio limit) (s := entry {} 4096 (fun _ => false))
    (args := []) (code := []) (start := 4096) rfl caps

/-- Every successful initialization of this nullary main starts with empty
registers and stack, regardless of code placement or feature bits. -/
theorem entry_shape {s : RawState} (ok : EntryCaps (mach mmio limit) s) :
    ∃ heap nextAddr caps, s = entry heap nextAddr caps := by
  obtain ⟨args,code,start,caps,h⟩ := ok
  cases init : initRawState (mach mmio limit).prog args code start with
  | none => rw [init] at h; contradiction
  | some r =>
    rw [init] at h
    cases h
    obtain ⟨_,_,init⟩ := option_bind_some init
    obtain ⟨f,lookup,init⟩ := option_bind_some init
    change some fn = some f at lookup
    cases lookup
    obtain ⟨heap,_,init⟩ := option_bind_some init
    obtain ⟨regs,bind,init⟩ := option_bind_some init
    cases args with
    | cons => cases bind
    | nil =>
      cases bind
      cases init
      exact ⟨heap,highWater heap start,caps,rfl⟩

/-- Only the one-step prefix reaches the branch. All later running
prefixes are in the straight-line success arm. -/
theorem live (mmio limit) : LiveAt (mach mmio limit) (EntryCaps (mach mmio limit)) site := by
  intro z reach run _ _ arms pc t ty c
  change some slots = some t at ty
  cases ty
  obtain ⟨s,cs,ok,rfl⟩ := reach
  obtain ⟨heap,addr,caps,rfl⟩ := entry_shape ok
  rw [run_empty] at run pc ⊢
  cases cs with
  | nil => cases pc
  | cons a cs =>
    let guardState := {put (entry heap addr caps) 0 (num 1) with expr := guarded test body}
    let narrowed := put guardState 1 (num 1)
    cases cs with
    | nil => exact ⟨narrowed,rfl⟩
    | cons b cs =>
      have tail : Straight (mach mmio limit) body := .step KeepsStack.pureOp .ret
      exact False.elim (tail {narrowed with expr := body} rfl rfl cs run _ _ pc)

/-- The live arm returns 42 and the unreachable arm would return 1. -/
theorem bundle : ClosedDeadArmBundle (singleton fn) [(0,[0],0)] := by
  have replay := replaySingleton (s := {}) (a := emptyCtx)
    rfl rfl rfl rfl rfl rfl rfl checked rfl rfl rfl rfl
  refine ⟨⟨rfl,rfl⟩,rfl,table slots,[site],rfl,?_⟩
  intro mmio limit
  refine ⟨⟨_,entryCaps mmio limit (fun _ => false)⟩,replay.1,replay.2,?_,?_⟩
  · intro a ha
    obtain rfl := List.mem_singleton.mp ha
    exact ⟨.nz,fn,[body,.ret [0] [] {}],body,rfl,rfl,rfl⟩
  intro a ha
  obtain rfl := List.mem_singleton.mp ha
  exact live mmio limit

end Closed

end LambekProof.Tests
