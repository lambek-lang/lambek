import LambekBackend.Native.ISel
import LambekBackend.Native.StructMSSA
import LambekSpec.ConcSoloCollapse
import LambekSpec.Passes.WfRefines

/-! Solo scalar semantics at the virtual SSA boundary. Only the body and
runtime ports of a function participate. Allocation homes, spill markers,
parallel copies and frame layout belong to the subsequent simulation. -/
namespace LambekBackend
open LambekSpec LambekSpec.Passes

abbrev MSSAEnv := RegEnv
abbrev MSSATarget := List MVReg × MSSAExpr
abbrev MSSALoop := Option MSSATarget
-- A jump out of an inner loop restores the loop at the join's definition.
abbrev MSSAJoins := SortedMap JoinId (MSSATarget × MSSALoop)
abbrev MSSASlots := List (Nat × Loc × Nat) -- colour, location, padded bytes

structure MSSAFrame where
  funcId : FuncId
  regs : MSSAEnv
  joins : MSSAJoins
  loopTarget : MSSALoop
  stackSlots : MSSASlots
  retDsts : List MVReg
  nextExpr : MSSAExpr

structure MSSAMachine where
  prog : MSSAProg
  stackLimit : Nat := WordWidth.w64.maxAddr

structure MSSACore where
  heap : RawHeap
  funcId : FuncId
  expr : MSSAExpr
  regs : MSSAEnv := .empty
  joins : MSSAJoins := .empty
  loopTarget : MSSALoop := none
  stackSlots : MSSASlots := []
  callStack : List MSSAFrame := []
  stackUsed : Nat := 0
  nextAddr : PhysAddr
  status : RawStatus := .running
  caps : IsaFeat → Bool := fun _ => false
  -- Index by allocation attempt, so scheduling pure operations is silent.
  choices : Nat → RawChoice := fun _ => {}
  attempts : Nat := 0

structure MSSAState extends MSSACore where
  ioLog : List UInt64 := []
  mmioLog : List MmioEvent := []

/-- A GPR has one scalar interpretation. In particular ISel uses movReg
for both ptrAddr and pointer aliases. Preserve locations on copies, read
their bits on demand, and resolve loaded pointer words only at dereference. -/
def mssaBits (h : RawHeap) : RawVal → Option UInt64
  | .word w => some w
  | .ptr l off => do
    let b ← h.getBlock l
    guard (off ≤ b.size)
    return UInt64.ofNat (b.baseAddr + off)
  | _ => none

def MSSACore.word (s : MSSACore) (x : MVReg) :=
  s.regs.find? x >>= mssaBits s.heap

def MSSACore.values (s : MSSACore) (xs : List MVReg) := xs.mapM s.regs.find?

def MSSACore.put (s : MSSACore) (d : MVReg) (v : RawVal) :=
  { s with regs := s.regs.insert d v }

def MSSACore.choice (s : MSSACore) := s.choices s.attempts

def mssaImm (d : Int) := UInt64.ofNat (d % Int.ofNat WordWidth.w64.maxAddr).toNat

/-- x86 effective addresses wrap at 64 bits. LEA itself does no memory
access, so a one-past pointer need not resolve to a live byte. -/
def evalAddr (s : MSSACore) : AddrMode → Option UInt64
  | .baseDisp b d => do return (← s.word b) + mssaImm d
  | .sib b i k d => do
    guard ([1,2,4,8].contains k)
    return (← s.word b) + (← s.word i) * UInt64.ofNat k + mssaImm d
  | .ripStatic id d => do
    let l ← s.heap.staticLocs.lookup id
    return (← mssaBits s.heap (.ptr l 0)) + mssaImm d
  | .stackSlot k d => do
    let (l,_) ← s.stackSlots.lookup k
    return (← mssaBits s.heap (.ptr l 0)) + mssaImm d

theorem evalAddr_baseDisp {s : MSSACore} {b x} (h : s.word b = some x) (d) :
    evalAddr s (.baseDisp b d) = some (x + mssaImm d) := by
  rw [evalAddr,h]; rfl

theorem evalAddr_sib {s : MSSACore} {b i k x y} (hb : s.word b = some x)
    (hi : s.word i = some y) (hk : [1,2,4,8].contains k = true) (d) :
    evalAddr s (.sib b i k d) = some (x + y * UInt64.ofNat k + mssaImm d) := by
  rw [evalAddr,hk,hb,hi]; rfl

def MachCond.arm (ok : Bool) : Nat := if ok then 0 else 1

def MachCond.compareArm (op : AluOp) (w : IntWidth) (x y : UInt64) (neg : Bool) :
    Option Nat := do
  guard (MachCond.isComparison op)
  return MachCond.arm (((evalAluOp op w x y).toNat != 0) != neg)

def evalMachCond (s : MSSACore) : MachCond → Option Nat
  | .cmpReg op x y w neg => do MachCond.compareArm op w (← s.word x) (← s.word y) neg
  | .cmpImm op x n w neg => do MachCond.compareArm op w (← s.word x) (UInt64.ofNat n) neg
  | .atLeast x n => do return MachCond.arm ((← s.word x).toNat ≥ n)
  | .testBit x k => do
    guard (k < 64)
    return MachCond.arm (!(← s.word x).toNat.testBit k)
  | .testMask x m => do return MachCond.arm ((← s.word x).toNat &&& m == 0)
  | .compare3 x y => do
    let a := (← s.word x).toNat
    let b := (← s.word y).toNat
    return if a < b then 0 else if a == b then 1 else 2
  | .testNz x | .hasFeat _ x => do return MachCond.arm ((← s.word x).toNat != 0)
  | .switch x last => do return min (← s.word x).toNat last
  | .aligned x n | .divisible x n => do return MachCond.arm ((← s.word x).toNat % n == 0)
  | .pod p len a n => do
    return MachCond.arm ((← s.word p).toNat % a == 0 && (← s.word len).toNat % n == 0)
  | .always => some 0

namespace MSSACore

def load (s : MSSACore) (w : IntWidth) (addr : UInt64) : Option UInt64 := do
  let .ptr l off ← resolvePtr s.heap addr | none
  decodeWidth w (← s.heap.readBytes l off w.byteWidth)

def push (s : MSSACore) (limit k n a d : Nat) : Option MSSACore := do
  let padded := rawPaddedStackBytes n a
  let addr := s.choice.allocAddr.getD (rawPaddedStackBytes s.nextAddr a)
  if s.stackUsed + padded > limit || addr+n ≥ WordWidth.w64.maxAddr then
    return { s with status := .trapped }
  guard ((s.stackSlots.lookup k).isNone)
  let (l,h) ← s.heap.allocBlock .w64 addr n a true
  return { s.put d (.ptr l 0) with
           heap := h, nextAddr := max s.nextAddr (addr+n),
           stackSlots := (k,l,padded)::s.stackSlots, stackUsed := s.stackUsed+padded,
           attempts := s.attempts+1 }

def pop (s : MSSACore) (k : Nat) : Option MSSACore := do
  let (j,l,n)::rest := s.stackSlots | none
  guard (k == j && (← s.heap.getBlock l).isStack)
  return { s with heap := ← s.heap.freeBlock l, stackSlots := rest, stackUsed := s.stackUsed-n }

/-- As in brAllocCell, invalid alignment, refusal or failed placement returns
null. A host refusing a zero-byte request supplies allocSuccess = false. -/
def alloc (s : MSSACore) (n a minA d : Nat) : MSSACore := Id.run do
  let addr := s.choice.allocAddr.getD (rawPaddedStackBytes s.nextAddr a)
  let t := { s with attempts := s.attempts+1 }
  if s.choice.allocSuccess && Verify.pow2 a && a ≥ minA then
    if let some (l,h) := s.heap.allocBlock .w64 addr n a false then
      return { t.put d (.ptr l 0) with heap := h, nextAddr := max s.nextAddr (addr+n) }
  return t.put d (.word 0)

def free (s : MSSACore) (x : MVReg) : Option MSSACore := do
  let v ← s.regs.find? x
  let .ptr l 0 ← (match v with
    | .word w => resolvePtr s.heap w
    | _ => some v) | none
  guard (!(← s.heap.getBlock l).isStack)
  return { s with heap := ← s.heap.freeBlock l }

end MSSACore

/-- The selected multiplier omits its high bit. ISel.evalDivConst computes
h = mulhi(|x|,magic), then ((|x|-h)/2+h) >> (shift-1), with the shift-zero
identity, remainder reconstruction and sign correction of Lower.magicDiv. -/
def evalDivConst := ISel.evalDivConst .w64

/-- One runtime instruction produces a new core and its own output suffix.
Read-only and dependency flags constrain scheduling and preserve the same bytes. -/
def stepMSSAInstr (a : MSSAMachine) (s : MSSACore) (i : MSSAInstr) :
    Option (MSSACore × List UInt64) := do
  let put := fun d w => (s.put d (.word w), [])
  match i with
  | .movImm v d => return put d v
  | .movReg x d | .slotCast x d => return (s.put d (← s.regs.find? x),[])
  | .leaAddr addr d => return put d (← evalAddr s addr)
  | .alu op w x y d => return put d (evalAluOp op w (← s.word x) (← s.word y))
  | .aluImm op w n x d => return put d (evalAluOp op w (← s.word x) (w.trunc64 (mssaImm n)))
  | .unop op x d => return put d (evalUnOp .w64 op (← s.word x))
  | .divNz rem sign x y d =>
    let v ← s.word y
    guard (v.toNat ≠ 0)
    return put d (evalDivNz .w64 rem sign (← s.word x) v)
  | .divConst n m k rem sign x d =>
    guard (n.toNat ≠ 0)
    return put d (evalDivConst n m k rem sign (← s.word x))
  | .select w c x y d => return put d (evalSelect w (← s.word c) (← s.word x) (← s.word y))
  | .ptrEq x y d => return put d (evalAluOp .eq .u64 (← s.word x) (← s.word y))
  | .fnAddr f d => return put d (UInt64.ofNat (← s.heap.codeAddrs.lookup f))
  | .load w addr d .. => return put d (← s.load w (← evalAddr s addr))
  | .store w addr x _ =>
    let .ptr l off ← resolvePtr s.heap (← evalAddr s addr) | none
    let h ← s.heap.writeBytes l off (encodeWidth w (← s.word x))
    return ({ s with heap := h },[])
  | .stackAlloc k n align d => return (← s.push a.stackLimit k n align d,[])
  | .stackFree k => return (← s.pop k,[])
  | .allocCell x y minA d => return (s.alloc (← s.word x).toNat (← s.word y).toNat minA d,[])
  | .freeCell x => return (← s.free x,[])
  | .ioEmit x => return (s,[← s.word x])
  | .depPreserve .. => return (s,[])
  | .hasFeat f d => return put d (if s.caps f then 1 else 0)
  | _ => none

namespace MSSACore

def jump (s : MSSACore) (t : MSSATarget) (xs : List MVReg) : Option MSSACore := do
  let regs ← RawMachine.bindVals s.regs t.1 (← s.values xs)
  return { s with regs, expr := t.2 }

def enter (s : MSSACore) (m : MSSAProg) (k : MCallTarget) (xs : List MVReg) :
    Option MSSACore := do
  let fn ← match k with
    | .direct f => some f
    | .indirect x => do RawMachine.codeId s.heap (← s.word x)
    -- ISel.Context.args already prepends self and erases the zero-slot witness.
    | .closure x => do RawMachine.codeId s.heap (← s.load .u64 (← s.word x))
    | .extern _ => none
  let f ← m.funcs.find? (·.id == fn)
  let regs ← RawMachine.bindVals .empty (f.params.map Prod.fst) (← s.values xs)
  return { s with funcId := fn, expr := f.body, regs, joins := .empty,
                  loopTarget := none, stackSlots := [] }

def resume (s : MSSACore) (xs : List MVReg) : Option MSSACore := do
  guard s.stackSlots.isEmpty
  match s.callStack with
  | [] => return { s with status := .halted ((← xs.mapM s.word).map RawVal.word) }
  | f::fs =>
    let regs ← RawMachine.bindVals f.regs f.retDsts (← s.values xs)
    return { s with funcId := f.funcId, expr := f.nextExpr, regs, joins := f.joins,
                    loopTarget := f.loopTarget, stackSlots := f.stackSlots, callStack := fs,
                    stackUsed := s.stackUsed - rawCallFrameOverhead .w64 }

def control (s : MSSACore) (a : MSSAMachine) : Option MSSACore := do
  match s.expr with
  | .call k xs ds _ next =>
    if let .extern _ := k then none
    let used := s.stackUsed + rawCallFrameOverhead .w64
    if used > a.stackLimit then return { s with status := .trapped }
    let frame : MSSAFrame := ⟨s.funcId,s.regs,s.joins,s.loopTarget,s.stackSlots,ds,next⟩
    enter { s with callStack := frame::s.callStack, stackUsed := used } a.prog k xs
  | .tailCall k xs _ =>
    guard s.stackSlots.isEmpty
    s.enter a.prog k xs
  | .jp j ps body cont =>
    let joins := s.joins.insert j ((ps.map Prod.fst,body),s.loopTarget)
    return { s with joins, expr := cont }
  | .jmp j xs =>
    let (t,loopTarget) ← s.joins.find? j
    jump { s with loopTarget } t xs
  | .loop xs ps body =>
    let t := (ps.map Prod.fst,body)
    jump { s with loopTarget := some t } t xs
  | .contLoop xs => s.jump (← s.loopTarget) xs
  | .branch q arms => return { s with expr := ← listGet arms (← evalMachCond s q) }
  | .ret xs _ => s.resume xs
  | .exit x => return { s with status := .exited (← s.word x) }
  | .trap => return { s with status := .trapped }
  | .spawn .. | .join .. | .step .. => none

def transition (s : MSSACore) (a : MSSAMachine) : Option (MSSACore × List UInt64) := do
  match s.expr with
  | .step i next =>
    let (t,out) ← stepMSSAInstr a s i
    return ({ t with expr := next },out)
  | _ => return (← s.control a,[])

end MSSACore

/-- No successor at a terminal state. A running state with no successor is stuck. -/
def stepMSSA (a : MSSAMachine) (s : MSSAState) : Option MSSAState :=
  match s.status with
  | .running => s.transition a |>.map fun (t,out) => ⟨t,s.ioLog ++ out,s.mmioLog⟩
  | _ => none

/-- Explicit placement for an image with relocations. Static installation
depends only on the word width, declarations, code map and starting address. -/
def initMSSAStateWith (m : MSSAProg) (args : List UInt64) (code : List (FuncId × PhysAddr))
    (start : Nat) (choices : Nat → RawChoice) (caps : IsaFeat → Bool := fun _ => false) :
    Option MSSAState := do
  guard (m.arch == .x86_64 && 0 < start)
  let f ← m.funcs.find? (·.id == m.main)
  let image : Prog := { schema := [], packs := [], sigs := [], funcs := [], main := m.main,
                        statics := m.statics, externs := m.externs }
  let heap ← RawHeap.initStaticHeap image code start
  let regs ← RawMachine.bindVals .empty (f.params.map Prod.fst) (args.map RawVal.word)
  return { heap, funcId := f.id, expr := f.body, regs, nextAddr := RawMachine.highWater heap start,
           choices, caps }

/-- Convenience layout with symbolic function addresses and constant choices.
Use initMSSAStateWith for the actual ELF addresses and allocation stream. -/
def initMSSAState (m : MSSAProg) (args : List UInt64 := []) (codeBase : Nat := 4096)
    (choice : RawChoice := {}) : Option MSSAState :=
  initMSSAStateWith m args (m.funcs.map fun f => (f.id,codeBase + f.id)) codeBase (fun _ => choice)

theorem initMSSAStateWith_running {m args code start choices caps s}
    (h : initMSSAStateWith m args code start choices caps = some s) : s.status = .running := by
  simp only [initMSSAStateWith,bind,pure,Option.bind_eq_some_iff,Option.some.injEq] at h
  obtain ⟨_,_,_,_,_,_,_,_,rfl⟩ := h
  rfl

theorem initMSSAState_running {m args base c s}
    (h : initMSSAState m args base c = some s) : s.status = .running :=
  initMSSAStateWith_running h

variable {a : MSSAMachine} {s t u : MSSAState}

theorem stepMSSA_halted_none (a : MSSAMachine) {vs} (h : s.status = .halted vs) :
    stepMSSA a s = none := by rw [stepMSSA,h]

def MSSAStep (a : MSSAMachine) (s t : MSSAState) : Prop := stepMSSA a s = some t

inductive MSSAStar (a : MSSAMachine) : MSSAState → MSSAState → Prop where
  | refl (s : MSSAState) : MSSAStar a s s
  | cons {s t u : MSSAState} : MSSAStep a s t → MSSAStar a t u → MSSAStar a s u

theorem mssaStar_trans (h : MSSAStar a s t) (k : MSSAStar a t u) : MSSAStar a s u := by
  induction h with
  | refl => exact k
  | cons step _ ih => exact .cons step (ih k)

theorem mssaStep_ioLog_prefix (h : MSSAStep a s t) : s.ioLog <+: t.ioLog := by
  unfold MSSAStep stepMSSA at h
  split at h <;> try contradiction
  obtain ⟨⟨_,out⟩,_,rfl⟩ := Option.map_eq_some_iff.mp h
  exact ⟨out,rfl⟩

theorem mssaStar_ioLog_prefix (h : MSSAStar a s t) : s.ioLog <+: t.ioLog := by
  induction h with
  | refl => exact List.prefix_refl _
  | cons step _ ih => exact (mssaStep_ioLog_prefix step).trans ih

theorem mssaStar_mmioLog_eq (h : MSSAStar a s t) : t.mmioLog = s.mmioLog := by
  induction h with
  | refl => rfl
  | cons step _ ih =>
    rw [ih]
    unfold MSSAStep stepMSSA at step
    split at step <;> try contradiction
    obtain ⟨⟨_,_⟩,_,rfl⟩ := Option.map_eq_some_iff.mp step
    rfl

theorem mssaStep_deterministic (h : MSSAStep a s t) (k : MSSAStep a s u) : t = u :=
  Option.some.inj (Eq.trans h.symm k)

def MSSAState.obsTrace (s : MSSAState) : ObsTrace := s.ioLog.map ObsEvent.io

def MSSAState.outcome? (s : MSSAState) : Option RawOutcome :=
  match s.status with
  | .running => none
  | .halted vs => some (.halted vs s.ioLog s.mmioLog)
  | .exited v => some (.exited v s.ioLog s.mmioLog)
  | .trapped => some (.trapped s.ioLog s.mmioLog)
  | .stuck => some .stuck

def MSSATerminates (a : MSSAMachine) (s : MSSAState) (tr : ObsTrace) (out : RawOutcome) : Prop :=
  ∃ t, MSSAStar a s t ∧ t.obsTrace = tr ∧ t.outcome? = some out

def MSSAInfinite (a : MSSAMachine) (s : MSSAState) (f : Nat → MSSAState) : Prop :=
  f 0 = s ∧ ∀ n, MSSAStep a (f n) (f (n+1))

def MSSADiverges (a : MSSAMachine) (s : MSSAState) (tr : ObsTrace) : Prop :=
  ∃ f, MSSAInfinite a s f ∧ ∃ N, ∀ n ≥ N, (f n).obsTrace = tr

def MSSAReacts (a : MSSAMachine) (s : MSSAState) (tr : Nat → ObsEvent) : Prop :=
  ∃ f, MSSAInfinite a s f ∧ InfiniteTrace (fun n => (f n).obsTrace) tr

/-- Only explicit stack placements need a premise, as in AdmissibleChoice.
A failed heap allocation must still make progress on the null arm. -/
def MSSAPlacementOK (s : MSSAState) : Prop :=
  match s.expr with
  | .step (.stackAlloc _ n a _) _ =>
    ∀ addr, s.choice.allocAddr = some addr → (s.heap.allocBlock .w64 addr n a true).isSome = true
  | _ => True

/-- At the ABI boundary erase proof ports and project surviving scalar
results to their register bits. Keep exits and traps distinct. -/
def mssaRawOutcome (r : RawState) : Option RawOutcome := do
  match ← r.outcome? with
  | .halted vs io mmio =>
    let ws ← (vs.filter (· != .zeroSlot)).mapM (mssaBits r.heap)
    return .halted (ws.map RawVal.word) io mmio
  | out => return out

/-- Infinite raw paths must make progress at *every* prefix. In particular
the terminal stuttering allowed by runRaw cannot witness divergence. -/
def MSSARawInfinite (run : List RawChoice → RawState) (obs : Nat → ObsTrace) : Prop :=
  ∃ f : Nat → RawChoice, ∀ n,
    let r := run (streamPrefix f n)
    r.status = .running ∧ r.mmioLog = [] ∧ r.ioLog.map ObsEvent.io = obs n

/-- Backward behavior inclusion at fixed placement, feature map and stack
limit. The prefix clause also supplies witnesses for interrupted output.
Raw steps can consume different numbers of choices after instruction selection. -/
structure MSSARefines (run : List RawChoice → RawState) (a : MSSAMachine) (s : MSSAState) : Prop where
  progress : ∀ t, MSSAStar a s t → t.status = .running → MSSAPlacementOK t →
    ∃ u, MSSAStep a t u
  prefixes : ∀ t, MSSAStar a s t →
    ∃ cs, (run cs).status ≠ .stuck ∧ (run cs).mmioLog = [] ∧ (run cs).ioLog = t.ioLog
  terminates : ∀ tr out, MSSATerminates a s tr out →
    ∃ cs, (run cs).mmioLog = [] ∧ (run cs).ioLog.map ObsEvent.io = tr ∧
      mssaRawOutcome (run cs) = some out
  diverges : ∀ tr, MSSADiverges a s tr →
    ∃ obs, MSSARawInfinite run obs ∧ ∃ N, ∀ n ≥ N, obs n = tr
  reacts : ∀ tr, MSSAReacts a s tr →
    ∃ obs, MSSARawInfinite run obs ∧ InfiniteTrace obs tr

/-- Typed word entries include the closed, argument-free startup case.
Quantify over the actual code map independently of the static segment. -/
def SoloRefines (p : Prog) (m : MSSAProg) : Prop :=
  ∀ (args : List UInt64) code start caps limit choices types r f,
    RawProgTypes.build p = some types → CodeAddrsOk p code →
    p.lookupFunc? p.main = some f → initRawState p (args.map RawVal.word) code start = some r →
    (∃ log i w₀ w, InitEntryOk p f (args.map RawVal.word) r.heap log i w₀ w) →
    ∃ s, initMSSAStateWith m args code start choices caps = some s ∧
      MSSARefines (fun cs => runRaw p types zeroMmio noRawExtern limit cs { r with caps })
        ⟨m,limit⟩ s

/-! Differential checks on actual selected and scheduled bodies. -/
namespace MSSASanity

private def run (a : MSSAMachine) : Nat → MSSAState → Option MSSAState
  | 0, s => some s
  | n+1, s => do
    if s.status != .running then return s
    run a n (← stepMSSA a s)

def agrees (p : Prog) (c : RawChoice := {}) (coalesceOps := false) : Bool :=
  Option.isSome do
    let types ← RawProgTypes.build p
    let m := eraseProg (scheduleProg (← (selectProg .x86_64 p).toOption) coalesceOps)
    let code := p.funcs.map fun f => (f.id,4096 + f.id)
    let r ← initRawState p [] code
    let s ← initMSSAState m [] 4096 c
    let t ← run ⟨m,4096⟩ 256 s
    let u := runRaw p types zeroMmio noRawExtern 4096 (List.replicate 256 c) r
    let .halted .. ← u.outcome? | none
    guard (t.outcome? == u.outcome? && t.heap == u.heap && t.stackUsed == u.stackUsed)

private def divProg (x d : UInt64) (rem signed : Bool) : Prog :=
  let f : Func := {
    id := 0, paramVals := [], paramCaps := [], retVals := [.bits (.int .u64)], retCaps := []
    numVals := 4, numCaps := 1, numPacks := 0
    body := .step (.pure (.const .u64 x) [] 0) <|
      .step (.pure (.const .u64 d) [] 1) <|
      .branch (.brNz 1 2) [.step (.pure (.divNz rem signed) [0,2] 3) (.ret [3] [] {}),
                            .ret [1] [] {}] }
  { schema := [], packs := [], sigs := [], statics := [], externs := [], funcs := [f], main := 0 }

#guard agrees (divProg 100 7 false false)
#guard agrees (divProg 0xffffffffffffffff 7 true false)
#guard agrees (divProg 0x8000000000000000 0xffffffffffffffff false true)
#guard agrees (divProg 0xfffffffffffffff0 0xfffffffffffffff9 true true)

private def machine : MSSAMachine :=
  { prog := { arch := .x86_64, funcs := [], statics := [], externs := [], main := 0 } }

private def probe : MSSACore :=
  let s : MSSACore := { heap := {}, funcId := 0, expr := .trap, nextAddr := 4096 }
  ((s.put 0 (.word 128)).put 1 (.word 1)).put 2 (.word 0)

#guard ([(.cmpImm .slt 0 0 .u8,0),(.cmpReg .sle 0 1 .u8 true,1),(.atLeast 0 129,1),
         (.testBit 0 7,1),(.testMask 0 127,0),(.compare3 0 1,2),(.testNz 2,1),
         (.switch 0 5,5),(.aligned 0 8,0),(.hasFeat .avx2 1,0),(.divisible 0 3,1),
         (.pod 0 1 32 2,1),(.always,0)] : List (MachCond × Nat)).all fun (q,k) =>
  evalMachCond probe q == some k

#guard Option.isSome do
  let (s,_) ← stepMSSAInstr machine probe (.aluImm .add .u8 (-2) 1 3)
  guard (s.word 3 == some 255 && evalAddr s (.sib 0 1 8 (-9)) == some 127)
  let s := (s.put 4 (.word 0x8000000000000000)).put 5 (.word 0xffffffffffffffff)
  let (t,_) ← stepMSSAInstr machine s (.divNz false true 4 5 6)
  guard (t.word 6 == t.word 4)
  guard ((stepMSSAInstr machine s (.divNz false false 0 2 6)).isNone)
  guard ((stepMSSAInstr machine s (.parCopy (.edge []))).isNone)
  guard ((stepMSSAInstr machine s (.mmioLoad .u64 0 1)).isNone)
  guard ((stepMSSAInstr machine s (.atomicWaitEq .u64 (.baseDisp 0 0) 1 ⟨0,8,.system,false⟩)).isNone)
  guard ((s.control machine).any fun t => t.status == .trapped)
  guard ((MSSACore.control { s with expr := .spawn 0 [] 0 .trap .trap } machine).isNone)
  guard ((MSSACore.control { s with expr := .join 0 [] .trap } machine).isNone)

-- A jump across an inner loop must rebind contLoop to the outer loop.
#guard Option.isSome do
  let body := MSSAExpr.branch (.testNz 3) [
    .jp 0 [] (.contLoop [2]) (.loop [] [] (.jmp 0 [])), .exit 3]
  let s : MSSAState := { toMSSACore := { probe with expr := .loop [1] [(3,.gpr)] body } }
  let t ← run machine 10 s
  guard (t.outcome? == some (.exited 0 [] []))

-- The closure address is the sole argument after erasure. The callee
-- tail-calls another function while the caller owns a live stack slot.
#guard Option.isSome do
  let abi := callABI .x86_64 .fast [.gpr] [.gpr]
  let f : MSSAFunc := {
    id := 1, cc := .fast, abi, params := [(0,.gpr)], classes := #[some .gpr],
    numVals := 1, depRegs := [], body := .tailCall (.direct 2) [0] abi, spilledExpr := .trap,
    roRemat := [] }
  let m := { machine.prog with funcs := [f,{ f with id := 2, body := .ret [0] abi }] }
  let body := MSSAExpr.step (.stackAlloc 0 8 8 0) <|
    .step (.fnAddr 1 1) <| .step (.store .u64 (.stackSlot 0 0) 1 ⟨0,8,.system,false⟩) <|
    .call (.closure 0) [0] [2] abi <| .step (.ptrEq 0 2 3) <| .step (.stackFree 0) (.exit 3)
  let s : MSSAState := { heap := { codeAddrs := [(1,8192)] }, nextAddr := 4096, funcId := 0, expr := body }
  let t ← run ⟨m,128⟩ 12 s
  guard (t.outcome? == some (.exited 1 [] []) && t.stackUsed == 0)
  let overflow ← run ⟨m,8⟩ 12 s
  guard (overflow.outcome? == some (.trapped [] []))

example (p : CapMachProg) : scheduleProg p = scheduleProg p true := rfl
example (p : CapMachProg) : (scheduleProg p false).funcs =
    p.funcs.map fun f => { f with body := Schedule.order f.depRegs {} f.body } := rfl

end MSSASanity
end LambekBackend
