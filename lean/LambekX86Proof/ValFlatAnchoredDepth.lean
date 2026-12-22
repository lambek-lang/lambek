import LambekX86Proof.ValFlatAnchoredWatch
import LambekX86Proof.ValFlatAnchoredLexical

namespace LambekX86Proof.Flat.Stitch
open LambekBackend RegAlloc LambekSpec
open _root_.X86 _root_.X86.User _root_.X86.User.Linux RuntimeWP Ctrl

variable {view : ElfView} {l : FlatLayout} {m : MSSAProg} {r : Run view l m} {pt : Point}
  {h g : RawHeap} {map updated : HeapMap} {fp : Footprint} {v y : V}
  {ss : MSSASlots} {limit sp top low high i n k cost off addr al : Nat} {b : AllocBlock}
  {s t : MSSAState} {op : MSSAInstr} {e : MSSAExpr} {core dst : MSSACore}
  {fn : MSSAFunc} {fr : NativeLower.Frame} {machine' : MSSAMachine} {log : List UInt64}
variable {cursor first ret next : Nat} {p target : U64}
variable {f : FlatFunc} {mem : f ∈ l.funcs} {a d : IntRegs} {bp : U64}
variable {caller entry : IntRegs} {returnAddr : U64}
variable {rs : List NativeReg} {original : IntRegs} {j : Nat} {xs : NativeLower.Code}
  {Q : Post}
variable {abi other : CallABI} {cs : List MSSAFrame} {prev : MSSAFrame}
  {vals : List RawVal} {ws : List U64} {args : List Nat} {regs : MSSAEnv} {z : V}
  {active : MSSAState → Post}

/-- Dynamic information shared by all locations in a function. -/
structure Running (r : Run view l m) (dest : Destination) (fn : MSSAFunc)
    (fr : NativeLower.Frame) (sp : Nat) (caller entry : IntRegs) (target : U64)
    (s : MSSAState) (v : V) : Prop where
  live : s.status = .running
  id : s.funcId = fn.id
  act : Activation r.fp r.x.rsp fr sp caller entry v
  link : Link r dest caller fn.abi target s.heap v
  cover : Coverage ((caller.gpr.get .rsp).toNat+8) s.heap s.stackSlots
  outer : savedCost s.callStack + 8192*(caller.gpr.get .rsp).toNat ≤ 8192*r.x.rsp

def AtDepth (r : Run view l m) (dest : Destination) (s : MSSAState) : Post := fun a v =>
  ∃ (fn : MSSAFunc) (fr : NativeLower.Frame) (f : FlatFunc) (mem : f ∈ l.funcs),
    ∃ bs env labels seed prior sp caller entry target map i rank hops,
      Running r dest fn fr sp caller entry target s v ∧
      Location r fn fr f mem bs env labels seed prior s.expr i rank hops ∧
      Lexical r fn fr f mem bs env labels seed prior s ∧
      AtBody r fn fr sp entry map env seed prior s.expr s a v ∧ a.rip = pc view r.base i

def resumed (s : MSSAState) (prev : MSSAFrame) (cs : List MSSAFrame) (regs : MSSAEnv) : MSSAState :=
  {s with
    funcId := prev.funcId, expr := prev.nextExpr, regs, joins := prev.joins,
    loopTarget := prev.loopTarget, stackSlots := prev.stackSlots, callStack := cs,
    stackUsed := s.stackUsed - rawCallFrameOverhead .w64}

def returnedRegs (a caller : IntRegs) (target : U64) :=
  {a.set .rsp (caller.gpr.get .rsp + 8#64) with rip := target}

/-- A continuation is suspended immediately before delivering the
return values. It gets the private part of its frame back, together
with the actual callee heap and the port values in that heap. -/
def Resume (r : Run view l m) (prev : MSSAFrame) (cs : List MSSAFrame)
    (dest : Destination) : Destination := fun caller abi target h v =>
  ∀ {s : MSSAState} {map regs vals ws z a y}, s.status = .running →
    s.stackUsed = savedCost (prev::cs) →
    RawMachine.bindVals prev.regs prev.retDsts vals = some regs →
    Reached view l m r.base (resumed s prev cs regs) →
    Abi.Words s.heap vals ws →
    Retention ((caller.gpr.get .rsp).toNat+8) h s.heap →
    Preserved r.fp (afterArgs caller abi) r.x.rsp h v s.heap z →
    Abi.Returned r s map caller abi target ws z a y →
    r.block (AtDepth r dest (resumed s prev cs regs)) (returnedRegs a caller target) y

/-- Structural recursion on the suspended MSSA frames. The base case
covers the two startup paths, which have no suspended MSSA frame. -/
def continuation (r : Run view l m) : List MSSAFrame → Destination
  | [] => fun caller abi target h v =>
    Root r caller abi target v ∧ afterArgs caller abi ≤ Abi.endOf caller abi ∧
    PrivateRange h (Abi.endOf caller abi) r.x.rsp
  | prev::cs => Resume r prev cs (continuation r cs)

def activeAt (r : Run view l m) (s : MSSAState) : Post :=
  AtDepth r (continuation r s.callStack) s

end LambekX86Proof.Flat.Stitch
