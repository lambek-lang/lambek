import LambekX86Proof.ValFlatAnchoredDepth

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

theorem Reached.pop (path : Reached view l m r.base s) (live : s.status = .running)
    (expr : s.expr = .ret args abi) (stack : s.callStack = prev::cs)
    (values : s.values args = some vals) :
    s.stackSlots = [] ∧ ∃ regs, RawMachine.bindVals prev.regs prev.retDsts vals = some regs ∧
      Edge m (resumed s prev cs regs) s := by
  obtain ⟨_,_,resume,edge⟩ := path.control r.safe live (by simp [expr])
  simp only [MSSACore.control,expr,MSSACore.resume,stack,values,bind,pure,
    Option.bind_eq_some_iff,Option.some.injEq,Option.bind_some] at resume
  obtain ⟨_,guarded,_,bound,rfl⟩ := resume
  exact ⟨by simpa [guard] using guarded,_,bound,edge⟩

theorem Abi.Returned.pop (done : Abi.Returned r s map caller abi target ws v a y)
    (span : AtCode (r.context f mem) i j [.x .ret]) (ip : a.rip = pc view r.base i)
    (k : r.block (r.resume active s) (returnedRegs a caller target) y) :
    r.Fragment active s a y := by
  obtain ⟨_,eq,sl,_⟩ := span
  cases eq
  have ins := checkFlatX86_at r.valid r.layout mem (sl [] 1 (.fixed RuntimeWP.ret.2) [] rfl) rfl
  have slot := done.slot
  exact LinuxAttempt.ofStep (.compute (ins.fetch done.boundary.code ip r.ready rfl)
    fun _ _ _ pl rs => .ret pl rs slot.aligned slot.low done.stack slot.held slot.valid k)

theorem Link.finish (link : Link r (continuation r s.callStack) caller fn.abi target s.heap v)
    (path : Reached view l m r.base s) (live : s.status = .running)
    (used : s.stackUsed = localCost s.stackSlots + savedCost s.callStack)
    (expr : s.expr = .ret args fn.abi)
    (values : s.values args = some vals) (words : Abi.Words s.heap vals ws)
    (back : Abi.Returned r s map caller fn.abi target ws v a y)
    (span : AtCode (r.context f mem) i j [.x .ret]) (ip : a.rip = pc view r.base i) :
    r.Fragment (activeAt r) s a y := by
  obtain ⟨old,initial,heap,base,wake,same,keep,last⟩ := link.saved
  have done := same.returned back
  cases stack : s.callStack with
  | nil =>
    rw [stack,continuation] at wake
    obtain ⟨root,lo,priv⟩ := wake
    have root' := root.preserve (last.interval lo (Nat.le_refl _) priv)
    exact (root'.returning live stack expr values words done span ip).fragment path
  | cons prev cs =>
    rw [stack,continuation] at wake
    obtain ⟨empty,regs,bound,edge⟩ := path.pop live expr stack values
    rw [stack,empty,show localCost [] = 0 from rfl,Nat.zero_add] at used
    refine done.pop span ip ?_
    exact (wake live used bound (path.step edge) words keep last done).seq fun _ _ back =>
      Run.Fragment.again edge back

variable {bs : List NativeBlock} {env : RegAlloc.Env} {labels : NativeLower.Scope}
  {seed : Live.Seed} {prior : List Nat} {rank hops : Nat}

theorem Running.unwind (run : Running r (continuation r s.callStack) fn fr sp caller entry target s v)
    (path : Reached view l m r.base s) (expr : s.expr = .ret args abi)
    (loc : Location r fn fr f mem bs env labels seed prior (.ret args abi) i rank hops)
    (old : AtBody r fn fr sp entry map env seed prior (.ret args abi) s a v)
    (ip : a.rip = pc view r.base i) : r.Fragment (activeAt r) s a v := by
  obtain ⟨rfl,_⟩ := scalarReturn r.valid old.current.area.member loc.inside
  refine loc.ret path run.live expr old ip run.act run.link.buffer run.link.results run.cover
    run.link.slot ?_
  intro _ _ _ _ _ _ values words back span here
  exact run.link.finish path run.live old.current.area.used expr values words back span here

end LambekX86Proof.Flat.Stitch
