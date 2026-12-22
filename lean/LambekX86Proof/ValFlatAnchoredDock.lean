import LambekX86Proof.ValFlatAnchoredArrival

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
variable {calleeFn : MSSAFunc} {kind : MCallTarget} {ctx : NativeLower.Ctx}
  {ds : List Nat} {scope : NativeLower.Scope} {dest : Nat}
  {bs : List NativeBlock} {env : RegAlloc.Env} {labels : NativeLower.Scope}
  {seed : Live.Seed} {prior : List Nat} {rank hops : Nat}



/-- Both launch ABIs and all internal calls meet after the frame prologue,
before the binder at allocation site zero. -/
structure Dock (r : Run view l m) (fn : MSSAFunc) (f : FlatFunc) (mem : f ∈ l.funcs)
    (map : HeapMap) (target : U64) (s : MSSAState) (a : IntRegs) (v : V)
    (bp : U64) (d : IntRegs) (y : V) : Prop where
  live : s.status = .running
  id : s.funcId = fn.id
  expr : s.expr = fn.body
  stack : s.stackSlots = []
  back : s.loopTarget = none
  used : s.stackUsed = savedCost s.callStack
  outer : savedCost s.callStack + 8192*(a.gpr.get .rsp).toNat ≤ 8192*r.x.rsp
  member : fn ∈ m.funcs
  name : f.native.id = fn.id
  origin : r.Origin a v
  prologue : Prologue (r.context f mem) a v bp d y
  anchor : Anchored (r.context f mem) d
  boundary : Boundary r s.heap s.nextAddr s.ioLog map (a.gpr.get .rsp).toNat y
  link : Link r (continuation r s.callStack) a fn.abi target s.heap y
  args : ∃ vals ws, RawMachine.bindVals .empty (fn.params.map Prod.fst) vals = some s.regs ∧
    Abi.Words s.heap vals ws ∧ Abi.Packet r.fp y d ((a.gpr.get .rsp).toNat+8) fn.abi.args ws

def Starts (r : Run view l m) :=
  ∀ {fn f mem map target s a v bp d y}, Reached view l m r.base s →
    Dock r fn f mem map target s a v bp d y → r.block (activeAt r s) d y

theorem Starts.enters (start : Starts r) : Enters r := by
  intro fn map target s a v path arr
  obtain ⟨f,mem,id,rip⟩ := arr.address
  have before := arr.boundary
  have space := before.room arr.aligned
  refine (LinuxBlock.ofBlock (runAnchoredPrologue (r.context f mem) space before.ambient.reservation.pages.apart
    before.guard before.code rip)).seq ?_
  rintro d y ⟨guarded,anchor,bp,step⟩
  obtain ⟨boundary,_,above⟩ := before.prologue guarded step
  obtain ⟨vals,ws,bind,words,packet⟩ := arr.args
  refine start path (fn := fn) (f := f) (mem := mem) (map := map) (a := a)
    (v := v) (bp := bp) (target := target)
    ⟨arr.live,arr.id,arr.expr,arr.stack,arr.back,arr.used,arr.outer,arr.member,id,
      before.origin,step,anchor,boundary,arr.link.above above,vals,ws,bind,words,?_⟩
  refine packet.preserve ?_ (fun _ _ _ h => above (by omega) h)
  intro x hit
  have sig := (Abi.function r.valid arr.member).1
  obtain ⟨usable,no,_⟩ := (sig.args.reg hit).free
  have sp : reg x ≠ .rsp := mt (Alu.reg_inj (y := .rsp)).mp usable.1
  have bp : reg x ≠ .rbp := mt (Alu.reg_inj (y := .rbp)).mp no
  rw [step.regs]
  unfold entered
  split <;> simp only [Table.get_set',ite_eq_right sp,ite_eq_right bp]

end LambekX86Proof.Flat.Stitch
