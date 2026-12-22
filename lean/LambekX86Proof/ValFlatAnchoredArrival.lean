import LambekX86Proof.ValFlatAnchoredInvokeSite
import LambekX86Proof.ValFlatAnchoredCall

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


structure Arrival (r : Run view l m) (fn : MSSAFunc) (map : HeapMap)
    (target : U64) (t : MSSAState) (a : IntRegs) (v : V) : Prop where
  live : t.status = .running
  id : t.funcId = fn.id
  expr : t.expr = fn.body
  stack : t.stackSlots = []
  back : t.loopTarget = none
  used : t.stackUsed = savedCost t.callStack
  outer : savedCost t.callStack + 8192*(a.gpr.get .rsp).toNat ≤ 8192*r.x.rsp
  member : fn ∈ m.funcs
  address : ∃ f ∈ l.funcs, f.native.id = fn.id ∧ a.rip = pc view r.base f.start
  boundary : Boundary r t.heap t.nextAddr t.ioLog map (a.gpr.get .rsp).toNat v
  aligned : (a.gpr.get .rsp).toNat%16 = 8
  link : Link r (continuation r t.callStack) a fn.abi target t.heap v
  args : ∃ vals ws, RawMachine.bindVals .empty (fn.params.map Prod.fst) vals = some t.regs ∧
    Abi.Words t.heap vals ws ∧ Abi.Packet r.fp v a ((a.gpr.get .rsp).toNat+8) fn.abi.args ws

def Enters (r : Run view l m) :=
  ∀ {fn map target s a v}, Reached view l m r.base s → Arrival r fn map target s a v →
    r.block (activeAt r s) a v

theorem flight (src : core.enter m kind args = some dst)
    (id : calleeFn.id = dst.funcId) (member : calleeFn ∈ m.funcs)
    (image : AddressRel view r.base (Statics.image m l) core.heap)
    (code : Code view r.base r.fp v)
    (prepared : Prepared core a kind) :
    ∃ user ∈ l.funcs, user.native.id = calleeFn.id ∧
      Internal (r.context f mem) a user.start kind ∧
      (pc view r.base user.start).toNat < 2^47 := by
  let c := r.context f mem
  have linked := functionTarget c (img := Statics.image m l) code member rfl
  rw [id] at linked
  obtain ⟨off,hit,link⟩ := internal_target (c := c) image
    (fun _ h => h.symm ▸ linked.placed) src prepared
  have low := linked.low off hit
  change (dst.funcId,off) ∈ textOffsets m l at hit
  obtain ⟨user,mem,eq⟩ := List.mem_map.mp hit
  obtain ⟨same,rfl⟩ := Prod.mk.inj eq
  exact ⟨user,List.mem_of_mem_take mem,same.trans id.symm,link,low⟩

theorem Left.prepared (left : Left caller a d) (ready : Prepared core a kind) :
    Prepared core d kind := by
  have eq := left.args .r11 (by decide) (by unfold CalleeSaved; decide)
  cases kind with
  | direct => trivial
  | extern => contradiction
  | indirect => exact fun _ h => eq.trans (ready _ h)
  | closure => exact fun _ _ h load => eq.trans (ready _ _ h load)

theorem Left.packet (left : Left caller a d) (sig : Abi.Signature abi)
    (pkt : Abi.Packet fp v a sp abi.args ws) : Abi.Packet fp v d sp abi.args ws := by
  refine pkt.preserve ?_ (fun _ _ _ h => h)
  intro x hit
  obtain ⟨usable,_,free⟩ := (sig.args.reg hit).free
  exact left.args _ (mt (Alu.reg_inj (y := .rsp)).mp usable.1) free

end LambekX86Proof.Flat.Stitch
