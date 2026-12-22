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


variable {b : IntRegs} {jump restores : NativeLower.Code}

theorem Abi.TailReady.jumpTo
    (ready : Abi.TailReady r s ctx pt sp map caller entry a target kind abi vals v b y)
    (enters : Enters r)
    (path : Reached view l m r.base s)
    (old : AtPoint r ctx pt sp entry map (targetRegs kind ++ args) s a v)
    (run : Running r (continuation r s.callStack) ctx.f ctx.fr sp caller entry target s v)
    (empty : s.stackSlots = []) (inside : Inside (.tailCall kind args abi) ctx.f.body)
    (src : s.enter m kind args = some dst)
    (edge : Edge m ⟨dst,s.ioLog,s.mmioLog⟩ s)
    (values : s.values args = some vals) (left : Left caller b d)
    (arch : ctx.arch = .x86_64) (lower : NativeLower.callCode ctx kind true = .ok jump)
    (span : AtCode (r.context f mem) i j jump) (ip : d.rip = pc view r.base i) :
    r.Fragment (activeAt r) s d y := by
  have area := old.current.area
  obtain ⟨sig,_,kindEq,ports,size⟩ := Abi.tail r.valid area.member inside
  obtain ⟨g,member,id,_,_,abiEq,vs,read,bound,form⟩ :=
    enteredABI (c := r.context f mem) (ds := []) (next := .trap) area.member (.inr inside) src
  cases Option.some.inj (read.symm.trans values)
  obtain ⟨user,hit,label,link,low⟩ := flight (r := r) (mem := mem)
    src id member ready.boundary.image ready.boundary.code (left.prepared ready.args.prepared)
  have agree := Agreement.tail (caller := {d with rip := (r.context f mem).pcAt user.start}) left.rsp left.callee
    (fun h => (left.args .r10 (by decide) (by unfold CalleeSaved; decide)).trans
      (ready.args.ptrEq h))
    (Abi.function r.valid area.member).1 sig kindEq ports size
  have moved := run.link.tail agree ready.slot ready.above
  have used := area.used
  rw [empty,show localCost [] = 0 from rfl,Nat.zero_add] at used
  refine LinuxAttempt.ofStep (tailJump arch lower span ready.boundary.code ip link low ?_)
  refine (enters (path.step edge) (fn := g) (map := map) (target := target) ?_).seq
    fun _ _ back => Run.Fragment.again edge back
  obtain ⟨ws,words,packet⟩ := ready.args.data
  rw [form]
  refine ⟨run.live,rfl,rfl,rfl,rfl,used,?_,member,⟨user,hit,label,rfl⟩,?_,?_,?_,
    vals,ws,bound,words,?_⟩
  · change savedCost s.callStack + 8192*(d.gpr.get .rsp).toNat ≤ _
    rw [left.rsp]; exact run.outer
  · change Boundary r s.heap s.nextAddr s.ioLog map (d.gpr.get .rsp).toNat y
    rw [left.rsp]; exact ready.boundary
  · change (d.gpr.get .rsp).toNat%16 = 8
    rw [left.rsp]; exact run.act.aligned
  · rw [abiEq]
    exact moved
  rw [abiEq]
  have send := left.packet sig packet
  rw [← left.rsp] at send
  exact send.preserve (fun _ _ => rfl) (fun _ _ _ h => h)

theorem Abi.TailReady.leave
    (ready : Abi.TailReady r s ctx pt sp map caller entry a target kind abi vals v b y)
    (enters : Enters r)
    (path : Reached view l m r.base s)
    (old : AtPoint r ctx pt sp entry map (targetRegs kind ++ args) s a v)
    (run : Running r (continuation r s.callStack) ctx.f ctx.fr sp caller entry target s v)
    (empty : s.stackSlots = []) (inside : Inside (.tailCall kind args abi) ctx.f.body)
    (src : s.enter m kind args = some dst)
    (edge : Edge m ⟨dst,s.ioLog,s.mmioLog⟩ s)
    (values : s.values args = some vals)
    (site : pt ∈ liveness m.arch ctx.f) (last : pt.terminal = true)
    (plan : sequence ctx.fr false (SW.restoredAt ctx.f.shrinkWrap pt) = .ok restores)
    (arch : ctx.arch = .x86_64) (lower : NativeLower.callCode ctx kind true = .ok jump)
    (span : AtCode (r.context f mem) i j ((restores ++ NativeLower.epilogue .x86_64 ctx.fr) ++ jump))
    (ip : b.rip = pc view r.base i) : r.Fragment (activeAt r) s b y := by
  obtain ⟨_,before,after⟩ := cut span
  have area := old.current.area
  obtain ⟨_,_,_,bounds,_⟩ := Spill.checked r.valid area.member area.plan
  apply Run.Fragment.seq (P := r.Fragment (activeAt r) s) _ (fun _ _ h => h)
  refine ready.act.leave ready.boundary.code area.topLow area.member site last bounds.saves
    ready.saved ready.args.preserve (by rw [ready.args.rsp]; exact old.rsp) plan before ip ?_
  exact fun d rip left => .done (ready.jumpTo enters path old run empty inside src edge values
    left arch lower after rip)

end LambekX86Proof.Flat.Stitch
