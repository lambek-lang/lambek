import LambekX86Proof.ValFlatAnchoredDock
import LambekX86Proof.ValFlatAnchoredReceipt
import LambekX86Proof.ValFlatAnchoredClosedInput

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

variable {child : IntRegs} {start stop : Nat} {base : V}


open NativeLower Listing
variable {saves recv : NativeLower.Code}

theorem Dock.run (dock : Dock r fn f mem map target s a v bp d y)
    (plan : frame m.arch fn (requirements m fn) = .ok fr)
    (spec : f.native.frame = fr.spec) (link : linked f.native = fr.link) :
    let sp := (d.gpr.get .rsp).toNat
    Running r (continuation r s.callStack) fn fr sp a (a.set .rbp (d.gpr.get .rbp)) target s y ∧
    Current r fn fr sp map s y := by
  have act := dock.prologue.activation spec link dock.origin dock.boundary.guard
  have cover : Coverage ((a.gpr.get .rsp).toNat+8) s.heap s.stackSlots := by
    rw [dock.stack]; exact dock.boundary.coverage
  refine ⟨⟨dock.live,dock.id,act,dock.link,cover,dock.outer⟩,
    dock.boundary.activate dock.member plan act.geom act.bound (Nat.le_refl _)
      (by have := act.geom.hi; omega) cover ?_ ?_ dock.outer⟩
  · rw [dock.stack]; exact .nil
  rw [dock.stack,show localCost [] = 0 from rfl,Nat.zero_add,dock.used]

theorem Dock.bind (dock : Dock r fn f mem map target s a v bp d y)
    (run : Running r (continuation r s.callStack) ctx.f ctx.fr sp a entry target s z)
    (frame : AtPoint r ctx (Shrink.binder m.arch ctx.f) sp entry map
      (Shrink.binder m.arch ctx.f).through s original z)
    (eq : original.gpr = d.gpr) (bpEq : original.gpr.get .rbp = entry.gpr.get .rbp)
    (above : Above r.fp y z (sp+ctx.fr.spec.bytes))
    (ok : ContextOK m fn ctx.fr ctx)
    (lower : NativeLower.receive ctx (fn.params.map Prod.fst) fn.abi.args .incoming = .ok recv) :
    Abi.Setup r f s original z recv fun b w =>
      AtPoint r ctx (Shrink.binder m.arch ctx.f) sp entry map
        (Shrink.binder m.arch ctx.f).liveOut s b w ∧
      Above r.fp z w (sp+ctx.fr.spec.bytes) := by
  cases ok.func
  have cur := frame.current
  obtain ⟨sig,len⟩ := Abi.function r.valid dock.member
  obtain ⟨_,low,stop,bounds,_⟩ := Spill.checked r.valid dock.member cur.area.plan
  have hi := run.act.geom.hi
  have sources : Abi.Incoming original .incoming (sp+low) (sp+stop)
      ((a.gpr.get .rsp).toNat+8) ctx.f.abi.args := by
    intro n hit
    obtain ⟨pad,le⟩ := sig.args.stack hit
    have on := Abi.incomingLink cur.area.plan (checkFlatX86_iff.mp r.valid).1 (by omega)
    have room := run.link.room
    unfold afterArgs at room
    have := cur.area.topLow
    have := bounds.hi
    have := run.act.aligned
    exact ⟨.inr rfl,run.act.incoming on bpEq,by omega,by omega,.inr (by omega)⟩
  obtain ⟨vals,ws,bind,words,data⟩ := dock.args
  have packet := data.preserve (b := original) (y := z) (fun _ _ => by rw [eq])
    (fun _ _ _ h => above (by omega) h)
  exact Abi.receipt frame (Shrink.binder_mem ..) ok.arch ok.homes bounds
    (Defs.initial r.valid dock.member).1 (by rw [len,Shrink.binder,List.length_map])
    sig.args sources packet lower bind words

end LambekX86Proof.Flat.Stitch
