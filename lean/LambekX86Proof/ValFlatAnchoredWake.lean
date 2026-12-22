import LambekX86Proof.ValFlatAnchoredPlacement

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


def parked (s : MSSAState) (ds : List Nat) (e : MSSAExpr) : MSSAFrame :=
  ⟨s.funcId,s.regs,s.joins,s.loopTarget,s.stackSlots,ds,e⟩

abbrev awaken (s : MSSAState) (ds : List Nat) (e : MSSAExpr) (t : MSSAState) (regs : MSSAEnv) :=
  resumed t (parked s ds e) s.callStack regs

theorem Placement.wake (place : Placement fr sp start stop limit child abi)
    (layout : Spill.Stage fn fr (requirements m fn) start low stop limit)
    (run : Running r (continuation r s.callStack) fn fr sp caller entry target s v)
    (old : FrameAt r fn fr sp entry map rs pt.liveIn s a v)
    (site : pt ∈ liveness m.arch fn) (cross : pt.cross = true)
    (path : Reached view l m r.base s)
    (send : Above r.fp v base (sp+min start fr.hidden)) (cs : PreservesCallee a child)
    (live : t.status = .running) (used : t.stackUsed = savedCost (parked s pt.defs e::s.callStack))
    (bound : RawMachine.bindVals s.regs pt.defs vals = some regs)
    (back : Reached view l m r.base (awaken s pt.defs e t regs))
    (retain : Retention ((child.gpr.get .rsp).toNat+8) s.heap t.heap)
    (keep : Preserved r.fp (afterArgs child abi) r.x.rsp s.heap base t.heap z)
    (done : Abi.Returned r t updated child abi returnAddr ws z d y) :
    Running r (continuation r s.callStack) fn fr sp caller entry target
      (awaken s pt.defs e t regs) y ∧
    FrameAt r fn fr sp entry updated rs pt.through (awaken s pt.defs e t regs)
      (returnedRegs d child returnAddr) y := by
  obtain ⟨across,post⟩ := place.frames layout run old.current send keep done
  have hi := run.act.geom.hi
  have upper := run.act.bound
  have addr := place.rsp
  have cover := retain.coverage run.cover done.boundary.coverage
  have cur : Current r fn fr sp updated (awaken s pt.defs e t regs) y := by
    refine Boundary.activate done.boundary old.current.area.member old.current.area.plan
      run.act.geom upper (by omega) (by omega) cover
      (retain.locals (Nat.le_of_eq addr) old.current.area.locals) ?_ run.outer
    change t.stackUsed - rawCallFrameOverhead .w64 = localCost s.stackSlots + savedCost s.callStack
    rw [used]
    simp only [savedCost,List.map_cons,List.sum_cons,parked]
    omega
  refine ⟨⟨live,run.id,run.act.preserve (post.interval (Nat.le_refl _) (by omega)
    ((run.gap old.current).sub (Nat.le_refl _) (by omega))),run.link.move (post.raise hi),
    cover,run.outer⟩,old.crossing path back cur site cross bound retain.bits
      (cs.trans (done.preserve.trans afterPop)) ?_ layout.spill across⟩
  change (child.gpr.get .rsp + 8#64).toNat = sp
  have := cur.area.topLow
  rw [Bits.toNat,BitVec.toNat_add,Nat.mod_eq_of_lt]
  · exact addr
  change (child.gpr.get .rsp).toNat+8 < 2^64
  omega

end LambekX86Proof.Flat.Stitch
