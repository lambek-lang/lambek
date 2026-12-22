import LambekX86Proof.ValFlatAnchoredReceipt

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

def Following (r : Run view l m) (f : FlatFunc) (mem : f ∈ l.funcs)
    (ctx : Ctx) (pt : Point) (sp : Nat) (caller entry : IntRegs) (target : U64)
    (s : MSSAState) (e : MSSAExpr) (i : Nat) (xs : NativeLower.Code) :=
  Linear xs → ∃ j, AtCode (r.context f mem) i j xs ∧
    ∀ (t : MSSAState) (regs : MSSAEnv) map b y,
      Running r (continuation r s.callStack) ctx.f ctx.fr sp caller entry target
        (awaken s pt.defs e t regs) y →
      AtPoint r ctx pt sp entry map pt.liveOut (awaken s pt.defs e t regs) b y →
      b.rip = pc view r.base j →
      AtDepth r (continuation r s.callStack) (awaken s pt.defs e t regs) b y

theorem Placement.resume (place : Placement ctx.fr sp start stop limit child abi)
    (layout : Abi.StageFor m ctx start low stop limit)
    (run : Running r (continuation r s.callStack) ctx.f ctx.fr sp caller entry target s v)
    (old : AtPoint r ctx pt sp entry map pt.liveIn s a v)
    (site : pt ∈ liveness m.arch ctx.f) (cross : pt.cross = true)
    (path : Reached view l m r.base s)
    (send : Above r.fp v base (sp+min start ctx.fr.hidden)) (cs : PreservesCallee a child)
    (arch : ctx.arch = .x86_64) (home : ctx.h = homes ctx.f)
    (defs : Defs.Bound ctx.f pt.defs []) (sig : Abi.Signature abi)
    (len : abi.rets.length = pt.defs.length)
    (lower : receive ctx pt.defs (abi.rets.map (adjust (Abi.offsetOf ctx.fr abi))) .sp = .ok xs)
    (later : Following r f mem ctx pt sp caller entry target s e i xs) :
    Resume r (parked s pt.defs e) s.callStack (continuation r s.callStack) child abi
      (pc view r.base i) s.heap base := by
  intro t updated regs vals ws z d y live used bound back words retain keep done
  obtain ⟨running,frame⟩ := place.wake layout run old site cross path send cs live used
    bound back retain keep done
  have cur := frame.current
  obtain ⟨slots,incoming,data⟩ := Abi.adjusted place layout sig cur.aligned
    (Nat.le_trans (Nat.add_le_add_left layout.full.hi _) (Nat.le_trans cur.area.hi cur.area.topLow))
    done.packet frame.rsp
  obtain ⟨linear,wp⟩ := Abi.receipt (f := f) frame site arch home layout.spill defs
    (by rw [List.length_map,len]) slots incoming data lower bound words
  obtain ⟨j,span,next⟩ := later linear
  refine wp back span rfl ?_
  intro b y rip after
  exact .done (next t regs _ b y (running.above after.2) after.1 rip)

end LambekX86Proof.Flat.Stitch
