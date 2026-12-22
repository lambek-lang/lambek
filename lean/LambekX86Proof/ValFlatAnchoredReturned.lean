import LambekX86Proof.ValFlatAnchoredDirectResult

namespace LambekX86Proof.Flat.Stitch.Abi
open LambekBackend RegAlloc LambekSpec
open _root_.X86 _root_.X86.User _root_.X86.User.Linux RuntimeWP

variable {view : ElfView} {m : MSSAProg} {fn : MSSAFunc} {abi : CallABI} {cc : CallConv}
  {ss : List CallSlot} {ps rs : List VClass} {gs vs : List NativeReg} {limit off : Nat}
open Ctrl
variable {l : FlatLayout} {r : Run view l m} {state : MSSAState}
  {f : FlatFunc} {mem : f ∈ l.funcs} {i j cursor lo hi base n x : Nat}
  {a b : IntRegs} {v y : V} {src : X86Reg} {word : U64} {Q : Post}
  {c : NativeLower.Ctx} {addr : NativeLower.Base} {code : NativeLower.Code}
  {fp : Footprint} {first top : Nat}
variable {h : RawHeap} {vals : List RawVal} {ws : List U64} {s : CallSlot} {w : U64}
  {core : MSSACore} {start low stop : Nat} {d : X86Reg} {z : V} {u : IntRegs}
variable {pre post mid : NativeLower.Code} {ms : Mem.Moves}
  {p q : X86Reg} {j' : Nat}

variable {xs ds : List Nat} {sp : Nat} {val : RawVal} {loc : AllocLoc}
open NativeLower
variable {before after : Array NativeLower.Code} {moves : Mem.Moves}
variable {ts : List CallSlot} {initial : RegEnv} {ptr : U64}
variable {out : SretBatch} {pos endp : Nat}
variable {caller entry : IntRegs} {map : HeapMap} {ret len : Nat}
  {scope : NativeLower.Scope} {pt : Point} {fr : NativeLower.Frame}

variable {target : U64}

structure Returned (r : Run view l m) (state : MSSAState) (map : HeapMap)
    (caller : IntRegs) (abi : CallABI) (target : U64) (ws : List U64)
    (v : V) (b : IntRegs) (y : V) : Prop where
  boundary : Boundary r state.heap state.nextAddr state.ioLog map (caller.gpr.get .rsp).toNat y
  stack : b.gpr.get .rsp = caller.gpr.get .rsp
  preserve : PreservesCallee caller b
  slot : ReturnSlot r.fp y (caller.gpr.get .rsp) target
  packet : Packet r.fp y b (startOf caller abi) abi.rets ws
  link : Interval r.fp v y ((caller.gpr.get .rsp).toNat+8) (startOf caller abi)
  outer : Above r.fp v y (endOf caller abi)

theorem Signature.retSlots (sig : Signature abi) : Slots (resultSize abi) abi.rets := by
  rcases sig.result with ⟨eq,_,slots⟩|⟨eq,_,slots⟩|⟨eq,_,slots,_⟩ <;>
    simpa only [resultSize,eq] using slots

theorem SentBack.leave (sent : SentBack r c sp caller a b v y ws)
    (cur : AtPoint r c pt sp entry map xs state a v)
    (act : Activation r.fp r.x.rsp c.fr sp caller entry v)
    (buf : Buffer r.x.rsp caller c.f.abi)
    (priv : PrivateRange state.heap ((caller.gpr.get .rsp).toNat+8) (endOf caller c.f.abi))
    (cover : Coverage ((caller.gpr.get .rsp).toNat+8) state.heap [])
    (slot : ReturnSlot r.fp v (caller.gpr.get .rsp) target)
    (site : pt ∈ liveness m.arch c.f) (last : pt.terminal = true)
    (plan : sequence c.fr false (SW.restoredAt c.f.shrinkWrap pt) = .ok code)
    (span : AtCode (r.context f mem) i j (code ++ NativeLower.epilogue .x86_64 c.fr))
    (ip : b.rip = pc view r.base i)
    (k : ∀ u, u.rip = pc view r.base j →
      Returned r state map caller c.f.abi target ws v u y → r.block Q u y) :
    r.block Q b y := by
  obtain ⟨start,low,stop,lo,layout,above,mapped,writes⟩ := sent.writes
  have frame := act.geom.hi
  have lower := buf.lower
  have res := cur.current.ambient.reservation
  have near := res.word cur.current.guard (by omega) slot
  have boundary := cur.current.boundary near act.bound cover
  have finished := boundary.store writes res mapped buf.upper (by
    intro i b live stack j left right
    rcases cover _ _ live stack with beyond|⟨_,_,bad⟩
    · exact .inr ((priv i b live stack j left right).resolve_left (Nat.not_lt_of_le (Nat.le_trans beyond left)))
    contradiction)
  have link := act.preserve (fun lo hi => sent.link lo (by omega))
  have ret : ReturnSlot r.fp y (caller.gpr.get .rsp) target :=
    {slot with held := sent.link frame (by rw [toBytes8]; omega) slot.held}
  have order := layout.bank.le
  have saved := savedBelow cur.saved layout.saves (fun h => writes.keepBelow (by omega))
  have member := cur.current.area.member
  refine link.leave finished.code finished.topLow member site last layout.saves saved sent.preserve
    (by rw [sent.stack]; exact cur.rsp) plan span ip ?_
  intro u rip left
  refine k _ rip ⟨finished,left.rsp,left.callee,ret,?_,fun h => sent.link (by omega),writes.above⟩
  refine sent.packet.preserve ?_ (fun _ _ _ h => h)
  intro x hit
  obtain ⟨usable,_,free⟩ := ((function r.valid member).1.retSlots.reg hit).free
  exact left.args _ (by have := usable.1; cases x <;> first | contradiction | decide) free

end LambekX86Proof.Flat.Stitch.Abi
