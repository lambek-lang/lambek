import LambekX86Proof.ValFlatPreserveAccess

/-! Concrete stack accesses at a cut. The postcondition includes the
updated reservation even for an access above the pending page. -/
namespace LambekX86Proof.Flat.Stitch.Run.Fragment
open LambekBackend
open _root_.X86 _root_.X86.User _root_.X86.User.Linux RuntimeWP Alu Ctrl

variable {view : ElfView} {l : FlatLayout} {m : MSSAProg} {r : Run view l m}
  {active : MSSAState → Post} {t : MSSAState} {a : IntRegs} {v : V}
  {cursor i n : Nat} {sp : U64} {src : Gpr}

theorem save {origin : Insn.AddrOrigin} {d : U64}
    (path : Reached view l m r.base t) (trace : TraceRel v t.ioLog)
    (res : Reservation r.fp v r.x.frames r.x.rsp cursor)
    (lo : cursor ≤ sp.toNat) (hi : sp.toNat + 8 ≤ r.x.rsp) (al : sp.toNat % 8 = 0)
    (ins : At view i n
      (.move (.mov .b64 (.mem ⟨.ss,origin,d,.b64⟩ (.reg (.low src))))))
    (code : Code view r.base r.fp v) (ip : a.rip = pc view r.base i)
    (addr : WpEnv.scalarAddr {a with rip := pc view r.base (i+n)} origin d = sp)
    (tail : ∀ z, StackWrite r.fp v z r.x.frames r.x.rsp cursor sp (a.gpr.get src) →
      TraceRel z t.ioLog →
      r.block (r.resume active t) {a with rip := pc view r.base (i+n)} z) :
    r.Fragment active t a v :=
  stack res lo hi al path trace (fun request abort =>
    storeStack_or_fault request abort (ins.fetch code ip r.ready rfl) addr) tail

theorem push (path : Reached view l m r.base t) (trace : TraceRel v t.ioLog)
    (res : Reservation r.fp v r.x.frames r.x.rsp cursor)
    (lo : cursor ≤ sp.toNat) (hi : sp.toNat + 8 ≤ r.x.rsp) (al : sp.toNat % 8 = 0)
    (ins : At view i n (.stack (.push .b64 (.reg (.low src)))))
    (code : Code view r.base r.fp v) (ip : a.rip = pc view r.base i)
    (rsp : a.gpr.get .rsp = sp + 8#64)
    (tail : ∀ z, StackWrite r.fp v z r.x.frames r.x.rsp cursor sp (a.gpr.get src) →
      TraceRel z t.ioLog →
      r.block (r.resume active t) {a.set .rsp sp with rip := pc view r.base (i+n)} z) :
    r.Fragment active t a v :=
  stack res lo hi al path trace (fun request abort =>
    push_or_fault request abort (ins.fetch code ip r.ready rfl) rsp) tail

/-- At the lowest reserved address, success always gives the complete
scratch interval, whether Linux had to extend the stack or not. -/
theorem bottom (path : Reached view l m r.base t) (trace : TraceRel v t.ioLog)
    (res : Reservation r.fp v r.x.frames r.x.rsp sp.toNat)
    (hi : sp.toNat + 8 ≤ r.x.rsp) (al : sp.toNat % 8 = 0)
    (ins : At view i n
      (.move (.mov .b64 (.mem ⟨.ss,.regs (some .rsp) none,-24#64,.b64⟩ (.reg (.low src))))))
    (code : Code view r.base r.fp v) (ip : a.rip = pc view r.base i)
    (offset : sp.toNat + headroom = (a.gpr.get .rsp).toNat)
    (tail : ∀ z, StackWrite r.fp v z r.x.frames r.x.rsp sp.toNat sp (a.gpr.get src) →
      Scratch r.fp z sp.toNat r.x.rsp → TraceRel z t.ioLog →
      r.block (r.resume active t) {a with rip := pc view r.base (i+n)} z) :
    r.Fragment active t a v := by
  refine stack res (Nat.le_refl _) hi al path trace (fun request abort =>
    enterFrame_or_fault request abort (ins.fetch code ip r.ready rfl) offset) ?_
  intro z write log
  exact tail z write (fun j lo => write.reservation.pages.mapped j
    (Nat.le_trans write.accessed lo)) log

/-- A root return to the startup wrapper executes RET, then loads
the first result word and returns to the fixed runtime exit site. -/
theorem sret {x xs ports word} {f wrapper : FlatFunc} {mem : f ∈ l.funcs}
    {mw : wrapper ∈ l.funcs} {g : NativeLower.Frame} {off j : Nat} {saved : U64}
    (path : Reached view l m r.base t) (live : t.status = .running)
    (expr : t.expr = .ret (x :: xs) ports) (root : t.callStack = [])
    (trace : TraceRel v t.ioLog) (head : t.word x = some word)
    (span : AtCode (r.context f mem) i j (NativeLower.retCode .x86_64))
    (code : Code view r.base r.fp v) (ip : a.rip = pc view r.base i)
    (rsp : a.gpr.get .rsp = sp)
    (slot : ReturnSlot r.fp v sp (pc view r.base off))
    (retCode : ReturnCode (r.context wrapper mw) g r.x.rsp off saved)
    (result : WrapperReturn (r.context wrapper mw) g (stackAt r.x.rsp 16) saved off
      {a.set .rsp (sp+8#64) with rip := pc view r.base off} v word) :
    r.Fragment active t a v := by
  obtain ⟨empty,_,_,_,more,_⟩ := path.returnRoot r.safe live expr root
  obtain ⟨_,init,reach⟩ := path.fixed
  obtain ⟨_,eq,sl,_⟩ := span
  cases eq
  have ins := checkFlatX86_at r.valid r.layout mem (sl [] 1 (.fixed ret.2) [] rfl) rfl
  refine Fragment.finish (LinuxAttempt.ofStep (.compute (ins.fetch code ip r.ready rfl)
    fun _ _ _ pl rs => .ret pl rs slot.aligned slot.low rsp slot.held slot.valid
      (.ofBlock (retCode _ _ _ result _ ?_))))
  intro b target up value
  exact returnFromMSSA init reach trace live expr empty root head more target up code value

end LambekX86Proof.Flat.Stitch.Run.Fragment
