import LambekX86Proof.ValFlatPreserveTransfers

/-! Recover the caller's saved words after the startup CALL. The callee
can rely on the interval from the new return slot to the process stack
top, even if CALL itself had to be retried. -/
namespace LambekX86Proof.Flat.Stitch
open LambekBackend
open _root_.X86 _root_.X86.User _root_.X86.User.Linux RuntimeWP Alu Ctrl

variable {c : Context} {first top off : Nat} {sp ret saved : U64}
  {a b : IntRegs} {v y z : V} {fn : MSSAFunc} {g : NativeLower.Frame}

theorem CallResult.write {cursor : Nat} (regs : IntRegs) (done : CallResult c first top y sp ret z)
    (res : Reservation c.fp y first top cursor) (lo : cursor ≤ sp.toNat)
    (hi : sp.toNat + 8 ≤ top) :
    StackWrite c.fp y z first top cursor sp ret := by
  have request := res.probe lo hi done.slot.aligned
  have stored : Stored c.fp y first top sp ret regs regs z := by
    obtain ⟨mid,path,eq⟩ := done.written
    exact ⟨mid,path,rfl,eq,fun j le => done.stack.mapped j
      (Nat.le_trans done.above le),done.slot.held⟩
  exact (res.write request lo stored).2

structure WrapperFrame (c : Context) (first top off : Nat) (sp saved : U64) (v : V) : Prop where
  reservation : Reservation c.fp v first top sp.toNat
  room : Scratch c.fp v sp.toNat top
  code : Code c.view c.base c.fp v
  ready : HeapReady v
  spare : Spare c.fp v
  call : ReturnSlot c.fp v sp (c.pcAt off)
  savedBP : PointsTo v.kernel.space c.fp v.mem .read (stackAt top 16).toNat saved.toBytes
  ret : ReturnSlot c.fp v (stackAt top 16 + 8#64) (c.pcAt 63)

theorem Body.wrapperLink (start : NativeLower.startup .x86_64 fn c.fn.native.id = .ok c.fn.native) :
    linked c.fn.native = true := by
  have valid := (Bool.and_eq_true_iff.mp
    ((checkFlatX86_checked c.valid c.placed).2.2 _ c.member)).1
  obtain ⟨_,_,_,layout⟩ := startupBody start valid
  simp only [frameOK,Bool.and_eq_true,Bool.or_eq_true] at valid
  rcases valid.2 with hit|bad
  · exact hit
  simp [layout,calls,NativeLower.intel] at bad

theorem Body.wrapperBase (entry : MainEntry c.view c.layout c.base first top c.launch c.fp a v)
    (here : Body c first top a v b y)
    (small : stackNeed c.fn.native ≤ pageBytes)
    (link : linked c.fn.native = true) :
    b.gpr.get .rbp = stackAt top 16 ∧ (b.gpr.get .rsp).toNat ≤ (stackAt top 16).toNat := by
  have stack := here.2.2.2.1
  have size := stack.before
  have low := stack.above
  have high : pageBytes ≤ top := by unfold pageBytes at *; omega
  have room := entry.2.2.1
  have bytes := Nat.le_trans small high
  have := stack.low
  unfold taskSize pageBytes at this
  simp only [stackNeed,link,↓reduceIte] at bytes
  rw [here.1]
  simp only [entered,entryFrame,link,↓reduceIte,Table.get_set',reduceCtorEq]
  obtain ⟨aligned,power,mult⟩ := checkedAlignment c
  obtain ⟨_,pad,_,eq⟩ :=
    reserved_bounds (g := entryFrame c.fn.native) (bp := stackAt top 16)
      (by rw [stack.addr]; change c.fn.native.frame.bytes ≤ _; omega) (by rw [stack.addr]; have := stack.aligned; omega)
      aligned power mult (by change c.fn.native.frame.align < _; omega)
  simp only [entryFrame,link] at eq
  exact ⟨trivial,by omega⟩

theorem Body.wrapperFrame (entry : MainEntry c.view c.layout c.base first top c.launch c.fp a v)
    (here : Body c first top a v b y)
    (start : NativeLower.startup .x86_64 fn c.fn.native.id = .ok c.fn.native)
    (small : stackNeed c.fn.native ≤ pageBytes)
    (offset : sp.toNat + 8 = (b.gpr.get .rsp).toNat)
    (done : CallResult c first top y sp (c.pcAt off) z) :
    WrapperFrame c first top off sp (a.gpr.get .rbp) z := by
  have stack := here.2.2.2.1
  have link := Body.wrapperLink (c := c) start
  have bound := (here.wrapperBase entry small link).2
  have below : sp.toNat + 8 ≤ (stackAt top 16).toNat := by rw [offset]; exact bound
  have ret := here.2.2.2.2.2.2.1
  have write := done.write b (here.reserve entry small)
    (by unfold headroom; omega) (by rw [stack.addr] at below; omega)
  refine ⟨Reservation.mapped done.stack done.above,
    fun j le => done.stack.mapped j (Nat.le_trans done.above le),
    done.code,write.ready stack.heap,write.spare stack.spare,done.slot,
    write.above below (here.2.2.1 link),?_⟩
  rw [stack.up 8 (by decide)]
  apply write.ret ret
  rw [stack.addr] at below ⊢
  omega

end LambekX86Proof.Flat.Stitch
