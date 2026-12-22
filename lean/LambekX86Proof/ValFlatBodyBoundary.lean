import LambekX86Proof.ValFlatBodyEntry

/-! Regression for the wrapper invariant. The saved return slot and
return continuation alone cannot constrain the hidden result pointer. -/
namespace LambekX86Proof.Flat.Stitch.Run
open LambekBackend
open _root_.X86 _root_.X86.User _root_.X86.User.Linux RuntimeWP Ctrl

variable {view : ElfView} {l : FlatLayout} {m : MSSAProg} {r : Run view l m}
  {t : MSSAState} {u : IntRegs} {z : V}

/-- Even at the very same virtual state, an out-of-range R10 satisfies
the original indirect cut. Changing the existential offset changes no
other register and leaves the entire memory untouched. -/
theorem Indirect.replace_high (entry : r.Indirect t u z) (p : U64) (high : 2^47 ≤ p.toNat) :
    r.Indirect t (u.set .r10 p) z := by
  obtain ⟨fn,f,mem,user,g,off,sp,saved,main,dst,id,start,size,abi,rets,
    ip,rsp,bp,up,_,trace,frame,_⟩ := entry
  let base := reserved g (stackAt r.x.rsp 16)
  let other := {g with result := (p - base).toNat}
  have ptr : resultPtr other (stackAt r.x.rsp 16) = p := by
    change base + BitVec.ofInt 64 (Int.ofNat (p - base).toNat) = p
    rw [Int.ofNat_eq_natCast,BitVec.ofInt_natCast,BitVec.ofNat_toNat,BitVec.setWidth_eq,
      BitVec.add_comm,BitVec.sub_add_cancel]
  refine ⟨fn,f,mem,user,other,off,sp,saved,main,dst,id,start,size,abi,rets,
    ip,rsp,bp,up,ptr.symm,trace,frame,?_⟩
  intro a v word done
  have low := done.low
  rw [ptr] at low
  exact (Nat.not_lt.mpr high low).elim

end LambekX86Proof.Flat.Stitch.Run
