import LambekX86Proof.ValFlatAnchoredRoot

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

theorem WrapperPlan.area (plan : WrapperPlan fn fr) (pos : 8 ≤ fn.abi.sretBytes) :
    fr.result % 8 = 0 ∧ fr.result + fn.abi.sretBytes ≤ fr.spec.bytes := by
  let req : NativeLower.Needs := {results := fn.abi.sretBytes,resultAlign := NativeLower.slotAlignment .x86_64 fn.abi.rets, calls := true}
  let empty := {fn with shrinkWrap := {}, spillLayout := [], alloc := []}
  have layout : NativeLower.frame .x86_64 empty req = .ok fr := plan
  have words : Spill.Words empty.spillLayout := fun _ h => nomatch h
  obtain ⟨_,_,_,_,good⟩ := Spill.layout words ⟨rfl,Spill.slots _⟩ layout
  have room := good.room (by change 0 < max fn.abi.sretBytes 0; omega)
  change fr.stage + max fn.abi.sretBytes 0 ≤ _ at room
  have := good.full.hi
  rw [good.same]
  exact ⟨good.aligned,by omega⟩

theorem Run.Main.noStack (main : r.Main fn t) (kind : fn.abi.returnABI ≠ .bare) :
    fn.abi.stackBytes = 0 := by
  have abi := (checkAlloc_respects_abi (checkFlatX86_alloc r.valid)
    (List.mem_of_find?_eq_some main.found)).1
  simp only [V4.respectsABI,Bool.and_eq_true,beq_iff_eq] at abi
  rw [abi.1.1.1.2,main.params,List.map_nil,(checkFlatX86_iff.mp r.valid).1] at kind ⊢
  cases cc : fn.cc with
  | bare => exact (kind (by rw [cc]; rfl)).elim
  | fast | sysv => simp [callABI]; try rfl

theorem WrapperPlan.bounds (plan : WrapperPlan fn fr)
    (link : linked f.native = true)
    (spec : f.native.frame = fr.spec)
    (roomAtStart : v.kernel.stack.low * pageBytes + 16 ≤ r.x.rsp)
    (pos : 8 ≤ fn.abi.sretBytes)
    (entry : Start.LoadedStack view r.base r.x.frames r.fp v r.x.rsp r.launch)
    (hit : f ∈ l.funcs)
    (spEq : p + 8#64 = reserved fr (stackAt r.x.rsp 16)) (bound : p.toNat+8 ≤ r.x.rsp) :
    let ptr := resultPtr fr (stackAt r.x.rsp 16)
    p.toNat+8 ≤ ptr.toNat ∧ ptr.toNat % 8 = 0 ∧
    ptr.toNat + fn.abi.sretBytes ≤ (stackAt r.x.rsp 16).toNat := by
  have low := entry.low
  unfold taskSize pageBytes at low
  obtain ⟨pad,room⟩ := plan.area pos
  obtain ⟨bytes,power,mult⟩ := checkedAlignment (r.context f hit)
  change f.native.frame.bytes % 16 = 0 at bytes
  change f.native.frame.align.IsPowerOfTwo at power
  change 16 ∣ f.native.frame.align at mult
  rw [spec] at bytes power mult
  have small := (checkFlatX86_page r.valid r.layout hit).2
  unfold stackNeed at small
  simp only [spec,link,↓reduceIte] at small
  have size := entry.before
  have above := entry.above
  have align := entry.aligned
  have enough : pageBytes ≤ (stackAt r.x.rsp 16).toNat := by
    rw [entry.addr]
    unfold pageBytes at *
    omega
  obtain ⟨al,n,_,hi⟩ := reserved_bounds (g := fr) (bp := stackAt r.x.rsp 16)
    (by omega) (by rw [entry.addr]; omega) bytes power mult (by unfold pageBytes at *; omega)
  have div := Nat.mod_eq_zero_of_dvd (Nat.dvd_trans mult (Nat.dvd_of_mod_eq_zero al))
  have offset : (reserved fr (stackAt r.x.rsp 16)).toNat = p.toNat+8 := by
    rw [← spEq,Bits.toNat,BitVec.toNat_add,Nat.mod_eq_of_lt]
    · rfl
    change p.toNat + 8 < 2^64
    omega
  have top := entry.addr 16
  have ptr : (resultPtr fr (stackAt r.x.rsp 16)).toNat =
      (reserved fr (stackAt r.x.rsp 16)).toNat + fr.result := by
    rw [resultPtr,Bits.toNat,Bits.ofInt,show Int.ofNat fr.result = (fr.result : Int) from rfl,BitVec.ofInt_natCast,BitVec.toNat_add,BitVec.toNat_ofNat]
    change ((reserved fr (stackAt r.x.rsp 16)).toNat + fr.result%2^64)%2^64 = _
    rw [Nat.mod_eq_of_lt (by omega : fr.result < 2^64),Nat.mod_eq_of_lt (by omega)]
  dsimp only
  rw [ptr]
  omega

end LambekX86Proof.Flat.Stitch
