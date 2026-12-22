import LambekX86Proof.ValFlatAnchoredPrepare
import LambekX86Proof.ValFlatAnchoredWrapperSize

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

theorem Run.LaunchPath.root (main : r.Main fn t) (launch : r.LaunchPath t fn f mem a v bp d y) :
    fn.abi.stackBytes = 0 ∧ Abi.Buffer r.x.rsp a fn.abi ∧
    ∃ target, ReturnSlot r.fp v (a.gpr.get .rsp) target ∧ Root r a fn.abi target v := by
  have bound := (launch.origin main).1.bound
  rcases launch with ⟨entry,_,_,kind,_,cl,rest,rets⟩|⟨indirect,call,_⟩
  · have member := List.mem_of_find?_eq_some main.found
    have cls := Abi.returns r.valid member cl (List.mem_map.mpr ⟨_,by rw [rets]; exact .head _,rfl⟩)
    subst cl
    obtain ⟨_,stack,_,loaded,ret⟩ := entry
    rw [← stack] at ret
    refine ⟨main.noStack (by rw [kind]; decide),?_,_,ret,
      .inl ⟨rfl,by rw [stack]; exact loaded.up 0 (by decide),rest,rets⟩⟩
    have := ret.aligned
    constructor <;> simp only [Abi.endOf,Abi.startOf,Abi.resultSize,kind] <;> omega
  obtain ⟨_,w,mw,user,g,k,p,saved,start,_,_,wrapper,plan,spec,_,_,size,kind,⟨rest,rets⟩,
    _,spEq,base,rsp,ptr,_,frame,back⟩ := indirect
  cases Option.some.inj (start.found.symm.trans main.found)
  subst p
  obtain ⟨_,_,_,_,_,_,_,_,_,_,entry,_⟩ := call
  obtain ⟨_,_,room,loaded,_⟩ := entry
  obtain ⟨lower,pad,upper⟩ := plan.bounds (r := r)
    (Body.wrapperLink (c := r.context w mw) wrapper) spec room size loaded mw rsp bound
  have addr := loaded.addr 16
  have low := loaded.low
  unfold taskSize pageBytes at low
  have first : Abi.startOf a fn.abi = (resultPtr g (stackAt r.x.rsp 16)).toNat := by
    simp [Abi.startOf,kind,ptr]
  rw [← first] at lower pad upper
  have last : Abi.endOf a fn.abi ≤ (stackAt r.x.rsp 16).toNat := by
    simpa only [Abi.endOf,Abi.resultSize,kind] using upper
  refine ⟨main.noStack (by rw [kind]; decide),⟨lower,pad,by omega⟩,_,frame.call,
    .inr ⟨w,mw,g,k,saved,rest,rfl,back,rets,base,rsp,first,pad,by omega,last,?_,by omega,
      frame.savedBP,frame.ret⟩⟩
  rw [loaded.up 8 (by decide),loaded.addr,loaded.addr]
  omega

end LambekX86Proof.Flat.Stitch
