import LambekX86Proof.ValFlatAnchoredRootStart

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

/-- Tail calls may reduce the incoming argument area. They retain the
return interface, the result address and the nonvolatile registers. -/
structure Agreement (original : IntRegs) (abi : CallABI) (caller : IntRegs) (other : CallABI) :
    Prop where
  rsp : caller.gpr.get .rsp = original.gpr.get .rsp
  preserve : PreservesCallee original caller
  ports : other.rets = abi.rets
  args : other.stackBytes ≤ abi.stackBytes
  start : Abi.startOf caller other = Abi.startOf original abi
  stop : Abi.endOf caller other ≤ Abi.endOf original abi

theorem Agreement.refl (caller abi) : Agreement caller abi caller abi :=
  ⟨rfl,.refl _,rfl,Nat.le_refl _,rfl,Nat.le_refl _⟩

theorem Agreement.trans {third : CallABI} (one : Agreement original abi caller other)
    (two : Agreement caller other a third) : Agreement original abi a third :=
  ⟨two.rsp.trans one.rsp,one.preserve.trans two.preserve,two.ports.trans one.ports,
    Nat.le_trans two.args one.args,two.start.trans one.start,Nat.le_trans two.stop one.stop⟩

theorem Agreement.tail (rsp : caller.gpr.get .rsp = original.gpr.get .rsp)
    (keep : PreservesCallee original caller)
    (ptr : other.returnABI = .sret (.x86Gpr .r10) →
      caller.gpr.get .r10 = original.gpr.get .r10)
    (sig : Abi.Signature abi) (next : Abi.Signature other)
    (kind : other.returnABI = abi.returnABI) (ports : other.rets = abi.rets)
    (args : other.stackBytes ≤ abi.stackBytes) :
    Agreement original abi caller other := by
  refine ⟨rsp,keep,ports,args,?_,?_⟩
  · rcases next.result with ⟨eq,_⟩|⟨eq,_⟩|⟨eq,_⟩
    all_goals simp only [Abi.startOf,← kind,eq,rsp] <;> try rw [ptr eq]
  rcases next.result with ⟨eq,_⟩|⟨eq,_⟩|⟨eq,_,_,size,_⟩
  · simp [Abi.endOf,Abi.startOf,Abi.resultSize,← kind,eq,rsp]
  · simpa [Abi.endOf,Abi.startOf,Abi.resultSize,← kind,eq,rsp] using args
  rcases sig.result with ⟨bad,_⟩|⟨bad,_⟩|⟨_,_,_,old,_⟩
  · rw [bad,eq] at kind; contradiction
  · rw [bad,eq] at kind; contradiction
  simp [Abi.endOf,Abi.startOf,Abi.resultSize,← kind,eq,ptr eq,size,ports,old]

theorem Agreement.buffer (same : Agreement original abi caller other)
    (old : Abi.Buffer top original abi) : Abi.Buffer top caller other :=
  ⟨by rw [same.rsp,same.start]; exact old.lower,
    by rw [same.start]; exact old.pad,Nat.le_trans same.stop old.upper⟩

theorem Agreement.returned (same : Agreement original abi caller other)
    (done : Abi.Returned r s map caller other target ws v a y) :
    Abi.Returned r s map original abi target ws v a y := by
  have packet := done.packet
  rw [same.start,same.ports] at packet
  refine ⟨by rw [← same.rsp]; exact done.boundary,done.stack.trans same.rsp,
    same.preserve.trans done.preserve,by rw [← same.rsp]; exact done.slot,packet,?_,
    fun lo => done.outer (Nat.le_trans same.stop lo)⟩
  rw [← same.rsp,← same.start]
  exact done.link

end LambekX86Proof.Flat.Stitch
