import LambekX86Proof.ValFlatStackFaultBoundary
import LambekX86Proof.ValFlatProof

/-! A mapped operation gives Step immediately. A faulting operation gives
the actual dispatch tree and the Linux Raised obligation, including a
mapped Step for the retry. See WriteAt.noWp for the missing link to Advance. -/
namespace LambekX86Proof.Flat
open X86 X86.User X86.User.Linux RuntimeWP StackFault

structure Probe (f : Footprint) (v : V) (first top : Nat) (sp : U64) : Prop where
  low : sp.toNat < 2^47
  aligned : sp.toNat % 8 = 0
  fits : sp.toNat + 8 ≤ top
  stack : Scratch f v (v.kernel.stack.low * pageBytes) top
  apart : v.kernel.space.Apart
  unmapped : sp.toNat < v.kernel.stack.low * pageBytes →
    Gap v sp ∧ Reserve f v first ∧ v.kernel.pending = []

/-- The state before the write is either the original view or its extension.
The write itself only changes the eight bytes at sp. -/
def Stored (f : Footprint) (v : V) (first top : Nat) (sp value : U64) (b : IntRegs) : Post :=
  fun c z => ∃ y, (y = v ∨ Growth f v y first (pageOf sp)) ∧ c = b ∧
    z = storeAt y sp value ∧ Scratch f z sp.toNat top ∧
    PointsTo z.kernel.space f z.mem .read sp.toNat value.toBytes

/-- Kept separate from Advance because the general demo translation rule
also demands stores for addresses excluded by Linux's MayReach. -/
def StackAccess {ω : Type} (cfg : UserConfig) (f : Footprint) (W : World interface ω)
    (g : TraceSpec interface) (a : IntRegs) (v : V) (sp : U64) (Q : Post) : Prop :=
  Step cfg f W g a v Q ∨
    Gap v sp ∧ ∃ bs insn next, Fetches lambekScalarSubset cfg f a v bs insn next ∧
      (∀ env r, Ordinary cfg r → intRegs r.user = {a with rip := next} →
        WriteAt sp (insn.dispatch env r)) ∧
      ∀ σ (p : Program σ) i, (∀ b y, Step cfg f W g b y Q → p.After i b y) →
        ∀ r : Regs, (p.plan 0).Inv i r.user v → intRegs r.user = a → ∀ delayed cause,
          (p.plan 0).Raised f p.scope.linux W g 0 i v (.pageFault sp write64 cause)
            ⟨r,v.mem,delayed⟩

variable {ω : Type} {W : World interface ω} {cfg : UserConfig} {f : Footprint}
  {a : IntRegs} {v : V} {first top : Nat} {sp next : U64} {bs : List Byte}
  {g : TraceSpec interface} {src : Gpr} {Q : Post}

theorem StackAccess.mapped (access : StackAccess cfg f W g a v sp Q)
    (held : (v.kernel.space.lookup .write sp.toNat).isSome) :
    Advance cfg f W g a v Q := by
  rcases access with step | ⟨gap,_⟩
  · exact .ofStep step
  rw [gap.lookup] at held
  contradiction

theorem stackAccess_or_fault {insn : Instr} {value : U64} {b : IntRegs}
    (probe : Probe f v first top sp) (dies : g.post v.trace (.killed SIGSEGV))
    (fetch : Fetches lambekScalarSubset cfg f a v bs insn next)
    (hit : ∀ env r, Ordinary cfg r → intRegs r.user = {a with rip := next} →
      WriteAt sp (insn.dispatch env r))
    (mapped : ∀ y old, Fetches lambekScalarSubset cfg f a y bs insn next → Slot f y sp old →
      ∀ P : Post, P b (storeAt y sp value) → Step cfg f W g a y P) :
    StackAccess cfg f W g a v sp (Stored f v first top sp value b) := by
  have step (y : V) (path : y = v ∨ Growth f v y first (pageOf sp))
      (room : Scratch f y sp.toNat top) :
      Step cfg f W g a y (Stored f v first top sp value b) := by
    have code : Fetches lambekScalarSubset cfg f a y bs insn next := by
      rcases path with rfl | grew
      · exact fetch
      exact {fetch with code := grew.keep fetch.code}
    have apart : y.kernel.space.Apart := path.elim (fun eq => eq.symm ▸ probe.apart)
      (fun grew => grew.apart probe.apart)
    obtain ⟨old,len,rd,wr⟩ := room.slotBytes 8 (Nat.le_refl _) probe.fits
    have slot : Slot f y sp old := ⟨probe.low,probe.aligned,rd,wr,len⟩
    exact mapped y old code slot _ ⟨y,path,rfl,rfl,room.changeMem _,slot.saved apart value⟩
  by_cases lo : v.kernel.stack.low * pageBytes ≤ sp.toNat
  · exact .inl (step v (.inl rfl) fun j l h => probe.stack j (Nat.le_trans lo l) h)
  obtain ⟨gap,reserve,empty⟩ := probe.unmapped (Nat.lt_of_not_ge lo)
  refine .inr ⟨gap,bs,insn,next,fetch,hit,?_⟩
  intro σ p i k r now eq delay cause
  refine StackFault.pageFault_wp now.2.1 empty gap reserve dies fun y grew junk => ?_
  have room : Scratch f y sp.toNat top := fun j l h =>
    grew.scratch probe.stack j (Nat.le_trans (Nat.div_mul_le_self sp.toNat pageBytes) l) h
  obtain ⟨j,edge,after⟩ := k _ _ (step y (.inr grew) room)
  have idle : y.kernel.Plain 0 := by
    rw [grew.result]
    simp only [extendStack,grew.may,Bool.not_true,Bool.false_eq_true,ite_false]
    exact {now.2.1 with }
  exact .inl ⟨j,edge,{now.1 with },idle,eq.symm ▸ after⟩

theorem push_or_fault (probe : Probe f v first top sp)
    (dies : g.post v.trace (.killed SIGSEGV))
    (fetch : Fetches lambekScalarSubset cfg f a v bs
      (.stack (.push .b64 (.reg (.low src)))) next)
    (rsp : a.gpr.get .rsp = sp + 8#64) :
    StackAccess cfg f W g a v sp (Stored f v first top sp (a.gpr.get src)
      {a.set .rsp sp with rip := next}) := by
  refine stackAccess_or_fault probe dies fetch ?_ fun _ _ code slot _ k =>
    .compute code fun _ _ _ pl rs =>
      .push pl rs probe.aligned probe.low rsp slot.write slot.size k
  intro env r o now
  exact StackFault.push o probe.aligned probe.low
    ((congrArg (fun b => b.gpr.get .rsp) now).trans rsp)

theorem call_or_fault {d : U64} (probe : Probe f v first top sp)
    (dies : g.post v.trace (.killed SIGSEGV))
    (fetch : Fetches lambekScalarSubset cfg f a v bs (.branch (.call .b64 d)) next)
    (rsp : a.gpr.get .rsp = sp + 8#64) (valid : (next+d).toNat < 2^47) :
    StackAccess cfg f W g a v sp (Stored f v first top sp next
      {a.set .rsp sp with rip := next+d}) := by
  refine stackAccess_or_fault probe dies fetch ?_ fun _ _ code slot _ k =>
    .compute code fun _ _ _ pl rs =>
      .call pl rs probe.aligned probe.low rsp slot.write slot.size valid k
  intro env r o now
  have rip : r.rip = next := congrArg IntRegs.rip now
  exact StackFault.call o probe.aligned probe.low
    ((congrArg (fun b => b.gpr.get .rsp) now).trans rsp) (by rw [rip]; exact valid)

theorem storeStack_or_fault {origin : Insn.AddrOrigin} {d : U64} (probe : Probe f v first top sp)
    (dies : g.post v.trace (.killed SIGSEGV))
    (fetch : Fetches lambekScalarSubset cfg f a v bs
      (.move (.mov .b64 (.mem ⟨.ss,origin,d,.b64⟩ (.reg (.low src))))) next)
    (addr : WpEnv.scalarAddr {a with rip := next} origin d = sp) :
    StackAccess cfg f W g a v sp (Stored f v first top sp (a.gpr.get src) {a with rip := next}) := by
  refine stackAccess_or_fault probe dies fetch ?_ fun _ _ code slot _ k =>
    .compute code fun _ _ _ pl rs =>
      .storeMem pl rs (.inr rfl) addr probe.low .b64 _ probe.aligned slot.write slot.size k
  intro env r o now
  exact StackFault.store o probe.aligned probe.low (now.symm ▸ addr)

/-- A store at the bottom of the reserved area probes the entire gap.
The caller supplies the actual RSP after subtraction and alignment. -/
theorem enterFrame_or_fault (probe : Probe f v first top sp)
    (dies : g.post v.trace (.killed SIGSEGV))
    (fetch : Fetches lambekScalarSubset cfg f a v bs
      (.move (.mov .b64 (.mem ⟨.ss,.regs (some .rsp) none,-24#64,.b64⟩ (.reg (.low src))))) next)
    (bottom : sp.toNat + 24 = (a.gpr.get .rsp).toNat) :
    StackAccess cfg f W g a v sp (Stored f v first top sp (a.gpr.get src) {a with rip := next}) := by
  refine storeStack_or_fault probe dies fetch ?_
  rw [WpEnv.scalarAddr_base]
  have eq : a.gpr.get .rsp = sp + 24#64 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add,Nat.mod_eq_of_lt]
    · exact bottom.symm
    · have := probe.low
      change sp.toNat + 24 < 2^64
      omega
  change a.gpr.get .rsp + -24#64 = sp
  rw [eq,← BitVec.sub_eq_add_neg,BitVec.add_sub_cancel]

end LambekX86Proof.Flat
