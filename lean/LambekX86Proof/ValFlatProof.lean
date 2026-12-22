import LambekX86Proof.ValFlatProofControl
import LambekX86Proof.ValFlatProofEntry
import LambekX86Proof.ValFlatProofCuts
import LambekX86Proof.ValFlatProofStart

namespace LambekX86Proof
open LambekBackend
open _root_.X86 _root_.X86.User _root_.X86.User.Linux RuntimeWP

/-- All starts of the actual file, with the bias chosen by the loader.
The chosen bias is also used to install the MSSA heap and code pointers. -/
def FlatSimPartial (view : ElfView) (m : MSSAProg) : Prop :=
  ∀ l, flatLayout view m = some l → ∀ elf, checkElfLayout elf = some view →
  ∀ {ω : Type} {e h launch} {W : World interface ω},
    ReadyHost e h .any launch W → 1 ∈ launch.descriptors →
    (∃ s, Start h W (.ofList elf) launch s) ∧
    ∀ s, Start h W (.ofList elf) launch s →
      ∃ base, InitialLayout view base h launch s ∧
        (Flat.Safe view l m base →
          Partial x86Isa h.config (kernel .any .alone) W s (fun _ => Flat.Matches view l m base))

def FlatSimTotal (view : ElfView) (m : MSSAProg) : Prop :=
  ∀ l, flatLayout view m = some l → ∀ elf, checkElfLayout elf = some view →
  ∀ {ω : Type} {e h launch} {W : World interface ω},
    ReadyHost e h .any launch W → 1 ∈ launch.descriptors →
    (∃ s, Start h W (.ofList elf) launch s) ∧
    ∀ s, Start h W (.ofList elf) launch s →
      ∃ base, InitialLayout view base h launch s ∧
        (Flat.Safe view l m base → Flat.Terminates view l m base →
          Total x86Isa h.config (kernel .any .alone) W s (fun _ => Flat.Matches view l m base))

def FlatSim (view : ElfView) (m : MSSAProg) : Prop :=
  (∃ l, flatLayout view m = some l) ∧ FlatSimPartial view m ∧ FlatSimTotal view m

namespace Flat
variable {view : ElfView} {l : FlatLayout} {m : MSSAProg} {base : Nat}
  {ω : Type} {W : World interface ω} {e h launch}
  {s : Closed interface State ω} {x : ProcessImage} {fp : Footprint}
  {a : IntRegs} {v : V} {g : TraceSpec interface}

theorem mainBounds {text start f entry} (placed : layoutFunc text start f = some entry) :
    entry.start = start ∧ entry.start < entry.stop := by
  have monotone (xs : Template) (off rev) : off ≤ (place text off rev xs).1 := by
    induction xs generalizing off rev with
    | nil => exact Nat.le_refl off
    | cons hd tail ih => exact Nat.le_trans (Nat.le_add_right _ _) (ih _ _)
  unfold layoutFunc at placed
  simp only [bind,pure,Option.bind_eq_some_iff,Option.some.injEq] at placed
  obtain ⟨_,_,⟨_,_,endOff⟩,_,u,guarded,rest⟩ := placed
  have lt : start < endOff := by
    by_cases h : start < endOff
    · exact h
    simp [guard,h] at guarded
  cases rest
  exact ⟨rfl,Nat.lt_of_lt_of_le lt (monotone _ _ _)⟩

theorem entryLow (ok : checkFlatX86 view m = true) (eq : flatLayout view m = some l)
    (code : Code view base fp v) : (pc view base l.mainOff).toNat < 2 ^ 47 := by
  obtain ⟨_,entry,_,_,_,hf,main,placed,_⟩ := entryScript ok eq
  have lt := (mainBounds placed).2
  rw [← main]
  have valid := (Bool.and_eq_true_iff.mp ((checkFlatX86_checked ok eq).2.2 entry hf)).2
  cases sites : entry.sites with
  | nil =>
    rw [sites,checkSites] at valid
    exact False.elim ((Nat.ne_of_lt lt) (eq_of_beq valid))
  | cons site ss =>
    obtain ⟨_,_,ins,dec⟩ := checkFlatX86_site ok eq hf (by rw [sites]; exact .head _)
    rw [sites,checkSites] at valid
    have same := eq_of_beq (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp
      (Bool.and_eq_true_iff.mp valid).1).1).1
    rw [same]
    cases size : site.len with
    | zero => rw [size,List.take_zero] at dec; contradiction
    | succ n => rw [size] at ins; exact At.low ins code

theorem stubs (ok : checkFlatX86 view m = true) (eq : flatLayout view m = some l) :
    checkScript view 0 (startup view l.mainOff) = true ∧
    checkScript view 71 (initFeats view) = true ∧ ExitCode view := by
  have bytes := checkFlatX86_stubs ok eq
  simp only [checkStubs,Bool.and_eq_true] at bytes
  obtain ⟨⟨⟨⟨⟨start,feats⟩,exit⟩,_⟩,_⟩,_⟩ := bytes
  obtain ⟨nr,more⟩ := checkScript_cons.mp exit
  exact ⟨start,feats,nr,(checkScript_cons.mp more).1⟩

section Finish

variable {src dst : MSSAState} {w : UInt64} {top : Nat}
  (init : Initial view l m base src)
  (reach : MSSAStar ⟨m,LambekSpec.WordWidth.w64.maxAddr⟩ src dst)
  (trace : TraceRel v dst.ioLog)

include init reach trace

theorem finishWord (result : Result dst w) :
    Matches view l m base v.trace (.exited (Bits.slice w.toBitVec 0 8)) :=
  ⟨src,dst,init,reach,.inl ⟨w,result,trace.1,trace.2,by simp [Bits.slice,Bits.zext]⟩⟩

theorem mainReturn {rest} (status : dst.status = .halted (.word w :: rest))
    (rip : a.rip = pc view base 63) (rsp : a.gpr.get .rsp = stackAt top 0)
    (code : Code view base fp v) (result : a.gpr.get .rax = w.toBitVec) :
    MainPost view base fp top (goal view l m base) a v := by
  refine ⟨rip,rsp,code,?_⟩
  rw [result]
  exact finishWord init reach trace (.inr ⟨rest,status⟩)

theorem explicitExit (ok : checkFlatX86 view m = true) (eq : flatLayout view m = some l)
    (ready : ReadyHost e h .any launch W) (code : Code view base fp v)
    (rip : a.rip = pc view base 318) (status : dst.status = .exited w)
    (result : a.gpr.get .rdi = w.toBitVec) (Q : Post) :
    Block h.config fp W (goal view l m base) Q a v := by
  refine rt_exit ready (stubs ok eq).2.2 code rip ?_ Q
  rw [result]
  exact finishWord init reach trace (.inl status)

theorem returnFromMSSA {x xs ports words} (run : dst.status = .running)
    (expr : dst.expr = .ret (x :: xs) ports) (empty : dst.stackSlots = [])
    (root : dst.callStack = []) (head : dst.word x = some w) (tail : xs.mapM dst.word = some words)
    (rip : a.rip = pc view base 63) (rsp : a.gpr.get .rsp = stackAt top 0)
    (code : Code view base fp v) (result : a.gpr.get .rax = w.toBitVec) :
    MainPost view base fp top (goal view l m base) a v :=
  mainReturn init (mssaStar_trans reach (.cons (mainStep run expr empty root head tail) (.refl _)))
    trace rfl rip rsp code result

theorem exitFromMSSA {x} (ok : checkFlatX86 view m = true) (eq : flatLayout view m = some l)
    (ready : ReadyHost e h .any launch W) (code : Code view base fp v)
    (rip : a.rip = pc view base 318) (run : dst.status = .running)
    (expr : dst.expr = .exit x) (read : dst.word x = some w)
    (result : a.gpr.get .rdi = w.toBitVec) (Q : Post) :
    Block h.config fp W (goal view l m base) Q a v :=
  explicitExit init (mssaStar_trans reach (.cons (exitStep run expr read) (.refl _)))
    trace ok eq ready code rip rfl result Q

/-- This discharges the observation only. The fault rule must separately
prove that the offending access hits the stack guard and delivers SIGSEGV. -/
theorem stackAbort : Matches view l m base v.trace (.killed SIGSEGV) :=
  ⟨src,dst,init,reach,.inr ⟨.inl ⟨trace.1,rfl⟩,trace.2.symm ▸ List.prefix_refl _⟩⟩

omit trace in
theorem trapUnreachable (safe : Safe view l m base) (run : dst.status = .running)
    (trap : dst.expr = .trap) : False :=
  (safe.2 src init dst reach run (by simp [MSSAPlacementOK,trap])).1 trap

end Finish

/-- For finite executions providing the main continuation suffices to
discharge the complete loader, feature probe, barrier and exit sequence. -/
theorem startupBlock (ok : checkFlatX86 view m = true) (eq : flatLayout view m = some l)
    (ready : ReadyHost e h .any launch W) (image : InitialImage view base h launch s x)
    (room : 56 ≤ launch.stackBytes)
    (main : ∀ (b : IntRegs) y, b.rip = pc view base l.mainOff →
      b.gpr.get .rsp = stackAt x.rsp 8 →
      Entry view base s.kernel.space.footprint y x.rsp launch →
      ReturnSlot s.kernel.space.footprint y (stackAt x.rsp 8) (pc view base 63) →
      Block h.config s.kernel.space.footprint W g
        (MainPost view base s.kernel.space.footprint x.rsp g) b y) :
    Block h.config s.kernel.space.footprint W g (fun _ _ => False) (intRegs x.regs)
      s.machine.view := by
  obtain ⟨start,feats,exit⟩ := stubs ok eq
  have u := initialEntry image room
  have rip : (intRegs x.regs).rip = pc view base 0 := by
    change x.regs.rip = _
    rw [image.rip,pc,Nat.add_zero]
  have rsp : (intRegs x.regs).gpr.get .rsp = stackAt x.rsp 0 :=
    (BitVec.ofNat_toNat 64 (x.regs.gpr.get .rsp)).symm
  exact startWP ready start feats exit u rip rsp image.argc (entryLow ok eq u.code) main

/-- Stop at any cut chosen by the main proof. Retain all stack and static
data evidence needed to establish the first machine frame. -/
theorem startupCut {Q : Post} (ok : checkFlatX86 view m = true)
    (eq : flatLayout view m = some l) (ready : ReadyHost e h .any launch W)
    (image : InitialImage view base h launch s x)
    (room : x.stackLow * pageBytes + 56 ≤ x.rsp)
    (main : ∀ (b : IntRegs) y, b.rip = pc view base l.mainOff →
      b.gpr.get .rsp = stackAt x.rsp 8 →
      Start.Framed view base (x.stackLow * pageBytes) s.kernel.space.footprint y x.rsp launch →
      ReturnSlot s.kernel.space.footprint y (stackAt x.rsp 8) (pc view base 63) →
      Block h.config s.kernel.space.footprint W g Q b y) :
    Block h.config s.kernel.space.footprint W g Q (intRegs x.regs) s.machine.view := by
  obtain ⟨start,feats,exit⟩ := stubs ok eq
  have u := Start.Framed.initial image room
  have rip : (intRegs x.regs).rip = pc view base 0 := by
    change x.regs.rip = _
    rw [image.rip,pc,Nat.add_zero]
  have rsp : (intRegs x.regs).gpr.get .rsp = stackAt x.rsp 0 :=
    (BitVec.ofNat_toNat 64 (x.regs.gpr.get .rsp)).symm
  exact Start.startToMain ready start feats exit u rip rsp image.argc (entryLow ok eq u.code) main

/-- The suffix after either a direct main or its indirect result caller.
Only the low byte of RAX can affect the observation. -/
theorem finishMain {top : Nat} (ok : checkFlatX86 view m = true)
    (eq : flatLayout view m = some l) (ready : ReadyHost e h .any launch W)
    (post : MainPost view base fp top g a v) (Q : Post) :
    Block h.config fp W g Q a v := by
  obtain ⟨start,_,exit⟩ := stubs ok eq
  obtain ⟨rip,_,code,out⟩ := post
  have more : checkScript view 58 ((startup view l.mainOff).drop 12) = true :=
    suffix_ok 12 start
  obtain ⟨_, more⟩ := checkScript_cons.mp more
  obtain ⟨mov, more⟩ := checkScript_cons.mp more
  obtain ⟨jump, _⟩ := checkScript_cons.mp more
  have low : (pc view base 71 + 247#64).toNat < 2^47 := by
    rw [show pc view base 71 + 247#64 = _ from pc_add view base 71 247]
    exact At.low exit.number code
  exact .compute (mov.fetch code rip ready rfl) fun _ _ _ _ _ =>
    .movScalar .b64 .rdi (.reg (.low .rax)) (.compute (jump.fetch code rfl ready rfl)
      fun _ _ _ _ _ => .jmp low (rt_exit ready exit code (pc_add _ _ 71 247) out Q))

/-- A cut can represent a complete basic block, including a return to the
startup caller. A fragment that exits directly need not reach another cut. -/
theorem Cuts.startup (ok : checkFlatX86 view m = true)
    (eq : flatLayout view m = some l) (ready : ReadyHost e h .any launch W)
    (image : InitialImage view base h launch s x)
    (room : x.stackLow * pageBytes + 56 ≤ x.rsp)
    {ι : Type} (R : ι → ι → Prop) (atCut : ι → Post)
    (main : ∀ (b : IntRegs) y, b.rip = pc view base l.mainOff →
      b.gpr.get .rsp = stackAt x.rsp 8 →
      Start.Framed view base (x.stackLow * pageBytes) s.kernel.space.footprint y x.rsp launch →
      ReturnSlot s.kernel.space.footprint y (stackAt x.rsp 8) (pc view base 63) →
      Block h.config s.kernel.space.footprint W (goal view l m base)
        (fun c z => ∃ j, atCut j c z) b y)
    (next : ∀ i b y, atCut i b y →
      Advance h.config s.kernel.space.footprint W (goal view l m base) b y
        (Block h.config s.kernel.space.footprint W (goal view l m base) (fun c z =>
          MainPost view base s.kernel.space.footprint x.rsp (goal view l m base) c z ∨
          ∃ j, R j i ∧ atCut j c z)))
    (down : Terminates view l m base → ∀ i b y, atCut i b y → Acc R i) :
    Cuts view l m base h.config s.kernel.space.footprint W (intRegs x.regs) s.machine.view := by
  refine ⟨ι,R,atCut,startupCut ok eq ready image room main,?_,down⟩
  intro i b y here σ prog idx scope k
  refine next i b y here σ prog idx scope fun c z more => k c z (more.seq ?_)
  rintro d w (returned|again)
  · exact finishMain ok eq ready returned _
  exact .done again

end Flat

/-- Transfer a scalar block simulation through the actual Linux loader
and the instruction-subset theorem, with a start witness in both cases. -/
theorem checkFlatX86_sound_of_blocks {view : ElfView} {m : MSSAProg}
    (ok : checkFlatX86 view m = true)
    (blocks : ∀ l, flatLayout view m = some l → Flat.Blocks view l m) : FlatSim view m := by
  obtain ⟨layout,placed,_⟩ := checkFlatX86_layout ok
  refine ⟨⟨layout,placed⟩,?_,?_⟩
  · intro l eq elf parsed ω e h launch W ready outputOpen
    refine ⟨starts ready parsed,fun s start => ?_⟩
    obtain ⟨base,x,image⟩ := checkElfLayout_start ready parsed start
    refine ⟨base,⟨x,image⟩,fun safe => scalarIsa_lift_partial ?_⟩
    exact Flat.partialOfCyclic (g := Flat.goal view l m base) ready AddressSpace.footprint_valid
      (image.alone _) image.ready image.plain (image.kernelPlain outputOpen)
      rfl
      ⟨_,_,start.world,start.trace.symm ▸ .start⟩ ((blocks l eq ready outputOpen image safe).cyclic)
  · intro l eq elf parsed ω e h launch W ready outputOpen
    refine ⟨starts ready parsed,fun s start => ?_⟩
    obtain ⟨base,x,image⟩ := checkElfLayout_start ready parsed start
    refine ⟨base,⟨x,image⟩,fun safe term => scalarIsa_lift_total ?_⟩
    exact Flat.totalOfTree (g := Flat.goal view l m base) ready AddressSpace.footprint_valid
      (image.alone _) image.ready image.plain (image.kernelPlain outputOpen)
      rfl
      ⟨_,_,start.world,start.trace.symm ▸ .start⟩ id ((blocks l eq ready outputOpen image safe).finite term)

section Source

variable {view : ElfView} {m : MSSAProg} {p : LambekSpec.Prog} {elf : List Byte}
  {ω : Type} {W : World interface ω} {e h launch} {l : FlatLayout}

variable (eq : flatLayout view m = some l) (parsed : checkElfLayout elf = some view)
  (ready : ReadyHost e h .any launch W) (outputOpen : 1 ∈ launch.descriptors)
  (mach : SoloRefines p m) (first : Flat.WordResult p)
  (inputs : ∀ s base, InitialLayout view base h launch (ω := ω) s →
    Flat.RawInput p view l m base ∧ Flat.TrapFree view l m base)

include eq parsed ready outputOpen mach first inputs

theorem FlatSim.rawPartial (sim : FlatSim view m) :
    (∃ s, Start h W (.ofList elf) launch s) ∧
    ∀ s, Start h W (.ofList elf) launch s → Partial x86Isa h.config (kernel .any .alone) W s
      (fun _ => MatchesOrResourceAbort p) := by
  obtain ⟨init,all⟩ := sim.2.1 l eq elf parsed ready outputOpen
  refine ⟨init,fun s start => ?_⟩
  obtain ⟨base,layout,ok⟩ := all s start
  obtain ⟨input,noTrap⟩ := inputs s base layout
  obtain ⟨defined,post⟩ := ok (input.safe mach noTrap)
  exact ⟨defined,fun t status reach done =>
    (post t status reach done).raw first (input.back mach)⟩

theorem FlatSim.rawCorrect (sim : FlatSim view m) (term : RawTerminates p) :
    Correct x86Isa h .any .alone W (.ofList elf) launch (fun _ => MatchesOrResourceAbort p) := by
  obtain ⟨init,all⟩ := sim.2.2 l eq elf parsed ready outputOpen
  refine ⟨init,fun s start => ?_⟩
  obtain ⟨base,layout,ok⟩ := all s start
  obtain ⟨input,noTrap⟩ := inputs s base layout
  have back := input.back mach
  obtain ⟨⟨defined,post⟩,ends⟩ := ok (input.safe mach noTrap) (Flat.terminatesOfRaw term back)
  exact ⟨⟨defined,fun t status reach done => (post t status reach done).raw first back⟩,ends⟩

end Source
end LambekX86Proof
