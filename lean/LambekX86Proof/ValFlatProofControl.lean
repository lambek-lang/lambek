import LambekX86Proof.ValFlatBlock

namespace LambekX86Proof.Flat
open LambekBackend LambekBackend.RegAlloc
open _root_.X86 _root_.X86.User _root_.X86.User.Linux RuntimeWP

variable {view : ElfView} {base off n d : Nat} {fp : Footprint} {a b entry : IntRegs} {v : V}
  {p : MSSAProg} {fn : MSSAFunc} {pt : Point} {fr : NativeLower.Frame}
  {s : MSSAState} {target : U64} {ω : Type} {W : World interface ω}
  {e h launch} {goal : TraceSpec interface} {Q : Post}

section Return
variable (ready : ReadyHost e h .any launch W) (code : Code view base fp v)
    (ok : checkFlatX86 view p = true)
    (frame : FrameRel p fp v s.heap fn pt fr s.stackSlots entry a target)
    (terminal : pt.terminal = true)
    (restore : RestoreSlots fp v fr (a.gpr.get .rsp).toNat a b (SW.restoredAt fn.shrinkWrap pt))
    (rip : b.rip = pc view base off)
    (k : ∀ c : IntRegs, c.rip = target → c.gpr.get .rsp = entry.gpr.get .rsp + 8#64 →
      c.gpr.get .rax = b.gpr.get .rax → PreservesCallee entry c → Q c v)

include ready code ok frame terminal restore rip k

/-- A leaf does not pop RBP. The caller's RBP already agrees by the
frameless alternative of FrameRel. -/
theorem leafReturn (leaf : fr.link = false)
    (sp : b.gpr.get .rsp = a.gpr.get .rsp) (ins : At view off 1 ret.2) :
    Block h.config fp W goal Q b v := by
  obtain ⟨_,rsp,rbp⟩ := frame.leaf leaf
  have kept := shrinkWrap_callee_preserved (checkFlatX86_sw ok) frame.member frame.point
    terminal frame.saved restore
  refine doRetCallee ready ins code rip (sp.trans rsp) frame.ret fun back =>
    k _ rfl rfl rfl (PreservesCallee.trans ?_ back)
  intro g hg
  rw [kept g hg,rbp]
  simp [IntRegs.set,Table.get_set']
  rintro rfl; rfl

/-- The shrink-wrap plan protects RBX and R12–R15. The frame link
itself protects the incoming RBP across a dynamically aligned frame. -/
theorem linkedReturn (link : fr.link = true)
    (bytes : checkScript view off
      [(d, movR .b64 .rsp .rbp), (n, .stack (.pop .b64 (.reg (.low .rbp)))), ret] = true) :
    Block h.config fp W goal Q b v := by
  obtain ⟨pos,held,_⟩ := frame.linked link
  have kept := shrinkWrap_callee_preserved (checkFlatX86_sw ok) frame.member frame.point
    terminal frame.saved restore
  have bp : b.gpr.get .rbp = a.gpr.get .rbp := kept .rbp (.inr (.inl rfl))
  have al := frame.ret.aligned
  have low := frame.ret.low
  have aligned : (a.gpr.get .rbp).toNat % 8 = 0 := by omega
  have below : (a.gpr.get .rbp).toNat < 2 ^ 47 := by omega
  have add : a.gpr.get .rbp + 8#64 = entry.gpr.get .rsp := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add]
    change ((a.gpr.get .rbp).toNat + 8) % 2^64 = _
    rw [pos,Nat.mod_eq_of_lt (by omega)]
  obtain ⟨mov, more⟩ := checkScript_cons.mp bytes
  obtain ⟨pop, more⟩ := checkScript_cons.mp more
  obtain ⟨leave, _⟩ := checkScript_cons.mp more
  refine .compute (mov.fetch code rip ready rfl) fun _ _ _ _ _ =>
    .movScalar .b64 .rsp (.reg (.low .rbp)) (.compute (pop.fetch code rfl ready rfl)
      fun _ _ _ pl rs => .pop pl rs aligned below bp held
        (doRetCallee ready leave code rfl add frame.ret fun back =>
          k _ rfl rfl rfl (PreservesCallee.trans ?_ back)))
  rintro _ (rfl|rfl|rfl|rfl|rfl|rfl)
  · exact kept .rbx (.inl rfl)
  · rfl
  · exact kept .r12 (by simp [CalleeSaved])
  · exact kept .r13 (by simp [CalleeSaved])
  · exact kept .r14 (by simp [CalleeSaved])
  · exact kept .r15 (by simp [CalleeSaved])

end Return

/-- After a nested return, only the suspended caller's through set
has to survive. Its return destinations are written subsequently. -/
theorem resumeCaller {parent caller : IntRegs} {c : MSSAFrame} {y : V}
    (ok : checkFlatX86 view p = true)
    (cross : pt.cross = true)
    (frame : FrameRel p fp v s.heap fn pt fr c.stackSlots parent caller target)
    (regs : RegsRel fp v caller (suspended s.heap c) fn fr (caller.gpr.get .rsp).toNat pt.through)
    (incoming : PreservesCallee caller entry) (outgoing : PreservesCallee entry b)
    (spill : ∀ i off : Nat, fr.spills[i]? = some off → ∀ w : U64,
      PointsTo v.kernel.space fp v.mem .read ((caller.gpr.get .rsp).toNat+off) w.toBytes →
      PointsTo y.kernel.space fp y.mem .read ((caller.gpr.get .rsp).toNat+off) w.toBytes) :
    RegsRel fp y b (suspended s.heap c) fn fr (caller.gpr.get .rsp).toNat pt.through :=
  alloc_call_abi (checkFlatX86_alloc ok) (checkFlatX86_iff.mp ok).1 frame.member frame.point
    cross regs (incoming.trans outgoing) spill

section Virtual
variable {limit : Nat} (run : s.status = .running)
include run

theorem instrStep {i next t log} (expr : s.expr = .step i next)
    (step : stepMSSAInstr ⟨p,limit⟩ s.toMSSACore i = some (t,log)) :
    MSSAStep ⟨p,limit⟩ s ⟨{t with expr := next},s.ioLog ++ log,s.mmioLog⟩ := by
  simp only [MSSAStep,stepMSSA,run,MSSACore.transition,expr,step,bind,pure,
    Option.bind_some,Option.map_some]

theorem branchStep {q arms arm body} (expr : s.expr = .branch q arms)
    (eval : evalMachCond s.toMSSACore q = some arm)
    (selected : LambekSpec.listGet arms arm = some body) :
    MSSAStep ⟨p,limit⟩ s {s with expr := body} := by
  simp only [MSSAStep,stepMSSA,run,MSSACore.transition,MSSACore.control,expr,eval,selected,
    bind,pure,Option.bind_some,Option.map_some,List.append_nil]

theorem mainStep {x xs ports word words}
    (expr : s.expr = .ret (x :: xs) ports) (empty : s.stackSlots = [])
    (root : s.callStack = []) (head : s.word x = some word) (tail : xs.mapM s.word = some words) :
    MSSAStep ⟨p,limit⟩ s {s with status := .halted (.word word :: words.map LambekSpec.RawVal.word)} := by
  simp only [MSSAStep,stepMSSA,run,MSSACore.transition,MSSACore.control,MSSACore.resume,expr,
    empty,root,List.isEmpty_nil,guard,↓reduceIte,List.mapM_cons,head,tail,bind,pure,
    Option.bind_some,Option.map_some,List.append_nil,List.map_cons]

theorem exitStep {x word} (expr : s.expr = .exit x) (read : s.word x = some word) :
    MSSAStep ⟨p,limit⟩ s {s with status := .exited word} := by
  simp only [MSSAStep,stepMSSA,run,MSSACore.transition,MSSACore.control,expr,read,
    bind,pure,Option.bind_some,Option.map_some,List.append_nil]

theorem tailStep {kind args sig t}
    (expr : s.expr = .tailCall kind args sig) (empty : s.stackSlots = [])
    (enter : s.enter p kind args = some t) :
    MSSAStep ⟨p,limit⟩ s ⟨t,s.ioLog,s.mmioLog⟩ := by
  simp only [MSSAStep,stepMSSA,run,MSSACore.transition,MSSACore.control,expr,empty,
    List.isEmpty_nil,guard,↓reduceIte,enter,bind,pure,Option.bind_some,Option.map_some,List.append_nil]

theorem callStep {kind args ds sig next t}
    (expr : s.expr = .call kind args ds sig next)
    (internal : ∀ id, kind ≠ .extern id)
    (room : s.stackUsed + LambekSpec.rawCallFrameOverhead .w64 ≤ limit)
    (enter : MSSACore.enter
      {s.toMSSACore with
        callStack := ⟨s.funcId,s.regs,s.joins,s.loopTarget,s.stackSlots,ds,next⟩ :: s.callStack
        stackUsed := s.stackUsed + LambekSpec.rawCallFrameOverhead .w64} p kind args = some t) :
    MSSAStep ⟨p,limit⟩ s ⟨t,s.ioLog,s.mmioLog⟩ := by
  cases kind with
  | extern id => exact False.elim (internal id rfl)
  | _ =>
    simp only [expr,run] at enter
    simp only [MSSAStep,stepMSSA,run,MSSACore.transition,MSSACore.control,expr,
      show ¬ s.stackUsed + LambekSpec.rawCallFrameOverhead .w64 > limit from Nat.not_lt.mpr room,
      ↓reduceIte,enter,bind,pure,Option.bind_some,Option.map_some,List.append_nil]

/-- The selected virtual arm is unchanged when the assembler inverts
the condition to let the original taken edge fall through. -/
theorem conditional {q yes no test inv cc delta site}
    (ready : ReadyHost e h .any launch W) (code : Code view base fp v)
    (expr : s.expr = .branch q [yes,no])
    (eval : evalMachCond s.toMSSACore q = some (MachCond.arm test))
    (c : SiteAt view p base a site
      (.branch (.jcc (cond (if inv then NativeLower.inverse cc else cc)) .b64 delta)))
    (flags : (cond cc).holds a.flags = test)
    (link : pc view base (site.off+site.len) + delta = target) (low : target.toNat < 2^47)
    (k : MSSAStep ⟨p,limit⟩ s {s with expr := if test then yes else no} →
      Block h.config fp W goal Q
        {a with rip := if test = inv then pc view base (site.off+site.len) else target} v) :
    Block h.config fp W goal Q a v := by
  have step : MSSAStep ⟨p,limit⟩ s {s with expr := if test then yes else no} :=
    branchStep run expr eval (by cases test <;> rfl)
  exact branch ready code c flags link low
    (fun taken => by simpa only [ite_eq_right taken] using k step)
    (fun skip => by simpa only [ite_eq_left skip] using k step)

end Virtual

end LambekX86Proof.Flat
