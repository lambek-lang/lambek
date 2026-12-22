import LambekX86Proof.ValFlatStitchCall

/-! A tracked indirect call performs the same stack write as a direct
call to the register value. The shadow-stack flag is immaterial for an
ordinary user state. Tracking is applied only after the push. -/
namespace LambekX86Proof.Flat.Stitch
open _root_.X86 _root_.X86.User _root_.X86.User.Linux _root_.X86.Insn RuntimeWP StackFault

variable {cfg : UserConfig} {sp : U64} {r : Regs} {env : Sem.Env}

private theorem shadow (o : Ordinary cfg r) (s : Bool) (check : Sem Unit) :
    pushReturn .b64 s check env r = pushReturn .b64 true check env r := by
  have off : r.shadowActive = false := by
    rw [Regs.shadowActive,Regs.shadowEnabled,o.enforcement]
    exact congrArg (· && !r.in8086Mode) (Bool.and_false _)
  unfold pushReturn
  rw [bind_done (m := Sem.regs) (a := r) (r' := r) rfl rfl,
    bind_done (m := Sem.regs) (a := r) (r' := r) rfl rfl]
  simp only [off,Bool.and_false]

private theorem atTarget (o : Ordinary cfg r)
    (aligned : sp.toNat % 8 = 0) (low : sp.toNat < 2^47)
    (rsp : r.gpr.get .rsp = sp + 8#64) {target : U64} (valid : target.toNat < 2^47) :
    WriteAt sp (callTo .b64 target true env r) := by
  let d := target - r.rip
  have eq : r.rip + d = target := by rw [BitVec.add_comm]; exact BitVec.sub_add_cancel ..
  have proof := StackFault.call (env := env) (d := d) o aligned low rsp (by rw [eq]; exact valid)
  change WriteAt sp (callTo .b64 (r.rip+d) (d != 0#64) env r) at proof
  rw [eq] at proof
  unfold callTo at proof ⊢
  change WriteAt sp ((pushReturn .b64 (d != 0#64) _ env r).bind _) at proof
  rw [shadow o] at proof
  exact proof

theorem indirectWrite {src : Gpr} (o : Ordinary cfg r)
    (aligned : sp.toNat % 8 = 0) (low : sp.toNat < 2^47)
    (rsp : r.gpr.get .rsp = sp + 8#64) (valid : (r.gpr.get src).toNat < 2^47) :
    WriteAt sp ((Instr.branch (.callIndirect .tracked .b64 (.reg (.low src)))).dispatch env r) :=
  (atTarget (env := env) o aligned low rsp valid).bind

variable {ω : Type} {W : World interface ω} {fp : Footprint}
  {a : IntRegs} {v : V} {first top : Nat} {next : U64} {bs : List Byte}
  {g : TraceSpec interface} {src : Gpr}

theorem indirect_or_fault (probe : Probe fp v first top sp)
    (dies : g.post v.trace (.killed SIGSEGV))
    (fetch : Fetches lambekScalarSubset cfg fp a v bs
      (.branch (.callIndirect .tracked .b64 (.reg (.low src)))) next)
    (rsp : a.gpr.get .rsp = sp + 8#64) (valid : (a.gpr.get src).toNat < 2^47) :
    StackAccess cfg fp W g a v sp (Stored fp v first top sp next
      {a.set .rsp sp with rip := a.gpr.get src}) := by
  refine stackAccess_or_fault probe dies fetch ?_ fun _ _ code slot _ k =>
    .compute code fun _ _ _ pl rs =>
      .callIndirect pl rs slot.aligned slot.low rsp slot.write slot.size valid k
  intro env r o now
  have same : r.gpr = a.gpr := congrArg IntRegs.gpr now
  exact indirectWrite (src := src) o probe.aligned probe.low (by rw [same]; exact rsp)
    (by rw [same]; exact valid)

open LambekBackend Alu Ctrl

/-- Dispatch a checked internal call after argument transfer. Both direct
and indirect targets may be the first write below the mapped stack. -/
theorem invoke {c : Context} {ctx : NativeLower.Ctx} {kind : MCallTarget}
    {xs : NativeLower.Code} {i j dest : Nat} {Q : Post}
    (arch : ctx.arch = .x86_64) (lower : NativeLower.callCode ctx kind false = .ok xs)
    (span : AtCode c i j xs) (code : Code c.view c.base c.fp v) (ip : a.rip = c.pcAt i)
    (link : Internal c a dest kind) (low : (c.pcAt dest).toNat < 2^47)
    (pages : StackPages c.fp v first top) (probe : Probe c.fp v first top sp)
    (above : c.base + c.view.baseVaddr + c.view.textBytes.length ≤ sp.toNat)
    (rsp : a.gpr.get .rsp = sp + 8#64)
    (abort : c.goal.post v.trace (.killed SIGSEGV))
    (k : ∀ y, CallResult c first top v sp (c.pcAt j) y →
      LinuxBlock c.host.config c.fp c.world c.goal Q (called c a sp dest) y) :
    LinuxAttempt c.host.config c.fp c.world c.goal a v
      (LinuxBlock c.host.config c.fp c.world c.goal Q) := by
  cases kind with
  | extern => contradiction
  | direct id =>
    unfold NativeLower.callCode at lower
    rw [arch] at lower
    cases Except.ok.inj lower
    refine directCall (c := c) (dest := dest) (rel := .func id) span ?_ code ip low
      pages probe above rsp abort k
    unfold Internal at link
    rw [address,link]; rfl
  | indirect x | closure x =>
    unfold NativeLower.callCode at lower
    rw [arch] at lower
    cases Except.ok.inj lower
    obtain ⟨_,eq,sl,rfl⟩ := span
    cases eq
    have mem := sl [] 3 (.fixed (group .r11 .call)) [] rfl
    have site : SiteAt c.view c.prog c.base a ⟨i,3,.fixed (group .r11 .call)⟩
        (.branch (.callIndirect .tracked .b64 (.reg (.low .r11)))) :=
      ⟨c.valid,⟨_,_,c.placed,c.member,mem,rfl⟩,ip⟩
    change a.gpr.get .r11 = c.pcAt dest at link
    refine (LinuxAdvance.ofStackAccess (indirect_or_fault probe abort
      (site.ins.fetch code ip c.ready rfl) rsp (by rw [link]; exact low))).thenBlock ?_
    intro b y written
    obtain ⟨after,bound,trace⟩ := pages.stored probe written
    obtain ⟨z,path,rfl,rfl,_,pt⟩ := written
    have kept : Code c.view c.base c.fp z :=
      path.elim (fun h => h.symm ▸ code) (fun g => g.code code)
    have apart := path.elim (fun h => h.symm ▸ pages.apart) (fun g => g.apart pages.apart)
    rw [link]
    exact k _ ⟨⟨kept.text.store_outside apart (.inl above),kept.low⟩,after,
      ⟨probe.aligned,probe.low,pt,siteLow site code⟩,trace,bound,z,path,rfl⟩

end LambekX86Proof.Flat.Stitch
