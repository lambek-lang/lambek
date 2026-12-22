import LambekX86Proof.ValFlatAnchoredIndirectCall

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

open StackFault

variable {dest : Nat} {site : FlatSite} {c : Alu.Context} {ctx : NativeLower.Ctx}
  {kind : MCallTarget}

theorem indirectSite
    (ins : SiteAt c.view c.prog c.base a site
      (.branch (.callIndirect .tracked .b64 (.reg (.low .r11)))))
    (link : a.gpr.get .r11 = c.pcAt dest)
    (low : (c.pcAt dest).toNat < 2^47)
    (code : Code c.view c.base c.fp v)
    (pages : StackPages c.fp v first top)
    (probe : Probe c.fp v first top p)
    (above : c.base + c.view.baseVaddr + c.view.textBytes.length ≤ p.toNat)
    (rsp : a.gpr.get .rsp = p + 8#64)
    (abort : c.goal.post v.trace (.killed SIGSEGV))
    (k : ∀ y, CallResult c first top v p (c.pcAt (site.off+site.len)) y →
      LinuxBlock c.host.config c.fp c.world c.goal Q (called c a p dest) y) :
    LinuxAttempt c.host.config c.fp c.world c.goal a v
      (LinuxBlock c.host.config c.fp c.world c.goal Q) := by
  have valid := link.symm ▸ low
  have fetch := ins.ins.fetch code ins.here c.ready rfl
  have access : StackAccess c.host.config c.fp c.world c.goal a v p
      (Stored c.fp v first top p (c.pcAt (site.off+site.len))
        {a.set .rsp p with rip := a.gpr.get .r11}) := by
    refine stackAccess_or_fault probe abort fetch ?_ fun _ _ code slot _ k =>
      .compute code fun _ _ _ pl rs =>
        .callIndirect pl rs probe.aligned probe.low rsp slot.write slot.size valid k
    intro env regs o now
    exact StackFault.indirect o probe.aligned probe.low
      ((congrArg (fun b => b.gpr.get .rsp) now).trans rsp)
      (by rw [show regs.gpr.get .r11 = a.gpr.get .r11 from
        congrArg (fun b => b.gpr.get .r11) now]; exact valid)
  refine (LinuxAdvance.ofStackAccess access).thenBlock ?_
  intro b y written
  obtain ⟨after,bound,trace⟩ := pages.stored probe written
  obtain ⟨z,path,rfl,rfl,_,pt⟩ := written
  have kept : Code c.view c.base c.fp z :=
    path.elim (fun h => h.symm ▸ code) (fun g => g.code code)
  have apart := path.elim (fun h => h.symm ▸ pages.apart) (fun g => g.apart pages.apart)
  rw [link]
  exact k _ ⟨⟨kept.text.store_outside apart (.inl above),kept.low⟩,after,
    ⟨probe.aligned,probe.low,pt,siteLow ins code⟩,trace,bound,z,path,rfl⟩

theorem internalCall
    (arch : ctx.arch = .x86_64) (lower : NativeLower.callCode ctx kind false = .ok xs)
    (span : AtCode c i j xs) (code : Code c.view c.base c.fp v) (ip : a.rip = c.pcAt i)
    (link : Internal c a dest kind) (low : (c.pcAt dest).toNat < 2^47)
    (pages : StackPages c.fp v first top) (probe : Probe c.fp v first top p)
    (above : c.base + c.view.baseVaddr + c.view.textBytes.length ≤ p.toNat)
    (rsp : a.gpr.get .rsp = p + 8#64) (abort : c.goal.post v.trace (.killed SIGSEGV))
    (k : ∀ y, CallResult c first top v p (c.pcAt j) y →
      LinuxBlock c.host.config c.fp c.world c.goal Q (called c a p dest) y) :
    LinuxAttempt c.host.config c.fp c.world c.goal a v
      (LinuxBlock c.host.config c.fp c.world c.goal Q) := by
  unfold NativeLower.callCode at lower
  rw [arch] at lower
  cases kind with
  | extern => contradiction
  | direct id =>
    cases Except.ok.inj lower
    unfold Internal at link
    exact directCall (c := c) (rel := .func id) span (by rw [address,link]; rfl)
      code ip low pages probe above rsp abort k
  | indirect | closure =>
    cases Except.ok.inj lower
    obtain ⟨_,eq,sl,rfl⟩ := span
    cases eq
    have mem := sl [] 3 (.fixed (group .r11 .call)) [] rfl
    exact indirectSite (c := c) ⟨c.valid,⟨_,_,c.placed,c.member,mem,rfl⟩,ip⟩
      link low code pages probe above rsp abort k

theorem tailJump
    (arch : ctx.arch = .x86_64) (lower : NativeLower.callCode ctx kind true = .ok xs)
    (span : AtCode c i j xs) (code : Code c.view c.base c.fp v) (ip : a.rip = c.pcAt i)
    (link : Internal c a dest kind) (low : (c.pcAt dest).toNat < 2^47)
    (k : Q {a with rip := c.pcAt dest} v) : Step c.host.config c.fp c.world c.goal a v Q := by
  unfold NativeLower.callCode at lower
  rw [arch] at lower
  cases kind with
  | extern => contradiction
  | direct id =>
    cases Except.ok.inj lower
    obtain ⟨len,ins,rfl,site,res⟩ := relSite (op := .jmp) (target := .func id) (n := 5) span ip
    unfold Internal at link
    simp only [resolve,address,link,bind,pure,Option.bind_eq_some_iff,Option.some.injEq] at res
    obtain ⟨_,⟨_,rfl,rfl⟩,_,_,rfl⟩ := res
    refine .compute (site.ins.fetch code site.here c.ready rfl) fun _ _ _ _ _ => .jmp ?_ ?_
    · rw [relocated]; exact low
    rw [relocated]; exact k
  | indirect | closure =>
    cases Except.ok.inj lower
    obtain ⟨_,eq,sl,rfl⟩ := span
    cases eq
    have mem := sl [] 3 (.fixed (group .r11 .jmp)) [] rfl
    have ins := checkFlatX86_at c.valid c.placed c.member mem rfl
    change a.gpr.get .r11 = c.pcAt dest at link
    rw [← link] at low k
    exact .compute (ins.fetch code ip c.ready rfl) fun _ _ _ _ _ => .jmpIndirect low k

end LambekX86Proof.Flat.Stitch
