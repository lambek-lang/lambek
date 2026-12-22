import LambekX86Proof.ValFlatStitchEntry

/-! Calls use the guard at the address actually written by CALL. The return
PC is the end of the checked site, including relocation and load bias. -/
namespace LambekX86Proof.Flat.Stitch
open LambekBackend
open _root_.X86 _root_.X86.User _root_.X86.User.Linux RuntimeWP Alu Ctrl StackFault

variable {c : Context} {v y : V} {s : MSSAState} {a b : IntRegs} {sp : U64}
  {first top i j dest : Nat} {Q : Post}

def called (c : Context) (a : IntRegs) (sp : U64) (dest : Nat) : IntRegs :=
  {a.set .rsp sp with rip := c.pcAt dest}

structure CallResult (c : Context) (first top : Nat) (v : V) (sp ret : U64) (y : V) : Prop where
  code : Code c.view c.base c.fp y
  stack : StackPages c.fp y first top
  slot : ReturnSlot c.fp y sp ret
  trace : y.trace = v.trace
  above : y.kernel.stack.low * pageBytes ≤ sp.toNat
  written : ∃ z, (z = v ∨ Growth c.fp v z first (pageOf sp)) ∧ y = storeAt z sp ret

theorem callSite {site : FlatSite} {delta : U64}
    (ins : SiteAt c.view c.prog c.base a site (.branch (.call .b64 delta)))
    (target : c.pcAt (site.off+site.len) + delta = c.pcAt dest)
    (low : (c.pcAt dest).toNat < 2^47)
    (code : Code c.view c.base c.fp v)
    (pages : StackPages c.fp v first top)
    (probe : Probe c.fp v first top sp)
    (above : c.base + c.view.baseVaddr + c.view.textBytes.length ≤ sp.toNat)
    (rsp : a.gpr.get .rsp = sp + 8#64)
    (abort : c.goal.post v.trace (.killed SIGSEGV))
    (k : ∀ y, CallResult c first top v sp (c.pcAt (site.off+site.len)) y →
      LinuxBlock c.host.config c.fp c.world c.goal Q (called c a sp dest) y) :
    LinuxAttempt c.host.config c.fp c.world c.goal a v
      (LinuxBlock c.host.config c.fp c.world c.goal Q) := by
  refine (LinuxAdvance.ofStackAccess (call_or_fault probe abort
    (ins.ins.fetch code ins.here c.ready rfl) rsp (target.symm ▸ low))).thenBlock ?_
  intro b y written
  obtain ⟨after,bound,trace⟩ := pages.stored probe written
  obtain ⟨z,path,rfl,rfl,_,pt⟩ := written
  have kept : Code c.view c.base c.fp z :=
    path.elim (fun h => h.symm ▸ code) (fun g => g.code code)
  have apart := path.elim (fun h => h.symm ▸ pages.apart) (fun g => g.apart pages.apart)
  unfold called at k
  rw [← target] at k
  exact k _ ⟨⟨kept.text.store_outside apart (.inl above),kept.low⟩,after,
    ⟨probe.aligned,probe.low,pt,siteLow ins code⟩,trace,bound,z,path,rfl⟩

theorem directCall {rel}
    (span : Span c (some [(5,.rel .call rel)]) i j)
    (addr : address c.view c.layout c.fn i rel = some (Int.ofNat (origin c.view + dest)))
    (code : Code c.view c.base c.fp v) (ip : a.rip = c.pcAt i)
    (low : (c.pcAt dest).toNat < 2^47)
    (pages : StackPages c.fp v first top) (probe : Probe c.fp v first top sp)
    (above : c.base + c.view.baseVaddr + c.view.textBytes.length ≤ sp.toNat)
    (rsp : a.gpr.get .rsp = sp + 8#64)
    (abort : c.goal.post v.trace (.killed SIGSEGV))
    (k : ∀ y, CallResult c first top v sp (c.pcAt j) y →
      LinuxBlock c.host.config c.fp c.world c.goal Q (called c a sp dest) y) :
    LinuxAttempt c.host.config c.fp c.world c.goal a v
      (LinuxBlock c.host.config c.fp c.world c.goal Q) := by
  obtain ⟨len,ins,rfl,site,res⟩ := relSite span ip
  simp only [resolve,addr,bind,pure,Option.bind_eq_some_iff,Option.some.injEq] at res
  obtain ⟨_,rfl,_,_,rfl⟩ := res
  exact callSite (c := c) site (relocated ..) low code pages probe above rsp abort k

theorem exit {x w}
    (path : Reached c.view c.layout c.prog c.base s)
    (trace : TraceRel v s.ioLog) (run : s.status = .running) (expr : s.expr = .exit x)
    (read : s.word x = some w) (result : a.gpr.get .rdi = w.toBitVec)
    (span : AtCode c i j (NativeLower.rt .x86_64 "rt_exit" ++ NativeLower.trap .x86_64))
    (code : Code c.view c.base c.fp v) (ip : a.rip = c.pcAt i)
    (pages : StackPages c.fp v first top) (probe : Probe c.fp v first top sp)
    (above : c.base + c.view.baseVaddr + c.view.textBytes.length ≤ sp.toNat)
    (rsp : a.gpr.get .rsp = sp + 8#64)
    (goalEq : c.goal = goal c.view c.layout c.prog c.base) :
    LinuxAttempt c.host.config c.fp c.world c.goal a v
      (LinuxBlock c.host.config c.fp c.world c.goal Q) := by
  obtain ⟨_,call,_⟩ := cut span
  have low : (c.pcAt 318).toNat < 2^47 := At.low (stubs c.valid c.placed).2.2.number code
  refine directCall (c := c) (dest := 318) (rel := .extern 0 "rt_exit")
    call rfl code ip low pages probe above rsp (goalEq.symm ▸ path.abort trace) ?_
  intro y done
  obtain ⟨src,init,reach⟩ := path.fixed
  have tr : TraceRel y s.ioLog := by unfold TraceRel; rw [done.trace]; exact trace
  rw [goalEq]
  exact .ofBlock (exitFromMSSA (a := called c a sp 318) init reach tr c.valid c.placed c.ready done.code
    rfl run expr read result Q)

theorem returnMain {x xs ports word words}
    (path : Reached c.view c.layout c.prog c.base s)
    (trace : TraceRel v s.ioLog) (run : s.status = .running)
    (expr : s.expr = .ret (x :: xs) ports) (empty : s.stackSlots = [])
    (root : s.callStack = []) (head : s.word x = some word) (tail : xs.mapM s.word = some words)
    (result : a.gpr.get .rax = word.toBitVec)
    (span : AtCode c i j (NativeLower.retCode .x86_64))
    (code : Code c.view c.base c.fp v) (ip : a.rip = c.pcAt i)
    (rsp : a.gpr.get .rsp = sp) (up : sp + 8#64 = stackAt top 0)
    (slot : ReturnSlot c.fp v sp (c.pcAt 63)) :
    LinuxAttempt c.host.config c.fp c.world c.goal a v
      (LinuxBlock c.host.config c.fp c.world c.goal
        (MainPost c.view c.base c.fp top (goal c.view c.layout c.prog c.base))) := by
  obtain ⟨src,init,reach⟩ := path.fixed
  obtain ⟨_,eq,sl,_⟩ := span
  cases eq
  have mem := sl [] 1 (.fixed ret.2) [] rfl
  have ins := checkFlatX86_at c.valid c.placed c.member mem rfl
  refine LinuxAttempt.ofStep (.compute (ins.fetch code ip c.ready rfl) fun _ _ _ pl rs =>
    .ret pl rs slot.aligned slot.low rsp slot.held slot.valid (.done ?_))
  exact returnFromMSSA (a := {a.set .rsp (sp+8#64) with rip := c.pcAt 63})
    init reach trace run expr empty root head tail rfl up code result

end LambekX86Proof.Flat.Stitch
