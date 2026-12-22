import LambekX86Proof.ValFlatTemplatesCtrlFrame
import LambekX86Proof.ValFlatTemplatesRemat

namespace LambekX86Proof.Flat
open LambekBackend hiding Flags
open LambekSpec hiding Instr
open _root_.X86 _root_.X86.User _root_.X86.User.Linux RuntimeWP
open Alu

namespace Ctrl
variable {c : Context} {t u : FileRegs} {f : Flags} {v : V} {Q : Post}
  {i j n dest : Nat} {a : IntRegs} {r : X86Reg}

variable {sp target : U64} {old : List Byte} {ctx : NativeLower.Ctx}
  {kind : MCallTarget} {id : FuncId}

theorem direct_call {rel}
    (span : Span c (some [(5,.rel .call rel)]) i j)
    (addr : address c.view c.layout c.fn i rel = some (Int.ofNat (origin c.view + dest)))
    (code : Code c.view c.base c.fp v) (ip : a.rip = c.pcAt i)
    (low : (c.pcAt dest).toNat < 2^47)
    (slot : Slot c.fp v sp old) (apart : v.kernel.space.Apart) (rsp : a.gpr.get .rsp = sp + 8#64)
    (k : let y := storeAt v sp (c.pcAt j)
         ReturnSlot c.fp y sp (c.pcAt j) →
           c.wp Q {a.set .rsp sp with rip := c.pcAt dest} y) : c.wp Q a v := by
  obtain ⟨len,ins,rfl,site,res⟩ := relSite span ip
  simp only [resolve,addr,bind,pure,Option.bind_eq_some_iff,Option.some.injEq] at res
  obtain ⟨_,rfl,_,_,rfl⟩ := res
  exact invoke c.ready code site (relocated ..) low slot apart rsp k

def Internal (c : Context) (a : IntRegs) (dest : Nat) : MCallTarget → Prop
  | .direct id => c.layout.heap.codeAddrs.lookup id = some (origin c.view + dest)
  | .indirect _ | .closure _ => a.gpr.get .r11 = c.pcAt dest
  | .extern _ => False

theorem call_block {xs}
    (arch : ctx.arch = .x86_64) (lower : NativeLower.callCode ctx kind false = .ok xs)
    (span : AtCode c i j xs) (code : Code c.view c.base c.fp v) (ip : a.rip = c.pcAt i)
    (link : Internal c a dest kind) (low : (c.pcAt dest).toNat < 2^47)
    (slot : Slot c.fp v sp old) (apart : v.kernel.space.Apart) (rsp : a.gpr.get .rsp = sp + 8#64)
    (k : let y := storeAt v sp (c.pcAt j)
         ReturnSlot c.fp y sp (c.pcAt j) →
           c.wp Q {a.set .rsp sp with rip := c.pcAt dest} y) : c.wp Q a v := by
  cases kind with
  | extern => contradiction
  | direct id =>
    unfold NativeLower.callCode at lower
    rw [arch] at lower
    cases Except.ok.inj lower
    apply direct_call (rel := .func id) span _ code ip low slot apart rsp k
    unfold Internal at link
    rw [address,link]; rfl
  | indirect x | closure x =>
    unfold NativeLower.callCode at lower
    rw [arch] at lower
    cases Except.ok.inj lower
    obtain ⟨_,eq,sl,rfl⟩ := span
    cases eq
    have mem := sl [] 3 (.fixed (group .r11 .call)) [] rfl
    exact invokeIndirect c.ready code ⟨c.valid,⟨_,_,c.placed,c.member,mem,rfl⟩,ip⟩
      (g := .r11) link low slot apart rsp k

theorem tailCall_block {xs}
    (arch : ctx.arch = .x86_64) (lower : NativeLower.callCode ctx kind true = .ok xs)
    (span : AtCode c i j xs) (code : Code c.view c.base c.fp v) (ip : a.rip = c.pcAt i)
    (link : Internal c a dest kind) (low : (c.pcAt dest).toNat < 2^47)
    (k : c.wp Q {a with rip := c.pcAt dest} v) : c.wp Q a v := by
  cases kind with
  | extern => contradiction
  | direct id =>
    unfold NativeLower.callCode at lower
    rw [arch] at lower
    cases Except.ok.inj lower
    obtain ⟨len,ins,rfl,site,res⟩ := relSite (op := .jmp) (target := .func id) (n := 5) span ip
    unfold Internal at link
    simp only [resolve,address,link,bind,pure,Option.bind_eq_some_iff,Option.some.injEq] at res
    obtain ⟨_,⟨_,rfl,rfl⟩,_,_,rfl⟩ := res
    exact jump c.ready code site (relocated ..) low k
  | indirect x | closure x =>
    unfold NativeLower.callCode at lower
    rw [arch] at lower
    cases Except.ok.inj lower
    obtain ⟨_,eq,sl,rfl⟩ := span
    cases eq
    have mem := sl [] 3 (.fixed (group .r11 .jmp)) [] rfl
    exact indirectJump c.ready code ⟨c.valid,⟨_,_,c.placed,c.member,mem,rfl⟩,ip⟩
      (g := .r11) link low k

theorem ret_block (span : AtCode c i j (NativeLower.retCode .x86_64))
    (code : Code c.view c.base c.fp v) (ip : a.rip = c.pcAt i)
    (rsp : a.gpr.get .rsp = sp) (slot : ReturnSlot c.fp v sp target)
    (k : c.wp Q {a.set .rsp (sp+8#64) with rip := target} v) : c.wp Q a v := by
  obtain ⟨_,eq,sl,_⟩ := span
  cases eq
  have mem := sl [] 1 (.fixed ret.2) [] rfl
  exact returnTo c.ready code ⟨c.valid,⟨_,_,c.placed,c.member,mem,rfl⟩,ip⟩ rsp slot k

theorem exit_block {src dst x w}
    (init : Initial c.view c.layout c.prog c.base src)
    (reach : MSSAStar ⟨c.prog,WordWidth.w64.maxAddr⟩ src dst)
    (trace : TraceRel v dst.ioLog) (run : dst.status = .running) (expr : dst.expr = .exit x)
    (read : dst.word x = some w) (result : a.gpr.get .rdi = w.toBitVec)
    (span : AtCode c i j (NativeLower.rt .x86_64 "rt_exit" ++ NativeLower.trap .x86_64))
    (code : Code c.view c.base c.fp v) (ip : a.rip = c.pcAt i)
    (low : (c.pcAt 318).toNat < 2^47)
    (slot : Slot c.fp v sp old) (apart : v.kernel.space.Apart) (rsp : a.gpr.get .rsp = sp + 8#64)
    (above : c.base + c.view.baseVaddr + c.view.textBytes.length ≤ sp.toNat)
    (goalEq : c.goal = goal c.view c.layout c.prog c.base) : c.wp Q a v := by
  obtain ⟨_,call,_⟩ := cut span
  refine direct_call (rel := .extern 0 "rt_exit") call rfl code ip low slot apart rsp fun _ => ?_
  unfold Context.wp
  rw [goalEq]
  exact exitFromMSSA (a := {a.set .rsp sp with rip := c.pcAt 318}) (v := storeAt v sp _) init reach trace c.valid c.placed c.ready
    ⟨code.text.store_outside apart (.inl above),code.low⟩ rfl run expr read result Q

theorem trap_block {src dst} (init : Initial c.view c.layout c.prog c.base src)
    (reach : MSSAStar ⟨c.prog,WordWidth.w64.maxAddr⟩ src dst)
    (safe : Safe c.view c.layout c.prog c.base) (run : dst.status = .running)
    (expr : dst.expr = .trap) : c.wp Q a v :=
  False.elim (trapUnreachable init reach safe run expr)

end Ctrl
end LambekX86Proof.Flat
