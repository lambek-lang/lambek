import LambekX86Proof.ValFlatTemplatesCtrlRoom
import LambekX86Proof.ValFlatTemplatesMemReload

namespace LambekX86Proof.Flat
open LambekBackend hiding Flags
open LambekSpec hiding Instr
open _root_.X86 _root_.X86.User _root_.X86.User.Linux RuntimeWP
open Alu

namespace Ctrl
variable {c : Context} {t u : FileRegs} {f : Flags} {v : V} {Q : Post}
  {i j n dest : Nat} {a : IntRegs} {r : X86Reg}

open LambekBackend.RegAlloc
variable {pt : Point} {ctx : NativeLower.Ctx} {q : MachCond} {s : MSSAState}
  {img : ImageOffsets} {root : U64} {map : HeapMap} {xs : NativeLower.Code}

theorem window (span : AtCode c i j xs) :
    Mem.Window c.view c.prog c.layout c.fn i j xs := by
  obtain ⟨ts,eq,sl,endAt⟩ := span
  obtain ⟨parts,hit,rfl⟩ := Option.map_eq_some_iff.mp eq
  exact ⟨c.valid,c.placed,c.member,parts,hit,sl,endAt.symm⟩

/-- Only allocation facts occur here. Values are recovered from the stack relation. -/
structure Assignments (ctx : NativeLower.Ctx) (pt : Point) (q : MachCond) : Prop where
  home : ctx.h = homes ctx.f
  live : q.uses ⊆ pt.liveIn
  inputs : ∀ x dst, (x,dst) ∈ ctx.ins → x ∈ pt.liveIn ∧ regAt ctx.h x = none ∧
    ∃ r, dst = NativeReg.x86Gpr r ∧ Free r
  unique : (ctx.ins.map Prod.snd).Nodup
  assigned : ∀ x ∈ q.uses, ∃ r, ctx.reg x = .ok (.x86Gpr r) ∧ Free r
  separate : ∀ x ∈ q.uses, ∀ r, regAt ctx.h x = some (.x86Gpr r) →
    ∀ y, (y,NativeReg.x86Gpr r) ∉ ctx.ins

theorem live_word {x}
    (rel : FlatStackRel c.view c.base img c.prog ctx.f pt ctx.fr root c.fp map s a v)
    (live : x ∈ pt.liveIn) :
    ∃ w loc, s.word x = some w ∧ (homes ctx.f)[x]?.join = some loc ∧
      HomeRel c.fp v a s.toMSSACore ctx.fr (a.gpr.get .rsp).toNat w.toBitVec loc := by
  obtain ⟨val,b,loc,atReg,h,home,holds⟩ := rel.regs _ live
  obtain ⟨w,word,rfl⟩ := Option.map_eq_some_iff.mp h
  exact ⟨w,loc,by rw [MSSACore.word,atReg]; exact word,home,holds⟩

theorem reload_block
    (rel : FlatStackRel c.view c.base img c.prog ctx.f pt ctx.fr root c.fp map s a v)
    (aligned : (a.gpr.get .rsp).toNat % 8 = 0)
    (assign : Assignments ctx pt q)
    (syms : Mem.Symbols c.view c.layout c.fn c.base s.toMSSACore)
    (lower : NativeLower.reloads ctx = .ok xs) (span : AtCode c i j xs) (ip : a.rip = c.pcAt i)
    (k : ∀ b : IntRegs, b.rip = c.pcAt j → b.gpr.get .rsp = a.gpr.get .rsp →
      Reads ctx s.toMSSACore b.gpr q → c.wp Q b v) : c.wp Q a v := by
  obtain ⟨entry,ret,frame,_⟩ := rel.stack.frames
  have inputs : Mem.Inputs c.fp v a s.toMSSACore ctx ctx.ins := by
    intro x dst mem
    obtain ⟨live,none,r,rfl,free⟩ := assign.inputs x dst mem
    obtain ⟨w,loc,read,home,holds⟩ := live_word rel live
    refine ⟨r,w,loc,rfl,mt (reg_inj (y := .rsp)).mp free.2.2,read,
      by rw [assign.home,home],?_,?_,holds⟩
    · rintro recipe rfl
      exact scalarHome c.valid frame.member home
    · rintro g rfl
      rw [assign.home,regAt,home] at none
      contradiction
  refine Mem.reloads c.ready rel.code ip syms (Mem.spillSlots (s := s.toMSSACore) frame aligned)
    inputs assign.unique lower (window span) fun b next loaded => k b next ?_ ?_
  · apply loaded.2
    intro x r mem
    obtain ⟨_,_,u,eq,free⟩ := assign.inputs _ _ mem
    cases eq
    exact Ne.symm (mt (reg_inj (y := .rsp)).mp free.2.2)
  intro x use
  obtain ⟨r,rx,free⟩ := assign.assigned x use
  refine ⟨r,rx,free,?_⟩
  unfold NativeLower.Ctx.reg at rx
  cases regHome : regAt ctx.h x with
  | some g =>
    rw [regHome] at rx
    cases Except.ok.inj rx
    have same := loaded.2 (reg r) (by
      intro y z mem eq
      cases reg_inj.mp eq
      exact assign.separate x use r regHome y mem)
    obtain ⟨w,loc,read,home,holds⟩ := live_word rel (assign.live use)
    rw [regAt,assign.home,home] at regHome
    refine ⟨w,read,same.trans ?_⟩
    cases loc <;> first | contradiction | cases Option.some.inj regHome; exact holds
  | none =>
    rw [regHome] at rx
    cases hit : ctx.ins.lookup x with
    | none => simp [hit] at rx
    | some g =>
      simp only [hit,Bool.false_eq_true,↓reduceIte] at rx
      cases Except.ok.inj rx
      apply loaded.1
      obtain ⟨_,_,eq,_⟩ := List.lookup_eq_some_iff.mp hit
      rw [eq]; simp

end Ctrl
end LambekX86Proof.Flat
