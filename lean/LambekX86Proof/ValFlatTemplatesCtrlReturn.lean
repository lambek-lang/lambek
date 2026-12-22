import LambekX86Proof.ValFlatTemplatesCtrlRestore

namespace LambekX86Proof.Flat
open LambekBackend hiding Flags
open LambekSpec hiding Instr
open _root_.X86 _root_.X86.User _root_.X86.User.Linux RuntimeWP
open Alu

namespace Ctrl
variable {c : Context} {t u : FileRegs} {f : Flags} {v : V} {Q : Post}
  {i j n dest : Nat} {a : IntRegs} {r : X86Reg}

open LambekBackend.RegAlloc
variable {ctx : NativeLower.Ctx} {rs prev : List NativeReg} {xs : NativeLower.Code}
  {entry b : IntRegs} {fr : NativeLower.Frame} {top : U64} {pt : Point}
  {off site : Nat} {save : Bool}


variable {s : MSSAState} {target : U64}

def KeepsResults (a b : IntRegs) :=
  ∀ r : X86Reg, reg r ≠ .rsp → ¬ CalleeSaved (reg r) → b.gpr.get (reg r) = a.gpr.get (reg r)

theorem return_block
    (frame : FrameRel c.prog c.fp v s.heap ctx.f pt ctx.fr s.stackSlots entry a target)
    (area : SaveArea c ctx.fr (a.gpr.get .rsp) v)
    (exit : pt.terminal = true) (cal : Callees (SW.restoredAt ctx.f.shrinkWrap pt))
    (plan : NativeLower.protect ctx pt.site false = .ok xs)
    (span : AtCode c i j (xs ++ NativeLower.epilogue .x86_64 ctx.fr ++ NativeLower.retCode .x86_64))
    (ip : a.rip = c.pcAt i)
    (k : ∀ b : IntRegs, b.rip = target → b.gpr.get .rsp = entry.gpr.get .rsp + 8#64 →
      KeepsResults a b → PreservesCallee entry b → c.wp Q b v) :
    c.wp Q a v := by
  rw [List.append_assoc] at span
  obtain ⟨mid,load,leave⟩ := cut span
  apply protect_restore frame area exit cal plan load ip
  intro b pos sp restore kept
  have result : KeepsResults a b := by
    intro r _ nc
    have absent : NativeReg.x86Gpr r ∉ SW.restoredAt ctx.f.shrinkWrap pt := by
      intro mem
      obtain ⟨_,eq,hr⟩ := cal _ mem
      cases eq
      exact nc hr
    have eq := restore r
    rw [ite_eq_right absent] at eq
    exact eq
  let bp := a.gpr.get .rbp
  obtain ⟨_,ep,ret⟩ := cut leave
  have aligned := frame.ret.aligned
  have low := frame.ret.low
  refine epilogue_block (bp := bp) (saved := entry.gpr.get .rbp) ep area.code pos ?_ ?_
  · intro link
    obtain ⟨above,read,_⟩ := frame.linked link
    unfold bp
    exact ⟨kept .rbp (.inr (.inl rfl)),by omega,by omega,read⟩
  let z := if ctx.fr.link then
    ((b.set .rsp bp).set .rsp (bp+8#64)).set .rbp (entry.gpr.get .rbp) else b
  have rsp : z.gpr.get .rsp = entry.gpr.get .rsp := by
    unfold z
    split
    · rename_i h
      obtain ⟨above,_⟩ := frame.linked h
      change bp + 8#64 = _
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add]
      change ((a.gpr.get .rbp).toNat+8)%2^64 = _
      rw [above,Nat.mod_eq_of_lt (by omega)]
    · rename_i h
      exact sp.trans (frame.leaf (by simpa using h)).2.1
  refine ret_block (a := {z with rip := c.pcAt _}) ret area.code rfl rsp frame.ret
    (k _ rfl rfl ?_ ?_)
  · intro r ns nc
    have nb : reg r ≠ .rbp := fun h => nc (.inr (.inl h))
    change (z.gpr.set .rsp _).get (reg r) = _
    simp only [Table.get_set',ite_eq_right ns]
    unfold z
    split
    · simp [IntRegs.set,Table.get_set',ns,nb,result r ns nc]
    · exact result r ns nc
  · intro g hg
    have ns : g ≠ .rsp := by rintro rfl; simp [CalleeSaved] at hg
    change (z.gpr.set .rsp _).get g = _
    rw [Table.get_set',ite_eq_right ns]
    have same := kept g hg
    unfold z
    split
    · by_cases eq : g = .rbp
      · subst g; rfl
      simp [IntRegs.set,Table.get_set',eq,ns] at same ⊢
      exact same
    · rename_i h
      rw [same,(frame.leaf (by simpa using h)).2.2]
      simp [IntRegs.set,Table.get_set']
      rintro rfl; rfl

theorem caller_resume {root : U64} {parent : MSSAFrame} {parents}
    (chain : CallersRel c.prog c.fp v s.heap root (parent::parents) entry target)
    (out : PreservesCallee entry b) (sp : b.gpr.get .rsp = entry.gpr.get .rsp + 8#64)
    (low : (entry.gpr.get .rsp).toNat < 2^47) (ip : b.rip = target) :
    ∃ (fn : MSSAFunc) (pt : Point) (fr : NativeLower.Frame) (prior caller : IntRegs) (ret : U64),
      fn.id = parent.funcId ∧ pt.cross = true ∧
      FrameRel c.prog c.fp v s.heap fn pt fr parent.stackSlots prior caller ret ∧
      caller.rip = b.rip ∧ caller.gpr.get .rsp = b.gpr.get .rsp ∧
      RegsRel c.fp v b (suspended s.heap parent) fn fr (b.gpr.get .rsp).toNat pt.through ∧
      CallersRel c.prog c.fp v s.heap root parents prior ret := by
  cases chain with
  | @cons _ _ _ _ caller _ _ fn pt fr id cross frame regs link pos keep rest =>
    have addr : caller.gpr.get .rsp = b.gpr.get .rsp := by
      rw [sp]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add]
      change (caller.gpr.get .rsp).toNat = ((entry.gpr.get .rsp).toNat+8)%2^64
      omega
    refine ⟨fn,pt,fr,_,caller,_,id,cross,frame,link.trans ip.symm,addr,?_,rest⟩
    rw [← addr]
    exact resumeCaller (s := s) c.valid cross frame regs keep out fun _ _ _ _ word => word

theorem main_post {src dst : MSSAState} {w : UInt64} {rest top}
    (init : Initial c.view c.layout c.prog c.base src)
    (reach : MSSAStar ⟨c.prog,WordWidth.w64.maxAddr⟩ src dst)
    (trace : TraceRel v dst.ioLog) (halt : dst.status = .halted (.word w :: rest))
    (code : Code c.view c.base c.fp v) (ip : a.rip = c.pcAt 63)
    (sp : a.gpr.get .rsp = stackAt top 0) (val : a.gpr.get .rax = w.toBitVec) :
    MainPost c.view c.base c.fp top (goal c.view c.layout c.prog c.base) a v :=
  mainReturn init reach trace halt ip sp code val

end Ctrl
end LambekX86Proof.Flat
