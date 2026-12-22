import LambekX86Proof.ValFlatTemplatesCtrlSave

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


private theorem restore_cons {w : U64} {mid : IntRegs}
    (loc : fr.saved.lookup (.x86Gpr r) = some off)
    (held : PointsTo v.kernel.space c.fp v.mem .read (top.toNat+off) w.toBytes)
    (write : mid.gpr = a.gpr.set (reg r) w)
    (rest : RestoreSlots c.fp v fr top.toNat mid b rs) :
    RestoreSlots c.fp v fr top.toNat a b (.x86Gpr r::rs) := by
  intro s
  specialize rest s
  by_cases mem : NativeReg.x86Gpr s ∈ rs
  · rw [ite_eq_left mem] at rest
    rw [ite_eq_left (.tail _ mem)]
    exact rest
  rw [ite_eq_right mem,write] at rest
  by_cases same : s = r
  · subst s
    rw [ite_eq_left (.head _)]
    intro n atSlot val read
    cases Option.some.inj (loc.symm.trans atSlot)
    change b.gpr.get (reg r) = (a.gpr.set (reg r) w).get (reg r) at rest
    rw [Table.get_set_self] at rest
    exact rest.trans (uniqueWord held read)
  rw [ite_eq_right (by simp [same,mem])]
  have diff : toX86Gpr s ≠ reg r := mt toX86Gpr_injective same
  rw [Table.get_set',ite_eq_right diff] at rest
  exact rest

theorem restore_sequence {original : IntRegs}
    (area : SaveArea c fr top v) (cal : Callees rs) (subset : rs ⊆ prev)
    (saved : SavedRel c.fp v fr top.toNat entry original prev)
    (plan : sequence fr false rs = .ok xs) (span : AtCode c i j xs)
    (ip : a.rip = c.pcAt i) (sp : a.gpr.get .rsp = top)
    (k : ∀ b : IntRegs, b.rip = c.pcAt j → b.gpr.get .rsp = top →
      RestoreSlots c.fp v fr top.toNat a b rs → c.wp Q b v) : c.wp Q a v := by
  induction rs generalizing i xs a with
  | nil =>
    cases Except.ok.inj plan
    exact k a (span.empty ▸ ip) sp (by intro s; simp)
  | cons x rs ih =>
    obtain ⟨r,n,rest,rfl,cs,loc,plan',rfl⟩ := head_slot cal plan
    obtain ⟨mid,head,tail⟩ := cut span
    obtain ⟨_,ins,rfl⟩ := fixed (p := .loadMem .u64 r .rsp n) head rfl rfl
    obtain ⟨pos,_,slot⟩ := area.slot loc
    have read := saved r cs
    rw [ite_eq_left (subset (.head _))] at read
    obtain ⟨off,lookup,held⟩ := read
    cases Option.some.inj (loc.symm.trans lookup)
    have word := held
    rw [← pos] at word
    have diff : Gpr.rsp ≠ reg r := by
      intro eq
      rw [← eq] at cs
      simp [CalleeSaved] at cs
    refine .compute (ins.fetch area.code ip c.ready rfl) fun _ _ _ pl rs' =>
      .loadMem pl rs' (.inr rfl) ?_ slot.low .b64 slot.aligned word ?_
    · apply WpEnv.scalarAddr_base.trans
      exact congrArg (· + Bits.ofInt 64 (Int.ofNat n)) sp
    let m := a.set (reg r) (entry.gpr.get (reg r))
    refine ih (a := {m with rip := c.pcAt _}) (fun z hz => cal z (.tail _ hz))
      (fun _ hz => subset (.tail _ hz)) plan' tail rfl ?_ ?_
    · change (a.gpr.set (reg r) _).get .rsp = top
      rw [Table.get_set',ite_eq_right diff,sp]
    · exact fun b link rsp restore => k b link rsp (restore_cons loc held rfl restore)

theorem protect_restore {h slots target}
    (frame : FrameRel c.prog c.fp v h ctx.f pt ctx.fr slots entry a target)
    (area : SaveArea c ctx.fr (a.gpr.get .rsp) v)
    (exit : pt.terminal = true) (cal : Callees (SW.restoredAt ctx.f.shrinkWrap pt))
    (plan : NativeLower.protect ctx pt.site false = .ok xs) (span : AtCode c i j xs)
    (ip : a.rip = c.pcAt i)
    (k : ∀ b : IntRegs, b.rip = c.pcAt j → b.gpr.get .rsp = a.gpr.get .rsp →
      RestoreSlots c.fp v ctx.fr (a.gpr.get .rsp).toNat a b (SW.restoredAt ctx.f.shrinkWrap pt) →
      PreservesCallee (entry.set .rbp (a.gpr.get .rbp)) b → c.wp Q b v) : c.wp Q a v := by
  have sw := checkFlatX86_sw c.valid
  have eq := (verifySW_balanced sw frame.member frame.point).2
  rw [exit,ite_eq_left rfl] at eq
  refine restore_sequence area cal ?_ frame.saved plan span ip rfl fun b link rsp restore =>
    k b link rsp restore (shrinkWrap_callee_preserved sw frame.member frame.point exit frame.saved restore)
  rw [eq]
  exact fun _ h => List.mem_reverse.mp h

end Ctrl
end LambekX86Proof.Flat
