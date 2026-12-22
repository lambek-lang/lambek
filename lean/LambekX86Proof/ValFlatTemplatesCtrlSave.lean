import LambekX86Proof.ValFlatTemplatesCtrlProtect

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


def Distinct (fr : NativeLower.Frame) :=
  ∀ r s n m, fr.saved.lookup (.x86Gpr r) = some n → fr.saved.lookup (.x86Gpr s) = some m →
    r ≠ s → n+8 ≤ m ∨ m+8 ≤ n

theorem saved_push (area : SaveArea c fr top v)
    (saved : SavedRel c.fp v fr top.toNat entry a prev)
    (slot : fr.saved.lookup (.x86Gpr r) = some off)
    (fresh : NativeReg.x86Gpr r ∉ prev) (distinct : Distinct fr) :
    SavedRel c.fp (storeAt v (addrAt top off) (a.gpr.get (reg r))) fr top.toNat
      entry a (prev ++ [.x86Gpr r]) := by
  obtain ⟨eq,_,room⟩ := area.slot slot
  intro s cs
  specialize saved s cs
  by_cases same : s = r
  · subst s
    rw [ite_eq_right fresh] at saved
    rw [ite_eq_left (by simp)]
    refine ⟨off,slot,?_⟩
    rw [← eq,← saved]
    exact room.saved area.apart _
  have mem : (.x86Gpr s : NativeReg) ∈ prev ++ [.x86Gpr r] ↔ .x86Gpr s ∈ prev := by simp [same]
  simp only [mem]
  split at saved
  · rename_i h
    obtain ⟨n,loc,word⟩ := saved
    rw [ite_eq_left h]
    refine ⟨n,loc,word.store_outside area.apart ?_⟩
    have := distinct s r n off loc slot same
    rw [eq,toBytes8,toBytes8]; omega
  · rename_i h; rw [ite_eq_right h]; exact saved

theorem save_sequence (area : SaveArea c fr top v) (distinct : Distinct fr)
    (cal : Callees rs) (nd : (prev ++ rs).Nodup) (saved : SavedRel c.fp v fr top.toNat entry a prev)
    (plan : sequence fr true rs = .ok xs) (span : AtCode c i j xs)
    (ip : a.rip = c.pcAt i) (sp : a.gpr.get .rsp = top)
    (k : ∀ y, SaveArea c fr top y → SavedRel c.fp y fr top.toNat entry a (prev ++ rs) →
      c.wp Q {a with rip := c.pcAt j} y) : c.wp Q a v := by
  induction rs generalizing i xs prev a v with
  | nil =>
    cases Except.ok.inj plan
    rw [List.append_nil,span.empty,← ip] at k
    exact k _ area saved
  | cons x rs ih =>
    obtain ⟨r,n,rest,rfl,_cs,loc,plan',rfl⟩ := head_slot cal plan
    obtain ⟨mid,head,tail⟩ := cut span
    obtain ⟨_,ins,rfl⟩ := fixed (p := .storeMem .u64 .rsp n r) head rfl rfl
    obtain ⟨_,_,slot⟩ := area.slot loc
    have fresh : NativeReg.x86Gpr r ∉ prev := by
      intro hx
      exact (List.pairwise_append.mp nd).2.2 _ hx _ (.head _) rfl
    have next := saved_push area saved loc fresh distinct
    refine .compute (ins.fetch area.code ip c.ready rfl) fun _ _ _ pl rs' =>
      .storeMem pl rs' (.inr rfl) ?_ slot.low .b64 (.reg (.low (reg r))) slot.aligned
        slot.write slot.size ?_
    · apply WpEnv.scalarAddr_base.trans
      exact congrArg (· + Bits.ofInt 64 (Int.ofNat n)) sp
    refine ih (a := {a with rip := c.pcAt _}) (area.write loc (a.gpr.get (reg r)))
      (fun z hz => cal z (.tail _ hz)) ?_ next plan' tail rfl sp ?_
    · rw [List.append_assoc]; exact nd
    · rw [List.append_assoc]; exact k

theorem protect_save {prevSites : List Nat} (area : SaveArea c ctx.fr top v) (distinct : Distinct ctx.fr)
    (region : pt.regions = pt.site :: prevSites)
    (prior : prev = prevSites.reverse.flatMap fun i => (ctx.f.shrinkWrap.saves.lookup i).getD [])
    (cal : Callees ((ctx.f.shrinkWrap.saves.lookup pt.site).getD []))
    (nd : (SW.savedAt ctx.f.shrinkWrap pt).Nodup)
    (saved : SavedRel c.fp v ctx.fr top.toNat entry a prev)
    (plan : NativeLower.protect ctx pt.site true = .ok xs) (span : AtCode c i j xs)
    (ip : a.rip = c.pcAt i) (sp : a.gpr.get .rsp = top)
    (k : ∀ y, SaveArea c ctx.fr top y →
      SavedRel c.fp y ctx.fr top.toNat entry a (SW.savedAt ctx.f.shrinkWrap pt) →
      c.wp Q {a with rip := c.pcAt j} y) : c.wp Q a v := by
  simp only [SW.savedAt,region,List.reverse_cons,List.flatMap_append,List.flatMap_cons,
    List.flatMap_nil,List.append_nil,← prior] at nd k
  exact save_sequence area distinct cal nd saved plan span ip sp k

end Ctrl
end LambekX86Proof.Flat
