import LambekX86Proof.ValFlatAnchoredSiteSave
import LambekX86Proof.ValFlatTemplatesCtrlRestore

/-! Restore only slots that the current path actually initialized.
A different shrink-wrap region may still lie below the mapped frontier. -/
namespace LambekX86Proof.Flat.Stitch
open LambekBackend RegAlloc
open _root_.X86 _root_.X86.User _root_.X86.User.Linux RuntimeWP Ctrl

variable {m : MSSAProg} {fn : MSSAFunc} {pt : Point} {c : Alu.Context}
  {rs prev : List NativeReg} {fr : NativeLower.Frame} {top : U64} {xs : NativeLower.Code}
  {v : V} {i j lo hi : Nat} {a entry original : IntRegs} {Q : Post}

theorem Shrink.restore (ok : verifySW m = true) (arch : m.arch = .x86_64)
    (member : fn ∈ m.funcs) (site : pt ∈ liveness m.arch fn) (last : pt.terminal = true) :
    Callees (SW.restoredAt fn.shrinkWrap pt) ∧
    SW.restoredAt fn.shrinkWrap pt = (SW.savedAt fn.shrinkWrap pt).reverse := by
  have eq := (verifySW_balanced ok member site).2
  rw [last,ite_eq_left rfl] at eq
  refine ⟨?_,eq⟩
  intro x mem
  rw [eq,List.mem_reverse,SW.savedAt] at mem
  obtain ⟨k,_,hit⟩ := List.mem_flatMap.mp mem
  exact Shrink.atSite ok arch member k _ hit

theorem Listing.Straight.restore (cal : Callees rs) (ok : sequence fr false rs = .ok xs) :
    Listing.Straight xs := by
  induction rs generalizing xs with
  | nil => cases Except.ok.inj ok; exact fun _ h => nomatch h
  | cons x rs ih =>
    obtain ⟨r,n,rest,rfl,_,_,tail,rfl⟩ := head_slot cal ok
    exact (Listing.Linear.straight (xs := NativeLower.slot false (.x86Gpr r) n) rfl).append
      (ih (fun s m => cal s (.tail _ m)) tail)

def Restored (a b entry : IntRegs) (rs : List NativeReg) :=
  (∀ g, ¬CalleeSaved g → b.gpr.get g = a.gpr.get g) ∧
  ∀ r : X86Reg, b.gpr.get (reg r) =
    if NativeReg.x86Gpr r ∈ rs then entry.gpr.get (reg r) else a.gpr.get (reg r)

theorem restoreList (code : Code c.view c.base c.fp v)
    (align : top.toNat % 8 = 0) (low : top.toNat+fr.spec.bytes ≤ 2^47)
    (bounds : SavedLayout.Bounds fn fr lo hi) (cal : Callees rs) (sub : rs ⊆ prev)
    (saved : SavedRel c.fp v fr top.toNat entry original prev)
    (plan : sequence fr false rs = .ok xs) (span : AtCode c i j xs)
    (ip : a.rip = c.pcAt i) (rsp : a.gpr.get .rsp = top)
    (k : ∀ b : IntRegs, b.rip = c.pcAt j → b.gpr.get .rsp = top →
      Restored a b entry rs → c.wp Q b v) : c.wp Q a v := by
  induction rs generalizing i xs a with
  | nil =>
    cases Except.ok.inj plan
    exact k a (span.empty ▸ ip) rsp ⟨fun _ _ => rfl,by intro r; simp⟩
  | cons x rs ih =>
    obtain ⟨r,n,rest,rfl,cs,loc,plan',rfl⟩ := head_slot cal plan
    obtain ⟨mid,head,tail⟩ := cut span
    obtain ⟨_,ins,rfl⟩ := Ctrl.fixed (p := .loadMem .u64 r .rsp n) head rfl rfl
    obtain ⟨_,pad,stop⟩ := bounds.bank.word _ _ loc
    have := bounds.hi
    have pos : (addrAt top n).toNat = top.toNat+n := by
      rw [addrAt,Bits.toNat,Bits.ofInt,Int.ofNat_eq_natCast,BitVec.ofInt_natCast,
        BitVec.toNat_add,BitVec.toNat_ofNat]
      change (top.toNat + n%2^64)%2^64 = _
      omega
    have read := saved r cs
    rw [ite_eq_left (sub (.head _))] at read
    obtain ⟨off,lookup,held⟩ := read
    cases Option.some.inj (loc.symm.trans lookup)
    rw [← pos] at held
    have diff : Gpr.rsp ≠ reg r := by
      intro eq
      rw [← eq] at cs
      simp [CalleeSaved] at cs
    have addr : (addrAt top n).toNat < 2^47 := by omega
    have aligned : (addrAt top n).toNat % 8 = 0 := by omega
    refine .compute (ins.fetch code ip c.ready rfl) fun _ _ _ pl rs' =>
      .loadMem pl rs' (.inr rfl) ?_ addr .b64 aligned held ?_
    · apply WpEnv.scalarAddr_base.trans
      exact congrArg (· + Bits.ofInt 64 (Int.ofNat n)) rsp
    let m := a.set (reg r) (entry.gpr.get (reg r))
    refine ih (a := {m with rip := c.pcAt _}) (fun z hz => cal z (.tail _ hz))
      (fun _ hz => sub (.tail _ hz)) plan' tail rfl ?_ ?_
    · change (a.gpr.set (reg r) _).get .rsp = top
      rw [Table.get_set',ite_eq_right diff,rsp]
    intro b link stack done
    refine k b link stack ⟨?_,?_⟩
    · intro g free
      have ne : g ≠ reg r := fun eq => free (eq.symm ▸ cs)
      exact (done.1 g free).trans ((Table.get_set' ..).trans (ite_eq_right ne))
    intro u
    rw [done.2]
    by_cases mem : NativeReg.x86Gpr u ∈ rs
    · rw [ite_eq_left mem,ite_eq_left (.tail _ mem)]
    rw [ite_eq_right mem]
    change (a.gpr.set (reg r) _).get (reg u) = _
    by_cases eq : u = r
    · subst u; rw [Table.get_set_self,ite_eq_left (.head _)]
    rw [Table.get_set',ite_eq_right (show reg u ≠ reg r from mt toX86Gpr_injective eq),ite_eq_right (by simp [eq,mem])]

end LambekX86Proof.Flat.Stitch
