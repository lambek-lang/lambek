import LambekX86Proof.ValFlatAnchoredSaved
import LambekX86Proof.ValFlatAnchoredStores

/-! Execute the actual save list. Each slot is proved separately,
including the case where the list crosses the first unmapped page. -/
namespace LambekX86Proof.Flat.Stitch
open LambekBackend
open _root_.X86 _root_.X86.User _root_.X86.User.Linux RuntimeWP Alu Ctrl

variable {entry a : IntRegs} {fp : Footprint} {v y : V} {fr : NativeLower.Frame}
  {sp : U64} {prev rs : List NativeReg} {first top cursor off : Nat} {src : X86Reg}

theorem savedAfter (saved : SavedRel fp v fr sp.toNat entry a prev)
    (slot : fr.saved.lookup (.x86Gpr src) = some off)
    (fresh : NativeReg.x86Gpr src ∉ prev) (distinct : Distinct fr)
    (eq : (addrAt sp off).toNat = sp.toNat+off)
    (write : StackWrite fp v y first top cursor (addrAt sp off) (a.gpr.get (reg src))) :
    SavedRel fp y fr sp.toNat entry a (prev ++ [.x86Gpr src]) := by
  intro s cs
  specialize saved s cs
  by_cases same : s = src
  · subst s
    rw [ite_eq_right fresh] at saved
    rw [ite_eq_left (by simp)]
    refine ⟨off,slot,?_⟩
    rw [← eq,← saved]
    exact write.held
  have mem : (.x86Gpr s : NativeReg) ∈ prev ++ [.x86Gpr src] ↔ .x86Gpr s ∈ prev := by simp [same]
  simp only [mem]
  split at saved
  · rename_i h
    obtain ⟨n,loc,word⟩ := saved
    rw [ite_eq_left h]
    refine ⟨n,loc,?_⟩
    rcases distinct s src n off loc slot same with le|le
    · exact write.below (by rw [eq,toBytes8]; omega) word
    exact write.above (by rw [eq]; omega) word
  rename_i h
  rw [ite_eq_right h]
  exact saved

namespace Run
variable {view : ElfView} {l : FlatLayout} {m : MSSAProg} {r : Run view l m} {t : MSSAState}
  {f : FlatFunc} {mem : f ∈ l.funcs} {fn : MSSAFunc} {i j start stop : Nat}
  {xs : NativeLower.Code} {Q : Post}

theorem saveList (path : Reached view l m r.base t)
    (before : Ambient r.fp r.x.frames r.x.rsp cursor t.ioLog v)
    (code : Code view r.base r.fp v)
    (lo : cursor ≤ sp.toNat) (hi : sp.toNat + fr.spec.bytes ≤ r.x.rsp)
    (below : r.base+view.baseVaddr+view.textBytes.length ≤ sp.toNat)
    (align : sp.toNat % 8 = 0)
    (bounds : SavedLayout.Bounds fn fr start stop)
    (cal : Callees rs) (nd : (prev ++ rs).Nodup)
    (saved : SavedRel r.fp v fr sp.toNat entry a prev)
    (plan : Ctrl.sequence fr true rs = .ok xs)
    (span : AtCode (r.context f mem) i j xs)
    (ip : a.rip = pc view r.base i) (rsp : a.gpr.get .rsp = sp)
    (k : ∀ y, Stores r.fp r.x.frames r.x.rsp cursor (sp.toNat+start) (sp.toNat+stop) v y →
      SavedRel r.fp y fr sp.toNat entry a (prev ++ rs) →
      r.block Q {a with rip := pc view r.base j} y) : r.block Q a v := by
  induction rs generalizing i xs prev a v with
  | nil =>
    cases Except.ok.inj plan
    rw [List.append_nil,span.empty,← ip] at k
    exact k _ .refl saved
  | cons x rs ih =>
    obtain ⟨src,n,rest,rfl,_,slot,tailPlan,rfl⟩ := head_slot cal plan
    obtain ⟨mid,head,tail⟩ := cut span
    obtain ⟨left,al,right⟩ := bounds.bank.word _ _ slot
    have fits := bounds.hi
    have limit := before.reservation.pages.low
    unfold taskSize pageBytes at limit
    have eq : (addrAt sp n).toNat = sp.toNat+n := by
      rw [addrAt,Bits.toNat,Bits.ofInt,Int.ofNat_eq_natCast,BitVec.ofInt_natCast,
        BitVec.toNat_add,BitVec.toNat_ofNat]
      change (sp.toNat + n%2^64)%2^64 = _
      omega
    have fresh : NativeReg.x86Gpr src ∉ prev := by
      intro hx
      exact (List.pairwise_append.mp nd).2.2 _ hx _ (.head _) rfl
    refine storeWord (src := src) (off := n) path before code head ip
      (by rw [rsp]; omega) (by rw [rsp]; omega) (by rw [rsp]; omega) ?_
    intro z write
    rw [rsp] at write
    have next := savedAfter saved slot fresh bounds.distinct eq write
    refine ih (a := {a with rip := pc view r.base mid}) (before.write write)
      (write.code code (by rw [eq]; omega)) (fun s h => cal s (.tail _ h))
      ?_ next tailPlan tail rfl rsp ?_
    · rw [List.append_assoc]; exact nd
    intro w writes final
    rw [List.append_assoc] at final
    exact k w (.cons (by rw [eq]; omega) (by rw [eq]; omega) write writes) final

end Run
end LambekX86Proof.Flat.Stitch
