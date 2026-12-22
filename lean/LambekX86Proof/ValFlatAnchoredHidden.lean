import LambekX86Proof.ValFlatAnchoredProtect
import LambekX86Proof.ValFlatAnchoredShrink

/-! The entry copy into the hidden slot follows all shrink-wrap stores.
Neither the register shuffle nor a mapped scratch interval is required
to expose the indirect result pointer. -/
namespace LambekX86Proof.Flat.Stitch
open LambekBackend RegAlloc
open _root_.X86 _root_.X86.User _root_.X86.User.Linux RuntimeWP Alu Ctrl

variable {entry a : IntRegs} {fp : Footprint} {v y : V} {fr : NativeLower.Frame}
  {sp : U64} {prev : List NativeReg} {first top cursor lo hi : Nat}
  {fn : MSSAFunc} {start stop : Nat}

theorem Stores.widen {p q : Nat} (s : Stores fp first top cursor lo hi v y)
    (left : p ≤ lo) (right : hi ≤ q) : Stores fp first top cursor p q v y := by
  induction s with
  | refl => exact .refl
  | cons l r head _ ih => exact .cons (Nat.le_trans left l) (Nat.le_trans r right) head ih

theorem savedAbove (saved : SavedRel fp v fr sp.toNat entry a prev)
    (bounds : SavedLayout.Bounds fn fr start stop) (above : Above fp v y (sp.toNat+start)) :
    SavedRel fp y fr sp.toNat entry a prev := by
  intro r cs
  specialize saved r cs
  split at saved
  · rename_i h
    obtain ⟨n,get,pt⟩ := saved
    rw [ite_eq_left h]
    exact ⟨n,get,above (Nat.add_le_add_left (bounds.bank.word _ _ get).1 _) pt⟩
  rename_i h
  rw [ite_eq_right h]
  exact saved

def Hidden (fp : Footprint) (v : V) (fn : MSSAFunc) (fr : NativeLower.Frame)
    (sp : Nat) (w : U64) :=
  fn.abi.returnABI = .sret (.x86Gpr .r10) →
    PointsTo v.kernel.space fp v.mem .read (sp+fr.hidden) w.toBytes

namespace Run
variable {view : ElfView} {l : FlatLayout} {m : MSSAProg} {r : Run view l m} {t : MSSAState}
  {f : FlatFunc} {mem : f ∈ l.funcs} {i j : Nat} {xs : NativeLower.Code} {Q : Post}

def ScalarResult (fn : MSSAFunc) :=
  fn.abi.returnABI = .direct ∨ fn.abi.returnABI = .bare ∨
    fn.abi.returnABI = .sret (.x86Gpr .r10) ∧ 0 < fn.abi.sretBytes

theorem saveHidden (path : Reached view l m r.base t)
    (before : Ambient r.fp r.x.frames r.x.rsp cursor t.ioLog v)
    (code : Code view r.base r.fp v)
    (left : cursor ≤ sp.toNat) (right : sp.toNat + fr.spec.bytes ≤ r.x.rsp)
    (align : sp.toNat % 8 = 0)
    (bounds : SavedLayout.Bounds fn fr start stop)
    (abi : ScalarResult fn)
    (span : AtCode (r.context f mem) i j (hiddenSlot fn fr))
    (ip : a.rip = pc view r.base i) (rsp : a.gpr.get .rsp = sp)
    (k : ∀ y, Stores r.fp r.x.frames r.x.rsp cursor sp.toNat (sp.toNat+start) v y →
      Hidden r.fp y fn fr sp.toNat (a.gpr.get .r10) →
      r.block Q {a with rip := pc view r.base j} y) : r.block Q a v := by
  rcases abi with direct|bare|⟨indirect,pos⟩
  · simp only [hiddenSlot,direct] at span
    rw [span.empty,← ip] at k
    exact k _ .refl (by simp [Hidden,direct])
  · simp only [hiddenSlot,bare] at span
    rw [span.empty,← ip] at k
    exact k _ .refl (by simp [Hidden,bare])
  simp only [hiddenSlot,indirect] at span
  obtain ⟨al,fit⟩ := bounds.hidden pos
  have limit := before.reservation.pages.low
  unfold taskSize pageBytes at limit
  have := bounds.bank.le
  have := bounds.hi
  have eq : (addrAt sp fr.hidden).toNat = sp.toNat+fr.hidden := by
    rw [addrAt,Bits.toNat,Bits.ofInt,Int.ofNat_eq_natCast,BitVec.ofInt_natCast,
      BitVec.toNat_add,BitVec.toNat_ofNat]
    change (sp.toNat + fr.hidden%2^64)%2^64 = _
    omega
  refine storeWord (src := .r10) (off := fr.hidden) path before code span ip
    (by rw [rsp]; omega) (by rw [rsp]; omega) (by rw [rsp]; omega) ?_
  intro z write
  rw [rsp] at write
  refine k _ (.cons (by rw [eq]; omega) (by rw [eq]; omega) write .refl) ?_
  intro _
  rw [← eq]
  exact write.held

theorem saveEntry (path : Reached view l m r.base t)
    (before : Ambient r.fp r.x.frames r.x.rsp cursor t.ioLog v) (guarded : StackGuard v)
    (code : Code view r.base r.fp v)
    (left : cursor ≤ sp.toNat) (right : sp.toNat + fr.spec.bytes ≤ r.x.rsp)
    (below : r.base+view.baseVaddr+view.textBytes.length ≤ sp.toNat)
    (align : sp.toNat % 8 = 0)
    (bounds : SavedLayout.Bounds fn fr start stop)
    (member : fn ∈ m.funcs) (abi : ScalarResult fn)
    (saved : SavedRel r.fp v fr sp.toNat entry a [])
    (plan : NativeLower.protect (initialCtx m fn fr) 0 true = .ok xs)
    (span : AtCode (r.context f mem) i j (xs ++ hiddenSlot fn fr))
    (ip : a.rip = pc view r.base i) (rsp : a.gpr.get .rsp = sp)
    (k : ∀ y, Stores r.fp r.x.frames r.x.rsp cursor sp.toNat (sp.toNat+stop) v y →
      SavedRel r.fp y fr sp.toNat entry a ((fn.shrinkWrap.saves.lookup 0).getD []) →
      Hidden r.fp y fn fr sp.toNat (a.gpr.get .r10) →
      r.block Q {a with rip := pc view r.base j} y) : r.block Q a v := by
  obtain ⟨mid,head,tail⟩ := cut span
  have sw := checkFlatX86_sw r.valid
  have cal := Shrink.atSite sw (checkFlatX86_iff.mp r.valid).1 member 0
  refine saveList path before code left right below align bounds cal
    (Shrink.initial sw member) saved plan head ip rsp ?_
  intro z stores keep
  have cz := stores.code code (Nat.le_trans below (Nat.le_add_right ..))
  refine saveHidden (a := {a with rip := pc view r.base mid}) path
    (stores.ambient before guarded).1 cz left right align bounds abi tail rfl rsp ?_
  intro w last h
  exact k w ((stores.widen (Nat.le_add_right ..) (Nat.le_refl _)).trans
    (last.widen (Nat.le_refl _) (Nat.add_le_add_left bounds.bank.le _)))
    (savedAbove keep bounds last.above) h

end Run
end LambekX86Proof.Flat.Stitch
