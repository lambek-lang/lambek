import LambekX86Proof.ValFlatAnchoredOutput
import LambekX86Proof.ValFlatAnchoredPrivate

/-! Commit one produced word to its home, preserving live-throughs even
on first touch of a pending spill slot. -/
namespace LambekX86Proof.Flat.Stitch
open LambekBackend RegAlloc LambekSpec
open _root_.X86 _root_.X86.User _root_.X86.User.Linux RuntimeWP Ctrl

variable {view : ElfView} {l : FlatLayout} {m : MSSAProg} {r : Run view l m} {t : MSSAState}
  {f : FlatFunc} {mem : f ∈ l.funcs} {a : IntRegs} {v y : V} {i j cursor off : Nat}
  {src : X86Reg} {Q : Post} {fn : MSSAFunc} {fr : NativeLower.Frame}
  {pt : Point} {d start low stop k sp : Nat} {w : U64} {xs : NativeLower.Code}

theorem extendLive (defs : pt.defs = [d])
    (regs : RegsRel r.fp v a t.toMSSACore fn fr sp pt.through)
    (value : t.word d = some (UInt64.ofBitVec w)) {loc : AllocLoc}
    (home : (homes fn)[d]?.join = some loc)
    (held : HomeRel r.fp v a t.toMSSACore fr sp w loc) :
    RegsRel r.fp v a t.toMSSACore fn fr sp pt.liveOut := by
  intro x hit
  by_cases eq : x = d
  · subst x
    obtain ⟨z,get,bits⟩ := Option.bind_eq_some_iff.mp value
    exact ⟨z,w,loc,get,by simp [ValRel,bits],home,held⟩
  exact regs x (List.mem_filter.mpr ⟨hit,by simp [defs,eq]⟩)

theorem Spill.Patch.live {ww : SimdWidth}
    (patch : Spill.Patch r.fp r.x.frames r.x.rsp cursor fr sp k w v y)
    (member : fn ∈ m.funcs) (site : pt ∈ liveness m.arch fn)
    (defs : pt.defs = [d]) (layout : SpillLayout fr)
    (home : (homes fn)[d]?.join = some (.spill k .gpr ww))
    (regs : RegsRel r.fp v a t.toMSSACore fn fr sp pt.through) :
    RegsRel r.fp y a t.toMSSACore fn fr sp pt.through := by
  intro x hit
  obtain ⟨val,u,loc,find,bits,hw,atLoc⟩ := regs x hit
  refine ⟨val,u,loc,find,bits,hw,patch.preserved layout atLoc ?_⟩
  have ne : d ≠ x := by
    intro eq
    subst x
    have := (List.mem_filter.mp hit).2
    simp [defs] at this
  have sep := checkAlloc_no_interference (checkFlatX86_alloc r.valid) member site
    (xs := pt.defs ++ pt.through) (.tail _ (.tail _ (.head _)))
    (List.mem_append_left _ (by simp [defs])) (List.mem_append_right _ hit) ne
  rintro i cl size rfl
  simpa [V4.separate,home,hw] using sep

theorem Run.saveOne (path : Reached view l m r.base t)
    (before : Ambient r.fp r.x.frames r.x.rsp cursor t.ioLog v)
    (code : Code view r.base r.fp v)
    (span : AtCode (r.context f mem) i j xs)
    (ip : a.rip = pc view r.base i) (rsp : (a.gpr.get .rsp).toNat = sp)
    (lo : cursor ≤ sp) (hi : sp + fr.spec.bytes ≤ r.x.rsp) (align : sp % 8 = 0)
    (member : fn ∈ m.funcs) (site : pt ∈ liveness m.arch fn)
    (defs : pt.defs = [d]) (bounds : Spill.Bounds fn fr start low stop)
    (out : Hint.Output fn fr d src xs)
    (regs : RegsRel r.fp v a t.toMSSACore fn fr sp pt.through)
    (value : t.word d = some (UInt64.ofBitVec w)) (phys : a.gpr.get (reg src) = w)
    (remat : ∀ q, (homes fn)[d]?.join = some (.remat q) →
      (recipe t.toMSSACore q).map UInt64.toBitVec = some w)
    (next : ∀ z, Stores r.fp r.x.frames r.x.rsp cursor (sp+low) (sp+stop) v z →
      RegsRel r.fp z a t.toMSSACore fn fr sp pt.liveOut →
      r.block Q {a with rip := pc view r.base j} z) : r.block Q a v := by
  cases out with
  | resident home =>
    rw [span.empty,← ip] at next
    exact next _ .refl (extendLive defs regs value home phys)
  | remat q home =>
    rw [span.empty,← ip] at next
    exact next _ .refl (extendLive defs regs value home (remat q home))
  | spill k n ww home slot =>
    obtain ⟨_,pad,room⟩ := bounds.bank.word _ _ slot
    have fits := bounds.hi
    refine storeWord (src := src) (off := n) path before code span ip
      (by omega) (by omega) (by omega) ?_
    intro z write
    rw [phys] at write
    have patch : Spill.Patch r.fp r.x.frames r.x.rsp cursor fr sp k w v z := by
      refine ⟨n,_,slot,?_,write⟩
      have limit := before.reservation.pages.low
      unfold taskSize pageBytes at limit
      rw [addrAt,Bits.toNat,Bits.ofInt,Int.ofNat_eq_natCast,BitVec.ofInt_natCast,
        BitVec.toNat_add,BitVec.toNat_ofNat]
      change ((a.gpr.get .rsp).toNat + n%2^64)%2^64 = _
      omega
    exact next z (patch.stores bounds) (extendLive defs
      (patch.live member site defs bounds.bank.separate home regs) value home patch.result)

end LambekX86Proof.Flat.Stitch
