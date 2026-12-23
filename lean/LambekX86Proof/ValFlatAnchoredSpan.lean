import LambekX86Proof.ValFlatAnchoredHeader

/-! Locate the save sequence at the PC supplied by Anchored. Empty
frames have no save slots and cannot have a hidden result slot. -/
namespace LambekX86Proof.Flat.Stitch
open LambekBackend NativeLower
open _root_.X86 _root_.X86.User _root_.X86.User.Linux RuntimeWP Ctrl

variable {view : ElfView} {l : FlatLayout} {m : MSSAProg} {r : Run view l m}
  {t : MSSAState} {fn : MSSAFunc} {fr : Frame} {f : FlatFunc} {mem : f ∈ l.funcs}
  {saves : NativeLower.Code} {out : Out} {b : IntRegs} {start stop : Nat}

theorem frameLink {need : Needs} (plan : frame .x86_64 fn need = .ok fr) :
    fr.link = (need.calls || fr.spec.bytes > 0 || fn.abi.stackBytes > 0) := by
  rw [frame] at plan
  dsimp only at plan
  split at plan
  · contradiction
  simp only [pure_bind] at plan
  obtain ⟨_,_,a⟩ := bindResult plan
  obtain ⟨_,_,b⟩ := bindResult a
  obtain ⟨_,_,last⟩ := bindResult b
  split at last
  · contradiction
  cases last
  rfl

theorem SavedLayout.Bounds.empty {rs : List NativeReg} (bounds : SavedLayout.Bounds fn fr start stop)
    (zero : fr.spec.bytes = 0) (cal : Callees rs)
    (save : Ctrl.sequence fr true rs = .ok saves) (abi : Run.ScalarResult fn) :
    saves ++ hiddenSlot fn fr = [] := by
  have := bounds.hi
  have := bounds.bank.le
  cases rs with
  | cons r rs =>
    obtain ⟨_,_,_,_,_,loc,_⟩ := head_slot cal save
    have := (bounds.word loc).2
    omega
  | nil =>
    cases Except.ok.inj save
    rcases abi with direct|bare|⟨_,pos⟩
    · simp [hiddenSlot,direct]
    · simp [hiddenSlot,bare]
    have := (bounds.hidden pos).2
    omega

namespace Run

theorem Main.saveSpan (main : r.Main fn t) (abi : ScalarResult fn)
    (plan : frame m.arch fn (requirements m fn) = .ok fr)
    (spec : f.native.frame = fr.spec)
    (save : protect (initialCtx m fn fr) 0 true = .ok saves)
    (script : NativeLower.expr (initialCtx m fn fr) {} (firstOut fr fn saves) t.expr = .ok out)
    (blocks : f.native.blocks = forwardJumps fn.id (completed out))
    (anchor : Anchored (r.context f mem) b) :
    ∃ i j, b.rip = pc view r.base i ∧
      AtCode (r.context f mem) i j (saves ++ hiddenSlot fn fr) := by
  obtain ⟨i,pre,ip⟩ := anchor
  have arch := (checkFlatX86_iff.mp r.valid).1
  cases on : fr.link with
  | false =>
    rw [arch] at plan
    have link := frameLink plan
    rw [on] at link
    have zero : fr.spec.bytes = 0 := by
      have h := link.symm
      simp only [Bool.or_eq_false_iff,decide_eq_false_iff_not] at h
      omega
    obtain ⟨_,_,bounds⟩ := SavedLayout.extract plan
    have cal := Shrink.atSite (checkFlatX86_sw r.valid) arch
      (List.mem_of_find?_eq_some main.found) 0
    rw [bounds.empty zero cal save abi]
    exact ⟨i,i,ip,[],rfl,fun _ _ _ _ h => by simp at h,rfl⟩
  | true =>
    obtain ⟨rest,tail,eq⟩ := main.firstBlock abi save script blocks
    have assoc := eq
    rw [List.append_assoc] at assoc
    have link := Listing.linkOfPrologue (c := r.context f mem) spec assoc on
    have same : prologue .x86_64 (entryFrame (r.context f mem).fn.native) =
        prologue .x86_64 fr := by
      have h : (r.context f mem).fn.native.frame = fr.spec := spec
      simp only [prologue,entryFrame,h,link,on]
    rw [same] at pre
    obtain ⟨block,_,_,found,_,span⟩ := entryCode (r.context f mem)
    change f.native.blocks = _ at found
    rw [eq] at found
    cases (List.cons.inj found).1
    obtain ⟨_,head,_⟩ := cut span
    obtain ⟨mid,before,saved⟩ := cut head
    cases Listing.uniqueEnd pre before
    exact ⟨_,_,ip,saved⟩

end Run
end LambekX86Proof.Flat.Stitch
