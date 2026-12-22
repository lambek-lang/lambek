import LambekX86Proof.ValFlatAnchoredRegisters

/-! State at the beginning or end of a site. The saved-register bank
uses the post-prologue RBP, with the caller's RBP in the frame link. -/
namespace LambekX86Proof.Flat.Stitch
open LambekBackend RegAlloc
open _root_.X86 _root_.X86.User _root_.X86.User.Linux RuntimeWP Ctrl

variable {view : ElfView} {l : FlatLayout} {m : MSSAProg} {r : Run view l m} {pt : Point}
  {c : NativeLower.Ctx} {s : MSSAState} {entry a : IntRegs} {v y : V}
  {sp start low stop : Nat} {map : HeapMap} {fn : MSSAFunc} {fr : NativeLower.Frame}
  {rs : List NativeReg} {xs : List Nat} {fp : Footprint}

structure FrameAt (r : Run view l m) (fn : MSSAFunc) (fr : NativeLower.Frame)
    (sp : Nat) (entry : IntRegs) (map : HeapMap) (rs : List NativeReg) (xs : List Nat)
    (s : MSSAState) (a : IntRegs) (v : V) : Prop where
  current : Current r fn fr sp map s v
  abi : Run.ScalarResult fn
  rsp : (a.gpr.get .rsp).toNat = sp
  saved : SavedRel r.fp v fr sp entry a rs
  hidden : Hidden r.fp v fn fr sp (entry.gpr.get .r10)
  regs : RegsRel r.fp v a s.toMSSACore fn fr sp xs

theorem savedBelow (saved : SavedRel fp v fr sp entry a rs)
    (bounds : SavedLayout.Bounds fn fr start low) (below : Below fp v y (sp+low)) :
    SavedRel fp y fr sp entry a rs := by
  intro u cs
  specialize saved u cs
  split at saved
  · rename_i h
    obtain ⟨off,get,read⟩ := saved
    have := (bounds.bank.word _ _ get).2.2
    rw [ite_eq_left h]
    exact ⟨off,get,below (by rw [toBytes8]; omega) read⟩
  rename_i h
  rw [ite_eq_right h]
  exact saved

theorem hiddenBelow {p : U64} (abi : Run.ScalarResult fn) (hidden : Hidden fp v fn fr sp p)
    (bounds : SavedLayout.Bounds fn fr start low) (below : Below fp v y (sp+start)) :
    Hidden fp y fn fr sp p := by
  intro eq
  have pos : 0 < fn.abi.sretBytes := by
    rcases abi with h|h|h <;> first | exact h.2 | rw [eq] at h; contradiction
  have := (bounds.hidden pos).2
  exact below (by rw [toBytes8]; omega) (hidden eq)

theorem FrameAt.spill (old : FrameAt r fn fr sp entry map rs xs s a v)
    (bounds : Spill.Bounds fn fr start low stop)
    (writes : Stores r.fp r.x.frames r.x.rsp (sp-headroom) (sp+low) (sp+stop) v y)
    {ys : List Nat} (regs : RegsRel r.fp y a s.toMSSACore fn fr sp ys) (rip : U64) :
    FrameAt r fn fr sp entry map rs ys s {a with rip} y := by
  have hidden : Below r.fp v y (sp+start) :=
    fun h => writes.keepBelow (Nat.le_trans h (Nat.add_le_add_left bounds.saves.bank.le sp))
  refine ⟨old.current.privateStores bounds writes (by omega) (Nat.le_refl _),old.abi,
    old.rsp,savedBelow old.saved bounds.saves writes.keepBelow,
    hiddenBelow old.abi old.hidden bounds.saves hidden,?_⟩
  intro x mem
  obtain ⟨val,w,loc,get,rel,home,atLoc⟩ := regs x mem
  refine ⟨_,_,_,get,rel,home,?_⟩
  cases loc with
  | reg g => cases g <;> exact atLoc
  | _ => exact atLoc

theorem afterRegs {core : MSSACore} {n : MSSAExpr} {log : List UInt64}
    (regs : RegsRel fp v a core fn fr sp xs) :
    RegsRel fp v a (after s core n log).toMSSACore fn fr sp xs := by
  intro x mem
  obtain ⟨val,w,loc,get,rel,home,atLoc⟩ := regs x mem
  refine ⟨_,_,_,get,rel,home,?_⟩
  cases loc with
  | reg g => cases g <;> exact atLoc
  | spill k cl => cases cl <;> exact atLoc
  | remat q =>
    cases q with
    | staticAddr => exact atLoc
    | roLoad _ addr => cases addr <;> exact atLoc
    | _ => exact atLoc

end LambekX86Proof.Flat.Stitch
