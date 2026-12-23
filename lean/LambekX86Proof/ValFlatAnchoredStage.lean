import LambekX86Proof.ValFlatAnchoredStaging

namespace LambekX86Proof.Flat.Stitch.Spill
open LambekBackend NativeLower RegAlloc

structure Stage (fn : MSSAFunc) (fr : Frame) (req : Needs) (start low stop limit : Nat) : Prop where
  spill : Bounds fn fr start low stop
  full : Bounds fn fr start low limit
  front : Front req req.outgoing fr.target fr.temp fr.hidden start
  order : stop ≤ limit
  separate : stop ≤ fr.stage
  aligned : fr.stage % 8 = 0
  same : fr.result = fr.stage
  room : 0 < max req.results req.stage → fr.stage + max req.results req.stage ≤ limit

private theorem floor {xs : Colours} {s z : LocalLayout.State} {base : Nat}
    (run : forIn xs s LocalLayout.place = .ok z)
    (init : ∀ k off, s.2.lookup k = some off → base ≤ off) (low : base ≤ s.1.bytes) :
    ∀ k off, z.2.lookup k = some off → base ≤ off := by
  induction xs generalizing s with
  | nil => rw [List.forIn_nil] at run; cases run; exact init
  | cons x xs ih =>
    obtain ⟨k,n,a⟩ := x
    obtain ⟨pow,rest⟩ := LocalLayout.cons run
    have bound := Nat.le_trans low (Alu.align_ge _ a (bne_iff_ne.mp (Bool.and_eq_true_iff.mp pow).1))
    refine ih rest ?_ (Nat.le_trans bound (Nat.le_add_right ..))
    intro j off hit
    simp only [List.lookup] at hit
    split at hit
    · cases hit; exact bound
    exact init _ _ hit

private theorem window (b : NativeFrame) (req : Needs) (shared : Shared req) :
    let n := max req.results req.stage
    let a := max req.resultAlign 16
    let z := reserve b (max req.results (if req.packet == 0 then req.stage else req.packet)) a
    let s := if req.packet == 0 then (z.1,z.2) else reserve z.1 req.stage 16
    b.bytes ≤ s.2 ∧ b.bytes ≤ s.1.bytes ∧ s.2 % 8 = 0 ∧ z.2 = s.2 ∧
      (0 < n → s.2+n ≤ s.1.bytes) := by
  have div : max req.resultAlign 16 % 8 = 0 := by have := shared.2; omega
  obtain ⟨base,high,room,pad⟩ := place b (max req.results req.stage)
    (max req.resultAlign 16) (by omega)
  simp only [shared.1,beq_self_eq_true,↓reduceIte]
  exact ⟨base,high,Nat.mod_eq_zero_of_dvd (Nat.dvd_trans (Nat.dvd_of_mod_eq_zero div)
    (Nat.dvd_of_mod_eq_zero pad)),True.intro,fun pos => Nat.le_of_eq (room (Nat.ne_of_gt pos))⟩

theorem layout {req : Needs} {fn : MSSAFunc} {fr : Frame}
    (words : Words fn.spillLayout) (common : Shared req)
    (plan : frame .x86_64 fn req = .ok fr) :
    ∃ start low stop limit, Stage fn fr req start low stop limit := by
  rw [frame] at plan
  dsimp only at plan
  split at plan
  · contradiction
  simp only [pure_bind] at plan
  obtain ⟨a,save,b⟩ := Alu.bindOk plan
  obtain ⟨b',spill,d⟩ := Alu.bindOk b
  obtain ⟨l,stack,last⟩ := Alu.bindOk d
  clear plan b d
  split at last
  · contradiction
  cases last
  have inv := bank (base := a.1.bytes) ⟨Nat.le_refl _,by simp,by simp⟩ words spill
  obtain ⟨base,high,pad,same,room⟩ := window b'.1 req common
  have sep : ∀ s : LocalLayout.State, forIn req.stack s LocalLayout.place = .ok l →
      s.2 = [] → s.1.bytes ≤ alignUp l.1.bytes 16 ∧
        ∀ k off, l.2.lookup k = some off → s.1.bytes ≤ off := by
    intro s run empty
    refine ⟨Nat.le_trans (LocalLayout.monotone run).1
      (Alu.align_ge _ _ (by decide)),floor run ?_ (Nat.le_refl _)⟩
    simp [empty]
  have result := sep _ stack rfl
  have full := Nat.le_trans (Alu.reserve_ge _ _ _ (by simp [align0,ArchId.stackAlign])) result.1
  have right := Nat.le_trans high full
  have within := Nat.le_trans inv.le right
  refine ⟨_,_,_,_,⟨⟨⟨SavedLayout.bank save,within,fun h => SavedLayout.hidden h⟩,
      inv,right,fun k n hit => Nat.le_trans high ?_⟩,
    ⟨⟨SavedLayout.bank save,within,fun h => SavedLayout.hidden h⟩,
      ⟨Nat.le_trans inv.le high,?_,inv.separate⟩,full,?_⟩,
    front req _ (initial req _) _ _ (large req fn _ _),high,base,pad,same,room⟩⟩
  · exact Nat.le_trans (Alu.reserve_ge _ _ _ (by simp [align0,ArchId.stackAlign]))
      (result.2 _ _ hit)
  · intro i n hit
    obtain ⟨lo,al,hi⟩ := inv.word i n hit
    exact ⟨lo,al,Nat.le_trans hi high⟩
  intro k n hit
  exact Nat.le_trans (Alu.reserve_ge _ _ _ (by simp [align0,ArchId.stackAlign]))
    (result.2 _ _ hit)

theorem stage {view : ElfView} {fn : MSSAFunc} {m : MSSAProg} {fr : Frame}
    (ok : checkFlatX86 view m = true) (member : fn ∈ m.funcs)
    (plan : frame m.arch fn (requirements m fn) = .ok fr) :
    ∃ start low stop limit, Stage fn fr (requirements m fn) start low stop limit := by
  rw [(checkFlatX86_iff.mp ok).1] at plan
  exact layout (size ok member) (shared ok member) plan

end LambekX86Proof.Flat.Stitch.Spill
