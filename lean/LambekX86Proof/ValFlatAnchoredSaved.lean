import LambekX86Proof.ValFlatAnchoredOrigin
import LambekX86Proof.ValFlatTemplatesCtrlSave

/-! Frame layout for the hidden result pointer and shrink-wrapped registers.
The end of the save bank is also a lower bound for every spill. -/
namespace LambekX86Proof.Flat.Stitch
open LambekBackend NativeLower Alu

namespace SavedLayout

abbrev Saved := List (NativeReg × Nat)
abbrev State := NativeFrame × Saved

structure Bank (base stop : Nat) (rs : Saved) : Prop where
  le : base ≤ stop
  word : ∀ r n, rs.lookup r = some n → base ≤ n ∧ n % 8 = 0 ∧ n+8 ≤ stop
  sep : ∀ r n s m, rs.lookup r = some n → rs.lookup s = some m →
    r ≠ s → n+8 ≤ m ∨ m+8 ≤ n

variable {base stop n m : Nat} {rs : Saved} {r : NativeReg} {s : NativeFrame}
  {fn : MSSAFunc} {fr : Frame} {needs : Needs}

theorem Bank.cons (bank : Bank base stop rs) (lo : stop ≤ n) (al : n % 8 = 0)
    (hi : n+8 ≤ m) : Bank base m ((r,n)::rs) := by
  refine ⟨Nat.le_trans bank.le (by omega),?_,?_⟩
  · intro x k h
    simp only [List.lookup] at h
    split at h
    · cases h; exact ⟨Nat.le_trans bank.le lo,al,hi⟩
    obtain ⟨a,b,c⟩ := bank.word _ _ h
    exact ⟨a,b,by omega⟩
  intro x i y j left right ne
  simp only [List.lookup] at left right
  split at left <;> split at right
  · simp_all [ne_eq]
  · cases left
    exact .inr (Nat.le_trans (bank.word _ _ right).2.2 lo)
  · cases right
    exact .inl (Nat.le_trans (bank.word _ _ left).2.2 lo)
  exact bank.sep _ _ _ _ left right ne

def add (reg : NativeReg) (st : State) : Except String (ForInStep State) :=
  let size := if reg.bank == .vec then 16 else 8
  let (next,n) := reserve st.1 size size
  .ok (.yield (next,(reg,n)::st.2))

theorem bank {regs : List NativeReg} {out : State}
    (run : forIn regs (s,[]) add = .ok out) :
    Bank s.bytes out.1.bytes out.2 := by
  refine loopInvariant run (fun t => Bank s.bytes t.1.bytes t.2)
    ⟨Nat.le_refl _,by simp,by simp⟩ ?_
  intro reg t u old h
  unfold add at h
  by_cases vec : reg.bank == .vec
  · simp only [vec,↓reduceIte] at h
    cases h
    refine old.cons (align_ge _ 16 (by decide)) ?_ ?_
    · simp [reserve,alignUp]; omega
    · simp [reserve]
  simp only [ite_eq_right vec] at h
  cases h
  refine old.cons (align_ge _ 8 (by decide)) ?_ ?_
  · simp [reserve,alignUp]
  · simp [reserve]

structure Bounds (fn : MSSAFunc) (fr : Frame) (start stop : Nat) : Prop where
  bank : Bank start stop fr.saved
  hi : stop ≤ fr.spec.bytes
  hidden : 0 < fn.abi.sretBytes → fr.hidden % 8 = 0 ∧ fr.hidden+8 ≤ start

theorem hidden {b : NativeFrame} {size : Nat}
    (pos : 0 < size) :
    let t := reserve b (if size > 0 then 8 else 0) 8
    t.2 % 8 = 0 ∧ t.2+8 ≤ (reserve t.1 0 8).1.bytes := by
  simp [reserve,alignUp,pos]

theorem extract (plan : frame .x86_64 fn needs = .ok fr) :
    ∃ start stop, Bounds fn fr start stop := by
  rw [frame] at plan
  dsimp only at plan
  split at plan
  · contradiction
  simp only [pure_bind] at plan
  obtain ⟨a,save,b⟩ := bindOk plan
  obtain ⟨b',spill,d⟩ := bindOk b
  obtain ⟨l,stack,last⟩ := bindOk d
  clear plan b d
  split at last
  · contradiction
  cases last
  have grow : a.1.bytes ≤ b'.1.bytes := by
    refine loopInvariant spill (fun s => a.1.bytes ≤ s.1.bytes) (Nat.le_refl _) ?_
    intro x y u prev eq
    cases eq
    exact Nat.le_trans prev (reserve_ge _ _ _ id)
  have tail : b'.1.bytes ≤ l.1.bytes := by
    refine loopInvariant stack (fun s => b'.1.bytes ≤ s.1.bytes) ?_ ?_
    · apply Nat.le_trans _ (reserve_ge _ _ _ (by simp [align0,ArchId.stackAlign]))
      split
      · exact reserve_ge _ _ _ (by simp [align0,ArchId.stackAlign])
      · exact Nat.le_trans (reserve_ge _ _ _ (by simp [align0,ArchId.stackAlign]))
          (reserve_ge _ _ _ (by simp [align0,ArchId.stackAlign]))
    · intro x y u prev eq
      split at eq
      · contradiction
      rename_i ok
      cases eq
      exact Nat.le_trans prev (reserve_ge _ _ _ (by simp at ok; exact fun h => False.elim (ok.1 h)))
  refine ⟨_,_,⟨bank save,Nat.le_trans (Nat.le_trans grow tail) (align_ge _ 16 (by decide)),?_⟩⟩
  intro pos
  exact hidden pos

theorem Bounds.distinct (b : Bounds fn fr base stop) : Ctrl.Distinct fr :=
  fun _ _ _ _ l r ne => b.bank.sep _ _ _ _ l r (fun eq => ne (NativeReg.x86Gpr.inj eq))

theorem Bounds.word (b : Bounds fn fr base stop) (get : fr.saved.lookup r = some n) :
    n % 8 = 0 ∧ n+8 ≤ fr.spec.bytes :=
  ⟨(b.bank.word _ _ get).2.1,Nat.le_trans (b.bank.word _ _ get).2.2 b.hi⟩

end SavedLayout
end LambekX86Proof.Flat.Stitch
