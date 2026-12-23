import LambekX86Proof.ValFlatTemplatesAluNeeds

namespace LambekX86Proof.Flat.Alu
open LambekBackend hiding Flags
open LambekSpec hiding Instr
open _root_.X86 _root_.X86.User _root_.X86.User.Linux RuntimeWP
open LambekBackend.X86 (Atom)

open NativeLower (reserve alignUp Frame Needs)

theorem align_ge (n a : Nat) (pos : a ≠ 0) : n ≤ alignUp n a := by
  have h := Nat.mod_lt (n+a-1) (Nat.pos_of_ne_zero pos)
  have := Nat.mod_add_div (n+a-1) a
  rw [alignUp,Nat.mul_comm]
  omega

theorem reserve_ge (s : NativeFrame) (n a : Nat) (h : a = 0 → n = 0) :
    s.bytes ≤ (reserve s n a).1.bytes := by
  unfold reserve
  split
  · exact Nat.le_refl _
  rename_i nz
  exact Nat.le_trans (align_ge _ _ (mt h (mt beq_iff_eq.mpr nz))) (Nat.le_add_right ..)

theorem bindOk {α β : Type} {x : Except String α} {f : α → Except String β} {v : β}
    (h : (x >>= f) = Except.ok v) : ∃ a, x = .ok a ∧ f a = .ok v := by
  cases x with
  | ok a => exact ⟨a,rfl,h⟩
  | error => contradiction

theorem loopInvariant {α β : Type} {xs : List α} {b z : β} {f : α → β → Except String (ForInStep β)}
    (run : forIn xs b f = .ok z) (P : β → Prop) (base : P b)
    (step : ∀ a y u, P y → f a y = .ok u → (match u with | .yield q | .done q => P q)) :
    P z := by
  induction xs generalizing b with
  | nil => rw [List.forIn_nil] at run; cases run; exact base
  | cons a xs ih =>
    rw [List.forIn_cons] at run
    obtain ⟨u,h,k⟩ := bindOk run
    have q := step a b u base h
    cases u with
    | done => cases k; exact q
    | yield => exact ih k q

def TempBounds (fr : Frame) :=
  fr.temp + 8 ≤ fr.spec.bytes ∧ fr.temp % 8 = 0 ∧
  ∀ r off, fr.saved.lookup r = some off → fr.temp + 8 ≤ off

theorem tempSize (r : Needs) (f : MSSAFunc) (large : 8 ≤ r.temp) :
    8 ≤ (if r.temp < 64 then r.temp else
      f.alloc.foldl (fun n (x,_) => max n (4 * (RegAlloc.cls f.classes x).bytes
        ArchId.x86_64.wordWidth)) r.temp) := by
  split
  · exact large
  generalize f.alloc = xs
  generalize r.temp = n at *
  induction xs generalizing n with
  | nil => exact large
  | cons x xs ih =>
    rw [List.foldl_cons]
    cases x; apply ih <;> dsimp only <;> omega

theorem tempInit {b : NativeFrame} {bytes hidden link : Nat} (sz : 8 ≤ bytes) :
    (reserve b bytes 16).2 + 8 ≤
      (reserve (reserve (reserve b bytes 16).1 hidden 8).1 link 8).1.bytes ∧
    (reserve b bytes 16).2 % 8 = 0 := by
  refine ⟨Nat.le_trans (Nat.le_trans ?_ (reserve_ge _ _ _ (by simp))) (reserve_ge _ _ _ (by simp)),?_⟩
  · simp [reserve,show bytes ≠ 0 by omega,sz]
  · simp [reserve,show bytes ≠ 0 by omega,alignUp]
    omega

def SaveBound (off : Nat) (s : NativeFrame × List (NativeReg × Nat)) :=
  off + 8 ≤ s.1.bytes ∧ off % 8 = 0 ∧ ∀ x ∈ s.2, off + 8 ≤ x.2

theorem saveInit {b : NativeFrame} {bytes hidden link : Nat} (sz : 8 ≤ bytes) :
    SaveBound (reserve b bytes 16).2
      ((reserve (reserve (reserve b bytes 16).1 hidden 8).1 link 8).1,[]) := by
  obtain ⟨le,align⟩ := tempInit (b := b) (hidden := hidden) (link := link) sz
  exact ⟨le,align,by simp⟩

theorem saved_end {off n align : Nat} {s : NativeFrame × List (NativeReg × Nat)}
    (ge : s.1.bytes ≤ n) (pos : align ≠ 0) (ok : SaveBound off s) :
    off + 8 ≤ alignUp n align ∧ off % 8 = 0 ∧ ∀ r k, s.2.lookup r = some k → off+8 ≤ k := by
  refine ⟨Nat.le_trans ok.1 (Nat.le_trans ge (align_ge _ _ pos)),ok.2.1,?_⟩
  intro r k hit
  obtain ⟨_,_,eq,_⟩ := List.lookup_eq_some_iff.mp hit
  exact ok.2.2 (r,k) (by rw [eq]; simp)

theorem frame_temp {f : MSSAFunc} {r : Needs} {fr : Frame}
    (bytes : 8 ≤ r.temp) (plan : NativeLower.frame .x86_64 f r = .ok fr) : TempBounds fr := by
  rw [NativeLower.frame] at plan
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
    · apply Nat.le_trans _ (reserve_ge _ _ _ (by simp [NativeLower.align0,ArchId.stackAlign]))
      split
      · exact reserve_ge _ _ _ (by simp [NativeLower.align0,ArchId.stackAlign])
      · exact Nat.le_trans (reserve_ge _ _ _ (by simp [NativeLower.align0,ArchId.stackAlign]))
          (reserve_ge _ _ _ (by simp [NativeLower.align0,ArchId.stackAlign]))
    · intro x y u prev eq
      split at eq
      · contradiction
      rename_i ok
      cases eq
      exact Nat.le_trans prev (reserve_ge _ _ _ (by simp at ok; exact fun h => False.elim (ok.1 h)))
  clear stack spill
  unfold TempBounds
  dsimp only
  apply saved_end (Nat.le_trans grow tail) (by decide)
  refine loopInvariant save (SaveBound _) ?_ ?_
  · apply saveInit
    apply Nat.le_trans _ (Nat.le_max_right ..)
    split
    · exact Nat.le_trans (tempSize r f bytes) (Nat.le_max_right ..)
    · exact tempSize r f bytes
  · intro reg y u prev eq
    cases eq
    refine ⟨Nat.le_trans prev.1 (reserve_ge _ _ _ id),prev.2.1,?_⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl | old
    · refine Nat.le_trans prev.1 ?_
      unfold reserve
      split <;> exact align_ge _ _ (by first | decide | split <;> decide)
    exact prev.2.2 x old

theorem Setup.tempBounds {ctx : NativeLower.Ctx} {s : MSSACore} {op : MSSAInstr}
    {v : V} {c : Context} {t : FileRegs} {e : MSSAExpr}
    (env : Setup c v t ctx s) (path : Inside (.step op e) ctx.f.body)
    (yes : needsTemp op = true) : TempBounds ctx.fr := by
  obtain ⟨_,_,_,stack,_⟩ := env.stack
  obtain ⟨_,_,frame,_⟩ := stack.frames
  have plan := frame.plan
  have valid := c.valid
  simp only [checkFlatX86,Bool.and_eq_true,beq_iff_eq] at valid
  rw [valid.1.1.1.1.1.1] at plan
  apply frame_temp _ plan
  unfold NativeLower.needs
  exact needs_temp _ _ yes path _ _

end LambekX86Proof.Flat.Alu
