import LambekX86Proof.ValFlatAnchoredLocal

/-! The virtual machine accounts for alignment at each allocation.
Charge each live colour to its first physical byte and each suspended
caller to its return word. This also covers zero-length allocations. -/
namespace LambekX86Proof.Flat.Stitch
open LambekBackend LambekSpec
open _root_.X86

def localCost (ss : MSSASlots) := (ss.map (·.2.2)).sum

def savedCost (cs : List MSSAFrame) :=
  (cs.map fun c => rawCallFrameOverhead .w64 + localCost c.stackSlots).sum

structure Usage (s : MSSACore) (sp top : Nat) : Prop where
  used : s.stackUsed = localCost s.stackSlots + savedCost s.callStack
  bound : localCost s.stackSlots + savedCost s.callStack + 8192*sp ≤ 8192*top
  low : top ≤ 2^47

variable {ss : MSSASlots} {cs : List MSSAFrame} {sp top bytes : Nat}
  {s : MSSACore} {n a : Nat}

theorem paddedBound (size : n ≤ pageBytes) (align : a ≤ pageBytes) :
    rawPaddedStackBytes n a ≤ 8192 := by
  apply Nat.le_trans (Nat.div_mul_le_self (n+a-1) a)
  unfold pageBytes at *
  omega

theorem localCost.bound (offset : Nat → Nat)
    (distinct : (ss.map fun x => offset x.1).Nodup)
    (inside : ∀ x ∈ ss, offset x.1 < bytes)
    (small : ∀ x ∈ ss, x.2.2 ≤ 8192) : localCost ss ≤ 8192*bytes := by
  have count : ss.length ≤ bytes := by
    have sub : (ss.map fun x => offset x.1) ⊆ List.range bytes := by
      intro i hit
      obtain ⟨x,mem,rfl⟩ := List.mem_map.mp hit
      exact List.mem_range.mpr (inside x mem)
    simpa only [List.length_map,List.length_range] using distinct.length_le_of_subset sub
  apply Nat.le_trans _ (Nat.mul_le_mul_left 8192 count)
  clear count distinct inside
  induction ss with
  | nil => exact Nat.le_refl _
  | cons x ss ih =>
    have one := small x (.head _)
    have rest := ih (fun y mem => small y (.tail _ mem))
    change x.2.2 + localCost ss ≤ 8192*(ss.length+1)
    omega

theorem savedCost.cons {c : MSSAFrame} {caller : Nat}
    (used : localCost c.stackSlots + savedCost cs + 8192*caller ≤ 8192*top)
    (link : sp + 8 = caller) :
    savedCost (c::cs) + 8192*sp ≤ 8192*top := by
  change (16 + localCost c.stackSlots) + savedCost cs + 8192*sp ≤ 8192*top
  omega

theorem Usage.ofFrame {entry : Nat}
    (used : s.stackUsed = localCost s.stackSlots + savedCost s.callStack)
    (localBound : localCost s.stackSlots ≤ 8192*bytes)
    (outer : savedCost s.callStack + 8192*entry ≤ 8192*top)
    (frame : sp + bytes ≤ entry) (low : top ≤ 2^47) : Usage s sp top :=
  ⟨used,by omega,low⟩

theorem Usage.room (u : Usage s sp top) :
    s.stackUsed + 8192 ≤ WordWidth.w64.maxAddr := by
  obtain ⟨used,bound,low⟩ := u
  change _ ≤ 2^64
  omega

theorem Usage.push (u : Usage s sp top) (size : n ≤ pageBytes) (align : a ≤ pageBytes) :
    s.stackUsed + rawPaddedStackBytes n a ≤ WordWidth.w64.maxAddr :=
  Nat.le_trans (Nat.add_le_add_left (paddedBound size align) _) u.room

theorem Usage.call (u : Usage s sp top) :
    s.stackUsed + rawCallFrameOverhead .w64 ≤ WordWidth.w64.maxAddr :=
  Nat.le_trans (Nat.add_le_add_left (show rawCallFrameOverhead .w64 ≤ 8192 by decide) _) u.room

end LambekX86Proof.Flat.Stitch
