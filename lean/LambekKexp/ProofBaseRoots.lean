import LambekProof.VCGenReplay

/-! Build with `lake build LambekKexp.ProofBaseRoots`, then run

    lake env .lake/build/bin/lambek-kernel-olean-native --policy std --dump-kexp LambekKexp.ProofBaseRoots > build/lambek-proof-base.kexp

The dumper also requests the frozen specification and program quotation roots. -/
namespace LambekKexp.ProofBaseRoots
open LambekProof VCGenReplay VCGenReplay.Arithmetic

private abbrev modulus := 18446744073709551616

theorem wordLt (x : Nat) : U x < modulus := Nat.mod_lt _ (by decide)

theorem subExact (x y : Nat) (h : y ≤ x) (small : x < modulus) :
    U (x + modulus - y) = x - y := by
  unfold U
  rw [Nat.add_comm, Nat.add_sub_assoc h, Nat.add_mod_left]
  exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.sub_le ..) small)

def mid (lo hi : Nat) := U (lo + U (U (hi + modulus - lo) / 2))

theorem midBounds (lo hi : Nat) (h : lo < hi) (small : hi < modulus) :
    lo ≤ mid lo hi ∧ mid lo hi < hi := by
  have pos := Nat.sub_pos_of_lt h
  have half := Nat.div_lt_self pos (by decide : 1 < 2)
  have upper : lo + (hi - lo) / 2 < hi :=
    Nat.lt_of_lt_of_eq (Nat.add_lt_add_left half lo) (Nat.add_sub_of_le (Nat.le_of_lt h))
  have fits := Nat.lt_trans upper small
  unfold mid
  rw [subExact hi lo (Nat.le_of_lt h) small]
  unfold U
  rw [Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.le_add_left ..) fits), Nat.mod_eq_of_lt fits]
  exact ⟨Nat.le_add_right .., upper⟩

theorem midLower (lo hi : Nat) (h : lo < hi) (small : hi < modulus) :
    lo ≤ mid lo hi := (midBounds lo hi h small).1

theorem midUpper (lo hi : Nat) (h : lo < hi) (small : hi < modulus) :
    mid lo hi < hi := (midBounds lo hi h small).2

theorem decLt (lo hi : Nat) (h : lo < hi) (small : hi < modulus) :
    U (hi + modulus - 1) < hi := by
  have pos := Nat.lt_of_le_of_lt (Nat.zero_le lo) h
  rw [subExact hi 1 pos small]
  exact Nat.sub_lt pos (by decide)

theorem constantLt (k n len : Nat) (eq : n = len) (h : k < n) : k < len :=
  Nat.lt_of_lt_of_eq h eq

theorem leBound (x y n : Nat) (h : x ≤ y) (eq : y = n) : x ≤ n := eq ▸ h

theorem leFromEq (x y : Nat) (h : x = y) : x ≤ y := Nat.le_of_eq h

theorem addEq (a b x y : Nat) (h : a = x) (k : b = y) : a + b = x + y := by rw [h,k]
theorem subEq (a b x y : Nat) (h : a = x) (k : b = y) : a - b = x - y := by rw [h,k]
theorem divEq (a x k : Nat) (h : a = x) : a / k = x / k := by rw [h]
theorem wordEq (a x : Nat) (h : a = x) : U a = U x := by rw [h]
theorem wordAgain (a x : Nat) (h : a = U x) : U a = U x := by
  rw [h]
  exact Nat.mod_mod ..
theorem leOfNorm (a b x y : Nat) (h : a = x) (k : b = y) (p : x ≤ y) : a ≤ b := by
  rw [h,k]; exact p
theorem ltOfNorm (a b x y : Nat) (h : a = x) (k : b = y) (p : x < y) : a < b := by
  rw [h,k]; exact p
theorem ltNorm (a b x y : Nat) (h : a = x) (k : b = y) (p : a < b) : x < y := by
  rw [← h,← k]; exact p
theorem stepLe (x y : Nat) (h : x < y) : U (x + 1) ≤ y :=
  Nat.le_trans (Nat.mod_le ..) (Nat.succ_le_of_lt h)

-- Explicit dependencies for rules applied by name by the certificate emitter.
theorem roots : True := by
  have _ := @finish
  have _ := @walkSteps
  have _ := @walkJoin
  have _ := @walkJump
  have _ := @liveLeg
  have _ := @deadLeg
  have _ := @walkPack
  have _ := @walkFork
  have _ := @walkLoop
  have _ := @walkCall
  have _ := @leaf
  have _ := @checkNil
  have _ := @checkOne
  have _ := @checkCons
  have _ := @checkSplit
  have _ := @single
  have _ := @combine
  let _ := envOfProg
  have _ := @instrs
  have _ := @joinPoint
  have _ := @VCGenReplay.fork
  have _ := @terminal
  have _ := @MultiReplay.call
  have _ := @MultiReplay.Checked.ofBody
  have _ := @MultiReplay.CheckedFuncs.nil
  have _ := @MultiReplay.CheckedFuncs.cons
  have _ := @MultiReplay.replayProg
  have _ := @Examples.Replay.enterLoop
  have _ := @advance
  have _ := @agree
  have _ := @bound
  have _ := @bySize
  have _ := @changeBound
  have _ := @done
  have _ := @fact
  have _ := @Arithmetic.follow
  have _ := @frontier
  have _ := @left
  have _ := @less
  have _ := @live
  have _ := @narrower
  have _ := @offset
  have _ := @once
  have _ := @pair
  have _ := @put
  have _ := @right
  have _ := @smallDiv
  have _ := @smallMod
  have _ := @start
  have _ := @Arithmetic.sum
  have _ := @twice
  have _ := @via
  have _ := @zeroed
  have _ := @Nat.mod_le
  have _ := @Nat.div_le_self
  have _ := @Nat.succ_le_of_lt
  have _ := @Nat.le_of_lt
  have _ := @Nat.lt_of_lt_of_le
  have _ := @Nat.le_of_ble_eq_true
  have _ := @ite_eq_left.{1}
  have _ := @ite_eq_right.{1}
  exact True.intro

end LambekKexp.ProofBaseRoots
