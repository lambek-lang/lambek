import LambekProof.VCGen
import ForestChaseElab

/-! # Constructive forest chase certificates

The abstract parent map preserves the forest invariant. The closed bundles
below certify both checks per unrolled chase in the extracted programs and
the single check in the Lambek loop.
-/

namespace ForestChaseCert
open LambekSpec RawMachine LambekProof

/-! ## Part 1: Constructive Maietti MF `Prop` Forest Invariant -/

def parentNat (i : Nat) : Nat :=
  if i < 16 then i else i / 2

theorem parentNat_lt {i n : Nat} (hi : i < n) : parentNat i < n := by
  unfold parentNat
  by_cases h : i < 16
  · rw [ite_eq_left h]; exact hi
  · rw [ite_eq_right h]; exact Nat.lt_of_le_of_lt (Nat.div_le_self i 2) hi

def ValidForestMem (read : Nat → Nat) (n : Nat) : Prop :=
  ∀ i, i < n → read i < n

def chaseIter (read : Nat → Nat) : Nat → Nat → Nat
  | cur, 0 => cur
  | cur, k + 1 => chaseIter read (read cur) k

theorem validForest_chase_step {read : Nat → Nat} {n cur : Nat}
    (hv : ValidForestMem read n) (hcur : cur < n) :
    read cur < n :=
  hv cur hcur

theorem validForest_chase_iter {read : Nat → Nat} {n : Nat}
    (hv : ValidForestMem read n) :
    ∀ k cur, cur < n → chaseIter read cur k < n
  | 0, _, hcur => hcur
  | k + 1, cur, hcur => validForest_chase_iter hv k (read cur) (hv cur hcur)

def updateAt (read : Nat → Nat) (idx val : Nat) (j : Nat) : Nat :=
  if j = idx then val else read j

def fillNat (read : Nat → Nat) : Nat → Nat → Nat
  | 0 => read
  | m + 1 => updateAt (fillNat read m) m (parentNat m)

theorem validForest_fill_prefix (read : Nat → Nat) (n : Nat) :
    ∀ m, m ≤ n → (∀ i, i < m → fillNat read m i < n)
  | 0, _, i, hi => False.elim (Nat.not_lt_zero i hi)
  | m + 1, hm, i, hi => by
    unfold fillNat updateAt
    by_cases heq : i = m
    · rw [ite_eq_left heq]
      exact parentNat_lt (Nat.lt_of_lt_of_le (Nat.lt_succ_self m) hm)
    · rw [ite_eq_right heq]
      have hlt : i < m := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hi) heq
      exact validForest_fill_prefix read n m (Nat.le_of_lt (Nat.lt_of_lt_of_le (Nat.lt_succ_self m) hm)) i hlt

theorem validForest_fill (read : Nat → Nat) (n : Nat) :
    ValidForestMem (fillNat read n) n :=
  validForest_fill_prefix read n n (Nat.le_refl n)

def leanForest : Prog := forest_lirt "lean_forest.lirt"
def leanBench : Prog := forest_lirt "lean_forest_bench.lirt"
def isaForest : Prog := forest_lirt "isa_forest.lirt"
def isaBench : Prog := forest_lirt "isa_forest_bench.lirt"
def lbkForest : Prog := forest_lirt "lbk_forest.lirt"
def lbkBench : Prog := forest_lirt "lbk_forest_bench.lirt"

def optSites := optPlan.map fun a => (a.funcId,a.path,a.liveArm)
def lbkSites := lbkPlan.map fun a => (a.funcId,a.path,a.liveArm)

def fillData : Func × RawFuncTypes := forest_fill_data
theorem sharedFill : Replay.FillProof fillData := certify_fill fillData

theorem lean_forest_cert : ClosedDeadArmBundle leanForest optSites :=
  certify_ir leanForest "lean_forest.lirt"

theorem lean_forest_bench_cert : ClosedDeadArmBundle leanBench optSites :=
  certify_ir leanBench "lean_forest_bench.lirt"

theorem isa_forest_cert : ClosedDeadArmBundle isaForest optSites :=
  certify_ir isaForest "isa_forest.lirt"

theorem isa_forest_bench_cert : ClosedDeadArmBundle isaBench optSites :=
  certify_ir isaBench "isa_forest_bench.lirt"

theorem lbk_forest_cert : ClosedDeadArmBundle lbkForest lbkSites :=
  certify_ir lbkForest "lbk_forest.lirt"

theorem lbk_forest_bench_cert : ClosedDeadArmBundle lbkBench lbkSites :=
  certify_ir lbkBench "lbk_forest_bench.lirt"

end ForestChaseCert
