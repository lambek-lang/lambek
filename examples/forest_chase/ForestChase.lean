import LambekStd.LinArray

/-! Motivating 3-frontend benchmark: Valid-index forest root chase (`forest_chase`).
Because the next index `cur := buf.get cur` is loaded from heap memory on every
iteration, neither `optProg` nor LLVM `-O3` can eliminate the `brLt` bounds check
without the semantic MF `Prop` invariant `ValidForest`. -/

namespace ForestChase
open LambekStd

/-- Predicative MF `Prop` invariant: every parent pointer in the forest stays strictly
within the buffer length. -/
def ValidForest (b : LinU32Buf) : Prop :=
  ∀ i : Nat, i < b.data.size → (b.data[i]?.getD 0).toNat < b.data.size

def parentOf (i : UInt64) : UInt32 :=
  if i < 16 then i.toUInt32 else (i >>> 1).toUInt32

def fillForest (b : LinU32Buf) (i n : UInt64) : LinU32Buf :=
  if i < n then
    fillForest (b.set i (parentOf i)) (i + 1) n
  else b
termination_by n.toNat - i.toNat
decreasing_by
  have hlt : i.toNat < n.toNat := by simpa [UInt64.lt_iff_toNat_lt] using ‹i < n›
  have h1 : (i + 1).toNat = i.toNat + 1 := by
    rw [UInt64.toNat_add, UInt64.toNat_one, Nat.mod_eq_of_lt]
    exact Nat.lt_of_le_of_lt hlt n.toBitVec.isLt
  omega

/-- Hot inner loop: chases `cur := b.get cur` from heap memory for up to `rem` hops.
Threads linear `b : LinU32Buf` in and out (zero-cost register/cap threading).
Emits `NarrowCond.brLt cur len idx` on every iteration unless erased by `CertLivePlan`. -/
def chaseRoot (b : LinU32Buf) (cur rem hops : UInt64) : LinU32Buf × UInt64 :=
  if rem == 0 then (b, cur * 31 + hops)
  else
    let nxt := (b.get cur).toUInt64
    if nxt == cur then (b, cur * 31 + hops)
    else chaseRoot b nxt (rem - 1) (hops + 1)
termination_by rem.toNat
decreasing_by
  have hne : rem.toNat ≠ 0 := by
    intro hz
    have : rem = 0 := UInt64.toNat_inj.mp hz
    simp_all
  have hsub : (rem - 1).toNat = rem.toNat - 1 := by
    rw [UInt64.toNat_sub_of_le]
    · rfl
    · exact UInt64.le_iff_toNat_le.mpr (Nat.pos_of_ne_zero hne)
  omega

def sumRoots (b : LinU32Buf) (i n acc : UInt64) : LinU32Buf × UInt64 :=
  if i < n then
    let (b', score) := chaseRoot b i 64 0
    sumRoots b' (i + 1) n (acc + score)
  else (b, acc)
termination_by n.toNat - i.toNat
decreasing_by
  have hlt : i.toNat < n.toNat := by simpa [UInt64.lt_iff_toNat_lt] using ‹i < n›
  have h1 : (i + 1).toNat = i.toNat + 1 := by
    rw [UInt64.toNat_add, UInt64.toNat_one, Nat.mod_eq_of_lt]
    exact Nat.lt_of_le_of_lt hlt n.toBitVec.isLt
  omega

def runRounds (b : LinU32Buf) (n rounds acc : UInt64) : LinU32Buf × UInt64 :=
  if rounds == 0 then (b, acc)
  else
    let (b', acc') := sumRoots b 0 n acc
    runRounds b' n (rounds - 1) acc'
termination_by rounds.toNat
decreasing_by
  have hne : rounds.toNat ≠ 0 := by
    intro hz
    have : rounds = 0 := UInt64.toNat_inj.mp hz
    simp_all
  have hsub : (rounds - 1).toNat = rounds.toNat - 1 := by
    rw [UInt64.toNat_sub_of_le]
    · rfl
    · exact UInt64.le_iff_toNat_le.mpr (Nat.pos_of_ne_zero hne)
  omega

def entry : UInt64 :=
  match LinU32Buf.alloc 64 with
  | none => 0
  | some b0 =>
    let b := fillForest b0 0 64
    let (b', total) := runRounds b 64 1 0
    b'.freeThen total

def benchEntry : UInt64 :=
  match LinU32Buf.alloc 4096 with
  | none => 0
  | some b0 =>
    let b := fillForest b0 0 4096
    let (b', total) := runRounds b 4096 2000 0
    b'.freeThen total

/-! ## Constructive MF `Prop` Invariant Proofs (`⊆ {propext}`) -/

theorem parentOf_lt {i n : UInt64} (hi : i.toNat < n.toNat) (hn : n.toNat < 2 ^ 32) :
    (parentOf i).toNat < n.toNat := by
  have hi32 : i.toNat < 2 ^ 32 := Nat.lt_trans hi hn
  unfold parentOf
  split
  · rw [UInt64.toNat_toUInt32, Nat.mod_eq_of_lt hi32]
    exact hi
  · have hshr : (i >>> 1).toNat = i.toNat / 2 := by
      simp [UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow]
    rw [UInt64.toNat_toUInt32, hshr, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hi32)]
    exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hi

theorem validForest_step {b : LinU32Buf} {cur : UInt64}
    (hv : ValidForest b) (hcur : cur.toNat < b.data.size) :
    (b.get cur).toUInt64.toNat < b.data.size := by
  have h := hv cur.toNat hcur
  simpa [LinU32Buf.get, UInt32.toNat_toUInt64] using h

end ForestChase
