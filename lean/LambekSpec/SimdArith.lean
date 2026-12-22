import LambekSpec.Base

/-!
# Pure SIMD values and operations

Lane zero occupies the lowest addresses. Each lane uses the machine's scalar
little-endian representation. The raw operations reject malformed vectors,
so successful results carry the same invariant as a decoded vector.
-/

namespace LambekSpec

def SimdValWf (sh : SimdShape) (lanes : List UInt64) : Prop :=
  lanes.length = sh.laneCount ∧ ∀ x ∈ lanes, sh.lane.trunc64 x = x

abbrev SimdVec (sh : SimdShape) := { lanes : List UInt64 // SimdValWf sh lanes }

def wfVec (sh : SimdShape) (lanes : List UInt64) : Bool :=
  lanes.length == sh.laneCount &&
    lanes.all (fun x => (sh.lane.trunc64 x).toNat == x.toNat)

private theorem allTrunc_iff (w : IntWidth) (xs : List UInt64) :
    xs.all (fun x => (w.trunc64 x).toNat == x.toNat) = true ↔
      ∀ x ∈ xs, w.trunc64 x = x := by
  induction xs with
  | nil => exact ⟨fun _ _ h => (nomatch h), fun _ => rfl⟩
  | cons x xs ih =>
    rw [List.all_cons, Bool.and_eq_true, List.forall_mem_cons, ih, Nat.beq_eq_true_eq, UInt64.toNat_inj]

theorem wfVec_iff {sh : SimdShape} {lanes : List UInt64} :
    wfVec sh lanes = true ↔ SimdValWf sh lanes := by
  unfold wfVec SimdValWf
  rw [Bool.and_eq_true, Nat.beq_eq_true_eq, allTrunc_iff]

/-! ## Byte representation -/

def encodeSimdBytes (sh : SimdShape) : List UInt64 → List UInt8
  | [] => []
  | x :: xs => encodeWidth sh.lane x ++ encodeSimdBytes sh xs

theorem encodeSimdBytes_length {sh : SimdShape} {xs : List UInt64} (h : SimdValWf sh xs) :
    (encodeSimdBytes sh xs).length = sh.byteSize := by
  have len : (encodeSimdBytes sh xs).length = xs.length * sh.lane.byteWidth := by
    clear h
    induction xs with
    | nil => rw [encodeSimdBytes, List.length_nil, List.length_nil, Nat.zero_mul]
    | cons x xs ih =>
      rw [encodeSimdBytes, List.length_append, encodeWidth_length, ih, List.length_cons,
        Nat.succ_mul, Nat.add_comm]
  rw [len, h.1, sh.laneCount_mul_byteWidth]
  rfl

private def decodeLanes (w : IntWidth) : Nat → List UInt8 → List UInt64
  | 0, _ => []
  | n + 1, bs =>
    UInt64.ofNat (decodeBytesNat (bs.take w.byteWidth)) :: decodeLanes w n (bs.drop w.byteWidth)

def decodeSimdBytes (sh : SimdShape) (bs : List UInt8) : Option (List UInt64) :=
  if bs.length = sh.byteSize then some (decodeLanes sh.lane sh.laneCount bs) else none

theorem decodeSimdBytes_some_iff {sh : SimdShape} {bs : List UInt8} :
    (∃ xs, decodeSimdBytes sh bs = some xs) ↔ bs.length = sh.byteSize := by
  constructor
  · rintro ⟨xs, h⟩
    unfold decodeSimdBytes at h
    split at h
    · assumption
    · contradiction
  · intro len
    exact ⟨_, ite_eq_left len⟩

private theorem decodeLanes_encode (sh : SimdShape) (xs : List UInt64)
    (h : ∀ x ∈ xs, sh.lane.trunc64 x = x) :
    decodeLanes sh.lane xs.length (encodeSimdBytes sh xs) = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨hx, ht⟩ := List.forall_mem_cons.mp h
    rw [List.length_cons, encodeSimdBytes, decodeLanes, List.take_left' (encodeWidth_length _ _),
      List.drop_left' (encodeWidth_length _ _), ih ht, encodeWidth, decodeBytesNat_encodeBytesNat]
    exact congrArg (· :: xs) hx

theorem decode_encode_simd {sh : SimdShape} {xs : List UInt64} (h : SimdValWf sh xs) :
    decodeSimdBytes sh (encodeSimdBytes sh xs) = some xs := by
  rw [decodeSimdBytes, ite_eq_left (encodeSimdBytes_length h), ← h.1, decodeLanes_encode sh xs h.2]

private theorem decodeLanes_spec (sh : SimdShape) (n : Nat) (bs : List UInt8)
    (hlen : bs.length = n * sh.lane.byteWidth) :
    let xs := decodeLanes sh.lane n bs
    xs.length = n ∧ (∀ x ∈ xs, sh.lane.trunc64 x = x) ∧ encodeSimdBytes sh xs = bs := by
  induction n generalizing bs with
  | zero =>
    rw [Nat.zero_mul] at hlen
    cases bs with
    | nil => exact ⟨rfl, fun _ h => (nomatch h), rfl⟩
    | cons => contradiction
  | succ n ih =>
    rw [Nat.succ_mul, Nat.add_comm] at hlen
    have front : (bs.take sh.lane.byteWidth).length = sh.lane.byteWidth := by
      rw [List.length_take, hlen, Nat.min_eq_left (Nat.le_add_right _ _)]
    have rest : (bs.drop sh.lane.byteWidth).length = n * sh.lane.byteWidth := by
      rw [List.length_drop, hlen, Nat.add_sub_cancel_left]
    let x := UInt64.ofNat (decodeBytesNat (bs.take sh.lane.byteWidth))
    have hd : decodeWidth sh.lane (bs.take sh.lane.byteWidth) = some x := by
      rw [decodeWidth, front, nat_beq_self, ite_eq_left rfl]
    have enc := encodeWidth_decodeWidth hd
    have trunc : sh.lane.trunc64 x = x := by
      rw [← enc, decodeWidth_encodeWidth] at hd
      exact Option.some.inj hd
    obtain ⟨len, wf, bytes⟩ := ih _ rest
    dsimp only [decodeLanes]
    refine ⟨congrArg Nat.succ len, List.forall_mem_cons.mpr ⟨trunc, wf⟩, ?_⟩
    rw [encodeSimdBytes, bytes, enc, List.take_append_drop]

private theorem decodeSimdBytes_spec {sh : SimdShape} {bs : List UInt8} {xs : List UInt64}
    (h : decodeSimdBytes sh bs = some xs) :
    SimdValWf sh xs ∧ encodeSimdBytes sh xs = bs := by
  unfold decodeSimdBytes at h
  split at h
  · rename_i len
    cases h
    obtain ⟨l, wf, enc⟩ := decodeLanes_spec sh sh.laneCount bs
      (len.trans sh.laneCount_mul_byteWidth.symm)
    exact ⟨⟨l, wf⟩, enc⟩
  · contradiction

theorem decodeSimdBytes_wf {sh : SimdShape} {bs : List UInt8} {xs : List UInt64}
    (h : decodeSimdBytes sh bs = some xs) : SimdValWf sh xs :=
  (decodeSimdBytes_spec h).1

theorem encode_decode_simd {sh : SimdShape} {bs : List UInt8} {xs : List UInt64}
    (h : decodeSimdBytes sh bs = some xs) : encodeSimdBytes sh xs = bs :=
  (decodeSimdBytes_spec h).2

/-! ## Broadcast, selection and point update -/

def simdSplat (sh : SimdShape) (v : UInt64) : List UInt64 :=
  List.replicate sh.laneCount (sh.lane.trunc64 v)

def simdExtractLane (sh : SimdShape) (a : List UInt64) (idx : Nat) : Option UInt64 :=
  if wfVec sh a = true ∧ idx < sh.laneCount then a[idx]? else none

def simdInsertLane (sh : SimdShape) (a : List UInt64) (idx : Nat) (v : UInt64) :
    Option (List UInt64) :=
  if wfVec sh a = true ∧ idx < sh.laneCount then some (a.set idx (sh.lane.trunc64 v)) else none

theorem simdSplat_wf (sh : SimdShape) (v : UInt64) : SimdValWf sh (simdSplat sh v) := by
  refine ⟨list_replicate_length _ _, fun x hx => ?_⟩
  rw [(List.mem_replicate.mp hx).2]
  exact evalUnOp_trunc_idempotent .w64 _ _

theorem simdExtractLane_trunc {sh : SimdShape} {a : List UInt64} {idx : Nat} {x : UInt64}
    (h : simdExtractLane sh a idx = some x) : sh.lane.trunc64 x = x := by
  unfold simdExtractLane at h
  split at h
  · rename_i valid
    exact (wfVec_iff.mp valid.1).2 _ (List.mem_of_getElem? h)
  · contradiction

theorem simdInsertLane_wf {sh : SimdShape} {a b : List UInt64} {idx : Nat} {v : UInt64}
    (h : simdInsertLane sh a idx v = some b) : SimdValWf sh b := by
  unfold simdInsertLane at h
  split at h
  · rename_i valid
    cases h
    have wf := wfVec_iff.mp valid.1
    refine ⟨List.length_set.trans wf.1, fun x hx => ?_⟩
    rcases List.mem_or_eq_of_mem_set hx with ha | rfl
    · exact wf.2 x ha
    · exact evalUnOp_trunc_idempotent .w64 _ _
  · contradiction

theorem simdExtract_splat (sh : SimdShape) (v : UInt64) {idx : Nat} (hi : idx < sh.laneCount) :
    simdExtractLane sh (simdSplat sh v) idx = some (sh.lane.trunc64 v) := by
  rw [simdExtractLane, ite_eq_left ⟨wfVec_iff.mpr (simdSplat_wf sh v), hi⟩,
    simdSplat, List.getElem?_replicate, ite_eq_left hi]

theorem simdExtract_insert_same {sh : SimdShape} {a b : List UInt64} {idx : Nat} {v : UInt64}
    (h : simdInsertLane sh a idx v = some b) :
    simdExtractLane sh b idx = some (sh.lane.trunc64 v) := by
  have wf := wfVec_iff.mpr (simdInsertLane_wf h)
  unfold simdInsertLane at h
  split at h
  · rename_i valid
    cases h
    rw [simdExtractLane, ite_eq_left ⟨wf, valid.2⟩]
    apply List.getElem?_set_self
    rw [(wfVec_iff.mp valid.1).1]
    exact valid.2
  · contradiction

theorem simdExtract_insert_other {sh : SimdShape} {a b : List UInt64} {i j : Nat} {v : UInt64}
    (h : simdInsertLane sh a i v = some b) (hne : i ≠ j) :
    simdExtractLane sh b j = simdExtractLane sh a j := by
  have wf := wfVec_iff.mpr (simdInsertLane_wf h)
  unfold simdInsertLane at h
  split at h
  · rename_i valid
    cases h
    rw [simdExtractLane, simdExtractLane, valid.1, wf, List.getElem?_set_ne hne]
  · contradiction

/-! ## Lane arithmetic -/

inductive SimdBinOp where
  | add | sub | and | or | xor | umin | umax | smin | smax | eq | lt | slt | hadd | mul
  | andnot | uaddSat | usubSat | saddSat | ssubSat | umulhi | smulhi
deriving DecidableEq, Repr

inductive SimdShiftOp where
  | shl | shr | sar
deriving DecidableEq, Repr

/-- Static parameters of a pure SIMD instruction. Register operands, including
the scalar shift amount, are supplied by the enclosing instruction. -/
inductive SimdOp where
  | bin (op : SimdBinOp) (sh : SimdShape)
  | shift (op : SimdShiftOp) (sh : SimdShape)
  | splat (sh : SimdShape)
  | extract (sh : SimdShape) (idx : Nat)
  | insert (sh : SimdShape) (idx : Nat)
  | hsum (sh : SimdShape)
  | bitcast (fromSh toSh : SimdShape)
  | permute (w : SimdWidth)
  | alignr (w : SimdWidth) (imm : Nat)
  | clmul (w : SimdWidth) (imm : Nat)
  | bitmask (sh : SimdShape)
  | widen (w : SimdWidth) (lane : IntWidth) (signed hi : Bool)
  | narrow (w : SimdWidth) (lane : IntWidth) (satSigned : Option Bool)
  | dot4 (w : SimdWidth) (signedB : Bool)
  | select (w : SimdWidth)
deriving DecidableEq, Repr

/-- Reduce in the lane ring before converting even a double-width product to a word. -/
def SimdShape.wrap (sh : SimdShape) (n : Nat) : UInt64 :=
  UInt64.ofNat (n % 256 ^ sh.lane.byteWidth)

theorem SimdShape.wrap_toNat (sh : SimdShape) (n : Nat) :
    (sh.wrap n).toNat = n % 256 ^ sh.lane.byteWidth := by
  have bound : 256 ^ sh.lane.byteWidth ≤ 2 ^ 64 := by cases sh.lane <;> decide
  have pos : 0 < 256 ^ sh.lane.byteWidth := by cases sh.lane <;> decide
  exact uint64_toNat_ofNat_lt (Nat.lt_of_lt_of_le (Nat.mod_lt n pos) bound)

theorem SimdShape.wrap_trunc (sh : SimdShape) (n : Nat) :
    sh.lane.trunc64 (sh.wrap n) = sh.wrap n := by
  rw [IntWidth.trunc64, wrap_toNat, Nat.mod_mod]
  rfl

private theorem wrap_map_wf {sh : SimdShape} {ns : List Nat} (len : ns.length = sh.laneCount) :
    SimdValWf sh (ns.map sh.wrap) := by
  refine ⟨by rw [List.length_map, len], ?_⟩
  clear len
  induction ns with
  | nil => exact fun _ h => nomatch h
  | cons x xs ih => exact List.forall_mem_cons.mpr ⟨sh.wrap_trunc x, ih⟩

/-- Little-endian bit recursion, with a pointwise commutativity proof. -/
def laneBitsWith (f : Bool → Bool → Bool) : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | n + 1, x, y =>
    (f (decide (x % 2 = 1)) (decide (y % 2 = 1))).toNat +
      2 * laneBitsWith f n (x / 2) (y / 2)

private theorem laneBitsWith_comm {f : Bool → Bool → Bool}
    (comm : ∀ a b, f a b = f b a) (n x y : Nat) :
    laneBitsWith f n x y = laneBitsWith f n y x := by
  induction n generalizing x y with
  | zero => rfl
  | succ n ih => rw [laneBitsWith, laneBitsWith, comm, ih]

/-- Adding half a period modulo the lane modulus puts the negative half first,
preserving unsigned order within each half. -/
def signedKey (sh : SimdShape) (x : Nat) : Nat :=
  (x + 2 ^ (sh.laneBits - 1)) % 2 ^ sh.laneBits

/-- Clamp in the biased interval, then undo the sign-bit flip.
Nat subtraction supplies the lower clamp at zero. -/
def satBiased (sh : SimdShape) (key : Nat) : Nat :=
  signedKey sh (min key (2 ^ sh.laneBits - 1))

/-- The order of andnot matches PANDN: complement the first operand, ~a & b. -/
def binLane (sh : SimdShape) (op : SimdBinOp) (a b : UInt64) : Nat :=
  let x := a.toNat
  let y := b.toNat
  match op with
  | .add | .hadd => x + y
  | .sub => x + 2 ^ sh.laneBits - y
  | .mul => x * y
  | .andnot => laneBitsWith (fun a b => !a && b) sh.laneBits x y
  | .uaddSat => min (x + y) (2 ^ sh.laneBits - 1)
  | .usubSat => x - y
  | .saddSat => satBiased sh (signedKey sh x + signedKey sh y - 2 ^ (sh.laneBits - 1))
  | .ssubSat => satBiased sh (signedKey sh x + 2 ^ (sh.laneBits - 1) - signedKey sh y)
  | .umulhi => (x * y) / 2 ^ sh.laneBits
  | .smulhi => signedMulHigh (2 ^ (sh.laneBits - 1)) (2 ^ sh.laneBits) x y
  | .and => laneBitsWith (· && ·) sh.laneBits x y
  | .or  => laneBitsWith (· || ·) sh.laneBits x y
  | .xor => laneBitsWith (· ^^ ·) sh.laneBits x y
  | .umin => min x y
  | .umax => max x y
  | .smin => if signedKey sh x < signedKey sh y then x else y
  | .smax => if signedKey sh x < signedKey sh y then y else x
  | .eq  => if x = y then sh.laneMask.toNat else 0
  | .lt  => if x < y then sh.laneMask.toNat else 0
  | .slt => if signedKey sh x < signedKey sh y then sh.laneMask.toNat else 0

def pairSums (sh : SimdShape) : List UInt64 → List Nat
  | x :: y :: xs => binLane sh .hadd x y :: pairSums sh xs
  | _ => []

theorem pairSums_length (sh : SimdShape) (xs : List UInt64) (n : Nat)
    (len : xs.length = n + n) : (pairSums sh xs).length = n := by
  induction n generalizing xs with
  | zero =>
    cases xs with
    | nil => rfl
    | cons => exact absurd len (Nat.succ_ne_zero _)
  | succ n ih =>
    rw [Nat.succ_add] at len
    match xs with
    | [] => contradiction
    | [_] => exact absurd (Nat.succ.inj len).symm (Nat.succ_ne_zero _)
    | _ :: _ :: ys => exact congrArg Nat.succ (ih ys (Nat.succ.inj (Nat.succ.inj len)))

/-- Horizontal addition concatenates adjacent pair sums of the entire left
operand followed by those of the entire right operand. -/
def simdBinOp (op : SimdBinOp) (sh : SimdShape) (a b : List UInt64) : Option (List UInt64) :=
  if wfVec sh a && wfVec sh b then
    if op = .hadd then some ((pairSums sh a ++ pairSums sh b).map sh.wrap)
    else some (List.zipWith (fun x y => sh.wrap (binLane sh op x y)) a b)
  else none

theorem simdBinOp_wf {op : SimdBinOp} {sh : SimdShape} {a b out : List UInt64}
    (h : simdBinOp op sh a b = some out) : SimdValWf sh out := by
  unfold simdBinOp at h
  split at h
  · rename_i valid
    obtain ⟨ha, hb⟩ := Bool.and_eq_true _ _ |>.mp valid
    have la := (wfVec_iff.mp ha).1
    have lb := (wfVec_iff.mp hb).1
    split at h <;> cases h
    · apply wrap_map_wf
      rw [List.length_append, pairSums_length sh a _ (la.trans sh.laneCount_even.symm),
        pairSums_length sh b _ (lb.trans sh.laneCount_even.symm), sh.laneCount_even]
    · rw [← List.map_zipWith (f := sh.wrap) (g := binLane sh op)]
      apply wrap_map_wf
      rw [List.length_zipWith, la, lb, Nat.min_self]
  · contradiction

private theorem zipLanes_comm {f : UInt64 → UInt64 → Nat} (comm : ∀ x y, f x y = f y x)
    (a b : List UInt64) : List.zipWith f a b = List.zipWith f b a := by
  induction a generalizing b with
  | nil => cases b <;> rfl
  | cons x xs ih =>
    cases b with
    | nil => rfl
    | cons y ys => rw [List.zipWith_cons_cons, List.zipWith_cons_cons, comm, ih]

private theorem binOp_comm {op : SimdBinOp} (sh : SimdShape) (a b : List UInt64)
    (pointwise : op ≠ .hadd) (comm : ∀ x y, binLane sh op x y = binLane sh op y x) :
    simdBinOp op sh a b = simdBinOp op sh b a := by
  unfold simdBinOp
  rw [Bool.and_comm, ite_eq_right pointwise, ite_eq_right pointwise,
    ← List.map_zipWith (f := sh.wrap) (g := binLane sh op), zipLanes_comm comm, List.map_zipWith]

theorem simdBinOp_add_comm (sh : SimdShape) (a b : List UInt64) :
    simdBinOp .add sh a b = simdBinOp .add sh b a :=
  binOp_comm sh a b (by decide) (fun x y => Nat.add_comm x.toNat y.toNat)

theorem simdBinOp_and_comm (sh : SimdShape) (a b : List UInt64) :
    simdBinOp .and sh a b = simdBinOp .and sh b a :=
  binOp_comm sh a b (by decide) (fun x y => laneBitsWith_comm Bool.and_comm sh.laneBits x.toNat y.toNat)

theorem simdBinOp_or_comm (sh : SimdShape) (a b : List UInt64) :
    simdBinOp .or sh a b = simdBinOp .or sh b a :=
  binOp_comm sh a b (by decide) (fun x y => laneBitsWith_comm Bool.or_comm sh.laneBits x.toNat y.toNat)

theorem simdBinOp_xor_comm (sh : SimdShape) (a b : List UInt64) :
    simdBinOp .xor sh a b = simdBinOp .xor sh b a :=
  binOp_comm sh a b (by decide) (fun x y => laneBitsWith_comm Bool.xor_comm sh.laneBits x.toNat y.toNat)

/-- The high k bits vacated by a right shift have value 2^bits - 2^(bits-k).
This is zero at k = 0, including a full-width shift after masking. -/
def shiftLane (op : SimdShiftOp) (bits k : Nat) (x : UInt64) : Nat :=
  match op with
  | .shl => x.toNat <<< k
  | .shr => x.toNat >>> k
  | .sar =>
    let fill := if x.toNat < 2 ^ (bits - 1) then 0 else 2 ^ bits - 2 ^ (bits - k)
    (x.toNat >>> k) + fill

def simdShift (op : SimdShiftOp) (sh : SimdShape) (a : List UInt64) (amt : UInt64) :
    Option (List UInt64) :=
  if wfVec sh a then
    let k := amt.toNat % sh.laneBits
    some (a.map (sh.wrap ∘ shiftLane op sh.laneBits k))
  else none

theorem simdShift_wf {op : SimdShiftOp} {sh : SimdShape} {a out : List UInt64} {amt : UInt64}
    (h : simdShift op sh a amt = some out) : SimdValWf sh out := by
  unfold simdShift at h
  split at h
  · rename_i valid
    cases h
    rw [← List.map_map]
    apply wrap_map_wf
    rw [List.length_map, (wfVec_iff.mp valid).1]
  · contradiction

def laneSum : List UInt64 → Nat
  | [] => 0
  | x :: xs => x.toNat + laneSum xs

/-- Reduction modulo the lane modulus commutes with summation. -/
def simdHsum (sh : SimdShape) (a : List UInt64) : Option UInt64 :=
  if wfVec sh a then some (sh.wrap (laneSum a)) else none

theorem simdHsum_trunc {sh : SimdShape} {a : List UInt64} {x : UInt64}
    (h : simdHsum sh a = some x) : sh.lane.trunc64 x = x := by
  unfold simdHsum at h
  split at h
  · cases h
    exact sh.wrap_trunc _
  · contradiction

private theorem laneSum_replicate (n : Nat) (v : UInt64) :
    laneSum (List.replicate n v) = n * v.toNat := by
  induction n with
  | zero => rw [Nat.zero_mul]; rfl
  | succ n ih => rw [List.replicate_succ, laneSum, ih, Nat.succ_mul, Nat.add_comm]

theorem simdHsum_splat (sh : SimdShape) (v : UInt64) :
    simdHsum sh (simdSplat sh v) = some (sh.wrap (sh.laneCount * v.toNat)) := by
  rw [simdHsum, ite_eq_left (wfVec_iff.mpr (simdSplat_wf sh v)), simdSplat, laneSum_replicate]
  rw [show sh.lane.trunc64 v = sh.wrap v.toNat from rfl, sh.wrap_toNat]
  unfold SimdShape.wrap
  rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]

/-! ## Changes of shape and operations across lanes -/

def IntWidth.nextWidth : IntWidth → IntWidth
  | .u8 => .u16 | .u16 => .u32 | .u32 | .u64 => .u64

def IntWidth.prevWidth : IntWidth → IntWidth
  | .u8 | .u16 => .u8 | .u32 => .u16 | .u64 => .u32

def SimdOp.inputShape : SimdOp → SimdShape
  | .bin _ sh | .shift _ sh | .splat sh | .extract sh _ | .insert sh _ | .hsum sh
  | .bitcast sh _ | .bitmask sh => sh
  | .permute w | .alignr w _ | .dot4 w _ | .select w => ⟨w,.u8⟩
  | .clmul w _ => ⟨w,.u64⟩
  | .widen w lane .. | .narrow w lane .. => ⟨w,lane⟩

def simdBitcast (src dst : SimdShape) (a : List UInt64) : Option (List UInt64) :=
  if wfVec src a then decodeSimdBytes dst (encodeSimdBytes src a) else none

theorem simdBitcast_wf {src dst a out} (h : simdBitcast src dst a = some out) :
    SimdValWf dst out := by
  unfold simdBitcast at h
  split at h
  · exact decodeSimdBytes_wf h
  · contradiction

/-- Tabulate a finite lane function in the destination residue ring. -/
def tabulateLanes (sh : SimdShape) (f : Nat → Nat) : List UInt64 :=
  ((List.range sh.laneCount).map f).map sh.wrap

theorem tabulateLanes_wf (sh : SimdShape) (f : Nat → Nat) :
    SimdValWf sh (tabulateLanes sh f) :=
  wrap_map_wf (by rw [List.length_map, List.length_range])

def laneNat (xs : List UInt64) (i : Nat) : Nat := (xs[i]?.getD 0).toNat

/-- Pull back along the byte indices, extending the source by zero. -/
def simdPermute (w : SimdWidth) (a idx : List UInt64) : Option (List UInt64) :=
  if wfVec ⟨w,.u8⟩ a && wfVec ⟨w,.u8⟩ idx then
    some (tabulateLanes ⟨w,.u8⟩ fun i => laneNat a (laneNat idx i))
  else none

/-- The window crosses the full vector, in left-then-right order. -/
def simdAlignr (w : SimdWidth) (imm : Nat) (a b : List UInt64) : Option (List UInt64) :=
  if (0 < imm && imm < w.byteSize) && wfVec ⟨w,.u8⟩ a && wfVec ⟨w,.u8⟩ b then
    some (tabulateLanes ⟨w,.u8⟩ fun i => laneNat (a ++ b) (imm+i))
  else none

/-- Polynomial multiplication over F₂, consuming the multiplier low bit first. -/
def clProduct (x : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | n+1, y => (if y % 2 = 1 then x else 0) ^^^ (2 * clProduct x n (y / 2))

def simdClmul (w : SimdWidth) (imm : Nat) (a b : List UInt64) : Option (List UInt64) :=
  if wfVec ⟨w,.u64⟩ a && wfVec ⟨w,.u64⟩ b then
    some (tabulateLanes ⟨w,.u64⟩ fun i =>
      let base := 2 * (i / 2)
      let x := laneNat a (base + imm % 2)
      let y := laneNat b (base + (imm / 16) % 2)
      clProduct x 64 y / 2 ^ (64 * (i % 2)))
  else none

def laneSigns (sh : SimdShape) : List UInt64 → Nat
  | [] => 0
  | x::xs => (if x.toNat < 2 ^ (sh.laneBits-1) then 0 else 1) + 2 * laneSigns sh xs

def simdBitmask (sh : SimdShape) (a : List UInt64) : Option UInt64 :=
  if wfVec sh a then some (UInt64.ofNat (laneSigns sh a)) else none

theorem simdBitmask_wf {sh a out} (_h : simdBitmask sh a = some out) :
    IntWidth.u64.trunc64 out = out := IntWidth.trunc64_u64 _

def widenLane (lane : IntWidth) (signed : Bool) (x : Nat) : Nat :=
  if signed && x ≥ 2 ^ (lane.bitWidth-1) then
    2 ^ lane.nextWidth.bitWidth - 2 ^ lane.bitWidth + x
  else x

def simdWiden (w : SimdWidth) (lane : IntWidth) (signed hi : Bool) (a : List UInt64) :
    Option (List UInt64) :=
  let dst : SimdShape := ⟨w,lane.nextWidth⟩
  if lane != .u64 && wfVec ⟨w,lane⟩ a then
    some (tabulateLanes dst fun i =>
      widenLane lane signed (laneNat a ((if hi then dst.laneCount else 0) + i)))
  else none

def narrowLane (sh : SimdShape) (satSigned : Option Bool) (x : Nat) : Nat :=
  let dst := { sh with lane := sh.lane.prevWidth }
  match satSigned with
  | none => x
  | some false => min x (2 ^ dst.laneBits - 1)
  | some true => satBiased dst
      (signedKey sh x + 2 ^ (dst.laneBits - 1) - 2 ^ (sh.laneBits - 1))

def simdNarrow (w : SimdWidth) (lane : IntWidth) (satSigned : Option Bool)
    (a b : List UInt64) : Option (List UInt64) :=
  if lane != .u8 && wfVec ⟨w,lane⟩ a && wfVec ⟨w,lane⟩ b then
    some (tabulateLanes ⟨w,lane.prevWidth⟩ fun i =>
      narrowLane ⟨w,lane⟩ satSigned (laneNat (a ++ b) i))
  else none

/-- Sign extension into the destination ring avoids any intermediate saturation. -/
def simdDot4 (w : SimdWidth) (signedB : Bool) (a b : List UInt64) : Option (List UInt64) :=
  if wfVec ⟨w,.u8⟩ a && wfVec ⟨w,.u8⟩ b then
    some (tabulateLanes ⟨w,.u32⟩ fun i =>
      let prod := fun j =>
        let y := laneNat b (4*i+j)
        laneNat a (4*i+j) * (if signedB && y ≥ 128 then 2^32 - 256 + y else y)
      prod 0 + prod 1 + prod 2 + prod 3)
  else none

/-- Arbitrary bit masks are legal, including mixed bits in a single byte. -/
def simdSelect (w : SimdWidth) (m a b : List UInt64) : Option (List UInt64) :=
  if wfVec ⟨w,.u8⟩ m && wfVec ⟨w,.u8⟩ a && wfVec ⟨w,.u8⟩ b then
    some (tabulateLanes ⟨w,.u8⟩ fun i =>
      let mask := laneNat m i
      (mask &&& laneNat a i) ||| ((255 - mask) &&& laneNat b i))
  else none

theorem simdPermute_wf {w a idx out} (h : simdPermute w a idx = some out) :
    SimdValWf ⟨w,.u8⟩ out := by
  unfold simdPermute at h
  split at h
  · cases h; exact tabulateLanes_wf _ _
  · contradiction

theorem simdAlignr_wf {w imm a b out} (h : simdAlignr w imm a b = some out) :
    SimdValWf ⟨w,.u8⟩ out := by
  unfold simdAlignr at h
  split at h
  · cases h; exact tabulateLanes_wf _ _
  · contradiction

theorem simdClmul_wf {w imm a b out} (h : simdClmul w imm a b = some out) :
    SimdValWf ⟨w,.u64⟩ out := by
  unfold simdClmul at h
  split at h
  · cases h; exact tabulateLanes_wf _ _
  · contradiction

theorem simdWiden_wf {w lane signed hi a out} (h : simdWiden w lane signed hi a = some out) :
    SimdValWf ⟨w,lane.nextWidth⟩ out := by
  unfold simdWiden at h
  dsimp only at h
  split at h
  · cases h; exact tabulateLanes_wf _ _
  · contradiction

theorem simdNarrow_wf {w lane satSigned a b out} (h : simdNarrow w lane satSigned a b = some out) :
    SimdValWf ⟨w,lane.prevWidth⟩ out := by
  unfold simdNarrow at h
  split at h
  · cases h; exact tabulateLanes_wf _ _
  · contradiction

theorem simdDot4_wf {w signedB a b out} (h : simdDot4 w signedB a b = some out) :
    SimdValWf ⟨w,.u32⟩ out := by
  unfold simdDot4 at h
  split at h
  · cases h; exact tabulateLanes_wf _ _
  · contradiction

theorem simdSelect_wf {w m a b out} (h : simdSelect w m a b = some out) :
    SimdValWf ⟨w,.u8⟩ out := by
  unfold simdSelect at h
  split at h
  · cases h; exact tabulateLanes_wf _ _
  · contradiction

end LambekSpec
