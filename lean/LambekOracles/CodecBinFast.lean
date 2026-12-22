import LambekSpec.CodecBin
import LambekStd.Io

/-! First-order LIRB v1 reader. Each successful read returns the first
unconsumed offset. Only the program boundary requires an empty suffix. -/

namespace LambekOracles.CodecBinFast
open LambekSpec LambekStd

private inductive Read (α : Type) where
  | fail
  | ok (value : α) (pos : UInt64)

-- Expand products into direct calls, threading the cursor left to right.
-- Neither the constructor nor any field reader is passed as a runtime value.
local syntax "fields% " ident ident "(" term:max+ ")" "[" term,* "]" : term
local macro_rules
  | `(fields% $r $p ($ctor $args*) [$f]) =>
    `(match ($f $r $p) with
      | .fail => Read.fail
      | .ok x next => Read.ok ($ctor $args* x) next)
  | `(fields% $r $p ($ctor $args*) [$f, $fs,*]) =>
    `(match ($f $r $p) with
      | .fail => Read.fail
      | .ok x next => fields% $r next ($ctor $args* x) [$fs,*])

private def byte (r : RoBytes) (p : UInt64) : Read UInt8 :=
  if p < r.len then .ok (r.getByte p) (p+1) else .fail

-- In a multi-byte unsigned LEB128 value only the final digit must
-- be nonzero. The input bounds the number of digits, not the value.
private def digits (r : RoBytes) : Nat → UInt64 → Nat → Nat → Read Nat
  | 0, _, _, _ => .fail
  | k+1, p, acc, scale =>
    let b := (r.getByte p).toNat
    if b == 0 then .fail
    else if b < 128 then .ok (acc + b * scale) (p+1)
    else digits r k (p+1) (acc + (b-128) * scale) (128 * scale)

private def nat (r : RoBytes) (p : UInt64) : Read Nat :=
  if p >= r.len then .fail else
  let b := (r.getByte p).toNat
  if b < 128 then .ok b (p+1)
  else digits r (r.len - (p+1)).toNat (p+1) (b-128) 128

private def uint64 (r : RoBytes) (p : UInt64) : Read UInt64 :=
  match nat r p with
  | .fail => .fail
  | .ok n q => if n < 2^64 then .ok (UInt64.ofNat n) q else .fail

-- Every counted element in v1 consumes at least one byte.
private def count (r : RoBytes) (p : UInt64) : Read Nat :=
  match nat r p with
  | .fail => .fail
  | .ok n q => if n ≤ (r.len - q).toNat then .ok n q else .fail

local macro "readList% " name:ident " : " ty:term " using " item:ident : command =>
  `(private def $name (r : RoBytes) (p : UInt64) : Read (List $ty) :=
      match count r p with
      | .fail => .fail
      | .ok n q => loop r n q []
    where
      loop (r : RoBytes) : Nat → UInt64 → List $ty → Read (List $ty)
        | 0, q, acc => .ok acc.reverse q
        | k+1, q, acc =>
          match ($item r q) with
          | .fail => .fail
          | .ok x next => loop r k next (x :: acc))

private def natPair (r : RoBytes) (p : UInt64) : Read (Nat × Nat) :=
  fields% r p (.mk) [nat, nat]

readList% nats : Nat using nat
readList% natPairs : (Nat × Nat) using natPair

local macro "readOption% " name:ident " : " ty:term " using " item:ident : command =>
  `(private def $name (r : RoBytes) (p : UInt64) : Read (Option $ty) :=
      match byte r p with
      | .ok 0 q => .ok none q
      | .ok 1 q => fields% r q (some) [$item]
      | _ => .fail)

readOption% optNat : Nat using nat
readOption% optPair : (Nat × Nat) using natPair

private def bool (r : RoBytes) (p : UInt64) : Read Bool :=
  match byte r p with
  | .ok 0 q => .ok false q
  | .ok 1 q => .ok true q
  | _ => .fail

readOption% optBool : Bool using bool

private def int (r : RoBytes) (p : UInt64) : Read Int :=
  match byte r p with
  | .ok 0 q => fields% r q (.ofNat) [nat]
  | .ok 1 q => fields% r q (.negSucc) [nat]
  | _ => .fail

/-! Names. Check that the scalar's shortest encoding reproduces the input
bytes, as in CodecBin.scalar. Characters and lists occur only in erased proofs. -/

private theorem validStep {b out : ByteArray} (hb : b.IsValidUTF8) (n : Nat)
    (hn : n.isValidChar)
    (eq : out.data.toList = b.data.toList ++ String.utf8EncodeChar (Char.ofNatAux n hn)) :
    out.IsValidUTF8 := by
  obtain ⟨xs, rfl⟩ := hb
  refine ⟨xs ++ [Char.ofNatAux n hn], ByteArray.ext (Array.toList_inj.mp ?_)⟩
  rw [eq]
  simp only [List.utf8Encode, List.toList_data_toByteArray, List.flatMap_append,
    List.flatMap_cons, List.flatMap_nil, List.append_nil]

private theorem scalarValue (n : Nat) (h : n.isValidChar) : (Char.ofNatAux n h).val.toNat = n := rfl

local macro "simpEncoding " : tactic =>
  `(tactic| simp only [ByteArray.data_push, Array.toList_push, List.append_assoc,
     List.cons_append, List.nil_append, String.utf8EncodeChar,
     scalarValue])

private def nameLoop (r : RoBytes) (stop : UInt64) :
    Nat → UInt64 → (b : ByteArray) → b.IsValidUTF8 → Read String
  | 0, p, b, hb =>
    if p = stop then .ok (.ofByteArray b hb) p else .fail
  | k+1, p, b, hb =>
    if p = stop then .ok (.ofByteArray b hb) p else
    let a := r.getByte p
    let x := a.toNat
    if hx : x ≤ 127 then
      nameLoop r stop k (p+1) (b.push a) (validStep hb x
        (Or.inl (Nat.lt_of_le_of_lt hx (by decide))) (by
          simpEncoding
          rw [ite_eq_left hx, UInt8.ofNat_toNat]))
    else if stop - p < 2 then .fail else
    let u := r.getByte (p+1)
    let y := u.toNat % 64
    if x < 224 then
      let n := x % 32 * 64 + y
      if h : 127 < n ∧ n ≤ 2047 ∧ UInt8.ofNat (n / 64 % 32 + 192) = a ∧
          UInt8.ofNat (n % 64 + 128) = u then
        nameLoop r stop k (p+2) ((b.push a).push u) (validStep hb n
          (Or.inl (Nat.lt_of_le_of_lt h.2.1 (by decide))) (by
            simpEncoding
            rw [ite_eq_right (Nat.not_le.mpr h.1), ite_eq_left h.2.1, h.2.2.1, h.2.2.2]))
      else .fail
    else if stop - p < 3 then .fail else
    let v := r.getByte (p+2)
    let z := v.toNat % 64
    if x < 240 then
      let n := x % 16 * 4096 + y * 64 + z
      if h : 2047 < n ∧ n ≤ 65535 ∧ n.isValidChar ∧ UInt8.ofNat (n / 4096 % 16 + 224) = a ∧
          UInt8.ofNat (n / 64 % 64 + 128) = u ∧ UInt8.ofNat (n % 64 + 128) = v then
        nameLoop r stop k (p+3) (((b.push a).push u).push v) (validStep hb n h.2.2.1 (by
          simpEncoding
          rw [ite_eq_right (Nat.not_le.mpr (Nat.lt_trans (by decide : 127 < 2047) h.1)),
            ite_eq_right (Nat.not_le.mpr h.1), ite_eq_left h.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2]))
      else .fail
    else if stop - p < 4 then .fail else
    let w := r.getByte (p+3)
    let n := x % 8 * 262144 + y * 4096 + z * 64 + w.toNat % 64
    if h : 65535 < n ∧ n.isValidChar ∧ UInt8.ofNat (n / 262144 % 8 + 240) = a ∧
        UInt8.ofNat (n / 4096 % 64 + 128) = u ∧ UInt8.ofNat (n / 64 % 64 + 128) = v ∧
        UInt8.ofNat (n % 64 + 128) = w then
      nameLoop r stop k (p+4) ((((b.push a).push u).push v).push w) (validStep hb n h.2.1 (by
        simpEncoding
        rw [ite_eq_right (Nat.not_le.mpr (Nat.lt_trans (by decide : 127 < 65535) h.1)),
          ite_eq_right (Nat.not_le.mpr (Nat.lt_trans (by decide : 2047 < 65535) h.1)),
          ite_eq_right (Nat.not_le.mpr h.1), h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2]))
    else .fail

private def string (r : RoBytes) (p : UInt64) : Read String :=
  match count r p with
  | .fail => .fail
  | .ok n q => nameLoop r (q + UInt64.ofNat n) n q ByteArray.empty ByteArray.isValidUTF8_empty

/-! Dyadic shares. Strict adjacent inequalities imply all the pairwise
inequalities by transitivity. No other v1 table has this restriction. -/

private def dyadic (r : RoBytes) (p : UInt64) : Read PosDyadic :=
  match nat r p with
  | .fail => .fail
  | .ok n q =>
    if odd : n % 2 = 1 then
      match nat r q with
      | .fail => .fail
      | .ok e s =>
        match CodecBin.lePow n e with
        | isTrue le => .ok ⟨n, e, odd, le⟩ s
        | isFalse _ => .fail
    else .fail

readOption% optDyadic : PosDyadic using dyadic

private def coeff (r : RoBytes) (p : UInt64) : Read PosDyadicCoeff :=
  match nat r p with
  | .fail => .fail
  | .ok n q =>
    if odd : n % 2 = 1 then
      match int r q with
      | .ok e s => .ok ⟨n, e, odd⟩ s
      | .fail => .fail
    else .fail

private abbrev Term := Nat × PosDyadicCoeff

private def shareTerm (r : RoBytes) (p : UInt64) : Read Term :=
  fields% r p (.mk) [nat, coeff]

readList% terms : Term using shareTerm

private def increasing : List Term → Bool
  | [] | [_] => true
  | a :: b :: xs => a.1 < b.1 && increasing (b :: xs)

private theorem sorted (xs : List Term) (h : increasing xs = true) :
    xs.Pairwise (fun a b => a.1 < b.1) := by
  induction xs with
  | nil => exact .nil
  | cons a xs ih =>
    cases xs with
    | nil => exact .cons (by intro a ha; cases ha) .nil
    | cons b ys =>
      rw [increasing, Bool.and_eq_true_iff] at h
      have ab := of_decide_eq_true h.1
      have tail := ih h.2
      refine .cons ?_ tail
      intro c hc
      rcases List.mem_cons.mp hc with rfl | mem
      · exact ab
      · exact Nat.lt_trans ab ((List.pairwise_cons.mp tail).1 c mem)

private def share (r : RoBytes) (p : UInt64) : Read ShareExpr :=
  match optDyadic r p with
  | .fail => .fail
  | .ok c q =>
    match terms r q with
    | .fail => .fail
    | .ok xs s =>
      if h : increasing xs = true then
        if ok : c.isSome ∨ xs ≠ [] then .ok ⟨c, xs, sorted xs h, ok⟩ s
        else .fail
      else .fail

/-! Scalar, SIMD, pool and nominal indices. -/

private def intWidth (r : RoBytes) (p : UInt64) : Read IntWidth :=
  match byte r p with
  | .ok 0 q => .ok .u8 q
  | .ok 1 q => .ok .u16 q
  | .ok 2 q => .ok .u32 q
  | .ok 3 q => .ok .u64 q
  | _ => .fail

private def simdWidth (r : RoBytes) (p : UInt64) : Read SimdWidth :=
  match byte r p with
  | .ok 0 q => .ok .v128 q
  | .ok 1 q => .ok .v256 q
  | .ok 2 q => .ok .v512 q
  | _ => .fail

private def simdShape (r : RoBytes) (p : UInt64) : Read SimdShape :=
  fields% r p (.mk) [simdWidth, intWidth]

private def bitsRep (r : RoBytes) (p : UInt64) : Read BitsRep :=
  match byte r p with
  | .ok 0 q => fields% r q (.int) [intWidth]
  | .ok 1 q => fields% r q (.vec) [simdShape]
  | .ok 2 q =>
    match byte r q with
    | .ok 0 s => .ok (.float .f32) s
    | .ok 1 s => .ok (.float .f64) s
    | _ => .fail
  | _ => .fail

private def unOp (r : RoBytes) (p : UInt64) : Read UnOp :=
  match byte r p with
  | .ok 0 q => fields% r q (.bnot) [intWidth]
  | .ok 1 q => fields% r q (.trunc) [intWidth]
  | .ok 2 q => fields% r q (.sext) [intWidth]
  | .ok 3 q => fields% r q (.clz) [intWidth]
  | .ok 4 q => fields% r q (.ctz) [intWidth]
  | .ok 5 q => fields% r q (.bswap) [intWidth]
  | .ok 6 q => fields% r q (.popcnt) [intWidth]
  | _ => .fail

private def aluOp (r : RoBytes) (p : UInt64) : Read AluOp :=
  match byte r p with
  | .ok 0 q => .ok .add q
  | .ok 1 q => .ok .sub q
  | .ok 2 q => .ok .mul q
  | .ok 3 q => .ok .umulhi q
  | .ok 4 q => .ok .smulhi q
  | .ok 5 q => .ok .and q
  | .ok 6 q => .ok .or q
  | .ok 7 q => .ok .xor q
  | .ok 8 q => .ok .shl q
  | .ok 9 q => .ok .shr q
  | .ok 10 q => .ok .sar q
  | .ok 11 q => .ok .rol q
  | .ok 12 q => .ok .ror q
  | .ok 13 q => .ok .eq q
  | .ok 14 q => .ok .lt q
  | .ok 15 q => .ok .le q
  | .ok 16 q => .ok .slt q
  | .ok 17 q => .ok .sle q
  | _ => .fail

private def effectKind (r : RoBytes) (p : UInt64) : Read EffectKind :=
  match byte r p with
  | .ok 0 q => .ok .io q
  | .ok 1 q => .ok .exit q
  | .ok 2 q => .ok .mmio q
  | .ok 3 q => .ok .tau q
  | .ok 4 q => .ok .sync q
  | _ => .fail

private def isaFeat (r : RoBytes) (p : UInt64) : Read IsaFeat :=
  match byte r p with
  | .ok 0 q => .ok .cx16 q
  | .ok 1 q => .ok .avx2 q
  | .ok 2 q => .ok .fma3 q
  | .ok 3 q => .ok .avx512 q
  | .ok 4 q => .ok .neon q
  | .ok 5 q => .ok .ssse3 q
  | .ok 6 q => .ok .pclmul q
  | .ok 7 q => .ok .vpclmul q
  | .ok 8 q => .ok .vnni q
  | .ok 9 q => .ok .popcnt q
  | _ => .fail

private def syncOrder (r : RoBytes) (p : UInt64) : Read SyncOrder :=
  match byte r p with
  | .ok 0 q => .ok .relaxed q
  | .ok 1 q => .ok .acquire q
  | .ok 2 q => .ok .release q
  | .ok 3 q => .ok .acqRel q
  | .ok 4 q => .ok .seqCst q
  | _ => .fail

private def syncScope (r : RoBytes) (p : UInt64) : Read SyncScope :=
  match byte r p with
  | .ok 0 q => .ok .system q
  | .ok 1 q => .ok .dma q
  | _ => .fail

private def syncFenceKind (r : RoBytes) (p : UInt64) : Read SyncFenceKind :=
  match byte r p with
  | .ok 0 q => .ok .acquire q
  | .ok 1 q => .ok .release q
  | .ok 2 q => .ok .acqRel q
  | .ok 3 q => .ok .seqCst q
  | .ok 4 q => .ok .storeStore q
  | _ => .fail

private def atomicRmwOp (r : RoBytes) (p : UInt64) : Read AtomicRmwOp :=
  match byte r p with
  | .ok 0 q => .ok .xchg q
  | .ok 1 q => .ok .add q
  | .ok 2 q => .ok .sub q
  | .ok 3 q => .ok .and q
  | .ok 4 q => .ok .or q
  | .ok 5 q => .ok .xor q
  | _ => .fail

private def callConv (r : RoBytes) (p : UInt64) : Read CallConv :=
  match byte r p with
  | .ok 0 q => .ok .fast q
  | .ok 1 q => .ok .sysv q
  | .ok 2 q => .ok .bare q
  | _ => .fail

private def staticReloc (r : RoBytes) (p : UInt64) : Read StaticReloc :=
  match byte r p with
  | .ok 0 q => fields% r q (.fnPtr) [nat, nat]
  | .ok 1 q => fields% r q (.staticPtr) [nat, nat, nat]
  | _ => .fail

readList% staticRelocs : StaticReloc using staticReloc

private def simdBinOp (r : RoBytes) (p : UInt64) : Read SimdBinOp :=
  match byte r p with
  | .ok 0 q => .ok .add q
  | .ok 1 q => .ok .sub q
  | .ok 2 q => .ok .and q
  | .ok 3 q => .ok .or q
  | .ok 4 q => .ok .xor q
  | .ok 5 q => .ok .umin q
  | .ok 6 q => .ok .umax q
  | .ok 7 q => .ok .smin q
  | .ok 8 q => .ok .smax q
  | .ok 9 q => .ok .eq q
  | .ok 10 q => .ok .lt q
  | .ok 11 q => .ok .slt q
  | .ok 12 q => .ok .hadd q
  | .ok 13 q => .ok .mul q
  | .ok 14 q => .ok .andnot q
  | .ok 15 q => .ok .uaddSat q
  | .ok 16 q => .ok .usubSat q
  | .ok 17 q => .ok .saddSat q
  | .ok 18 q => .ok .ssubSat q
  | .ok 19 q => .ok .umulhi q
  | .ok 20 q => .ok .smulhi q
  | _ => .fail

private def simdShiftOp (r : RoBytes) (p : UInt64) : Read SimdShiftOp :=
  match byte r p with
  | .ok 0 q => .ok .shl q
  | .ok 1 q => .ok .shr q
  | .ok 2 q => .ok .sar q
  | _ => .fail

private def simdOp (r : RoBytes) (p : UInt64) : Read SimdOp :=
  match byte r p with
  | .ok 0 q => fields% r q (.bin) [simdBinOp, simdShape]
  | .ok 1 q => fields% r q (.shift) [simdShiftOp, simdShape]
  | .ok 2 q => fields% r q (.splat) [simdShape]
  | .ok 3 q => fields% r q (.extract) [simdShape, nat]
  | .ok 4 q => fields% r q (.insert) [simdShape, nat]
  | .ok 5 q => fields% r q (.hsum) [simdShape]
  | .ok 6 q => fields% r q (.bitcast) [simdShape, simdShape]
  | .ok 7 q => fields% r q (.permute) [simdWidth]
  | .ok 8 q => fields% r q (.alignr) [simdWidth, nat]
  | .ok 9 q => fields% r q (.clmul) [simdWidth, nat]
  | .ok 10 q => fields% r q (.bitmask) [simdShape]
  | .ok 11 q => fields% r q (.widen) [simdWidth, intWidth, bool, bool]
  | .ok 12 q => fields% r q (.narrow) [simdWidth, intWidth, optBool]
  | .ok 13 q => fields% r q (.dot4) [simdWidth, bool]
  | .ok 14 q => fields% r q (.select) [simdWidth]
  | _ => .fail

private def declPool (r : RoBytes) (p : UInt64) : Read DeclPool :=
  match byte r p with
  | .ok 0 q => .ok .static q
  | .ok 1 q => fields% r q (.param) [nat]
  | _ => .fail

private def packPool (r : RoBytes) (p : UInt64) : Read PackPool :=
  match byte r p with
  | .ok 0 q => .ok .static q
  | .ok 1 q => fields% r q (.param) [nat]
  | .ok 2 q => fields% r q (.local) [nat]
  | _ => .fail

private def poolRef (r : RoBytes) (p : UInt64) : Read PoolRef :=
  match byte r p with
  | .ok 0 q => .ok .static q
  | .ok 1 q => fields% r q (.var) [nat]
  | _ => .fail

private def posExpr (r : RoBytes) (p : UInt64) : Read PosExpr :=
  match byte r p with
  | .ok 0 q => fields% r q (.var) [nat]
  | .ok 1 q => fields% r q (.offset) [nat, nat]
  | _ => .fail

private def readPerm (r : RoBytes) (p : UInt64) : Read ReadPerm :=
  match byte r p with
  | .ok 0 q => fields% r q (.share) [share]
  | .ok 1 q => .ok .imm q
  | _ => .fail

private def memPerm (r : RoBytes) (p : UInt64) : Read MemPerm :=
  match byte r p with
  | .ok 0 q => .ok .uninit q
  | .ok 1 q => fields% r q (.read) [readPerm]
  | _ => .fail

private def poolMode (r : RoBytes) (p : UInt64) : Read PoolMode :=
  match byte r p with
  | .ok 0 q => .ok .rw q
  | .ok 1 q => fields% r q (.ro) [bool]
  | _ => .fail

readList% poolRefs : PoolRef using poolRef

readList% packPools : PackPool using packPool

readList% declPools : DeclPool using declPool

local macro "packOwner% " r:ident p:ident pool:ident : term =>
  `(match (byte $r $p) with
    | .ok 0 q => .ok .own q
    | .ok 1 q => fields% $r q (.ro) [$pool]
    | _ => .fail)

private def packOwner (r : RoBytes) (p : UInt64) : Read (PackOwner PoolRef) :=
  packOwner% r p poolRef

private def packOwnerInDecl (r : RoBytes) (p : UInt64) : Read (PackOwner PackPool) :=
  packOwner% r p packPool

private def nomMap (r : RoBytes) (p : UInt64) : Read (NomMap (List Nat)) :=
  fields% r p (.mk) [nats, nats, nats, nats, nats, nats]

private def nomQuant (r : RoBytes) (p : UInt64) : Read NomQuant :=
  fields% r p (.mk) [nats, nats, nats, nats, nats]

private def poolImage (r : RoBytes) (p : UInt64) : Read (Nat × PoolRef) :=
  fields% r p (.mk) [nat, poolRef]

readList% poolImages : (Nat × PoolRef) using poolImage

private def posImage (r : RoBytes) (p : UInt64) : Read (Nat × PosExpr) :=
  fields% r p (.mk) [nat, posExpr]

readList% posImages : (Nat × PosExpr) using posImage

private def shareImage (r : RoBytes) (p : UInt64) : Read (Nat × ShareExpr) :=
  fields% r p (.mk) [nat, share]

readList% shareImages : (Nat × ShareExpr) using shareImage

private def existsWits (r : RoBytes) (p : UInt64) : Read ExistsWits :=
  fields% r p (.mk) [natPairs, poolImages, natPairs, natPairs, posImages]

private def funcQuant (r : RoBytes) (p : UInt64) : Read FuncQuant :=
  fields% r p (.mk) [nomMap, nats, nats, nomQuant]

private def callSubst (r : RoBytes) (p : UInt64) : Read CallSubst :=
  fields% r p (.mk) [natPairs, poolImages, natPairs, natPairs, natPairs, posImages, shareImages]

/-! Types and declarations. Pool parameters specialize at expansion time. -/

local macro "owner% " r:ident p:ident pool:ident : term =>
  `(match (byte $r $p) with
    | .ok 0 q => fields% $r q (.cell) [nat]
    | .ok 1 q => fields% $r q (.pool) [$pool, bool]
    | _ => .fail)

private def owner (r : RoBytes) (p : UInt64) : Read (Owner PoolRef) :=
  owner% r p poolRef

private def packPoolOwner (r : RoBytes) (p : UInt64) : Read (Owner PackPool) :=
  owner% r p packPool

private def slotRep (r : RoBytes) (p : UInt64) : Read SlotRep :=
  match byte r p with
  | .ok 0 q => fields% r q (.word) [bool]
  | .ok 1 q => .ok .ptr q
  | .ok 2 q => .ok .optPtr q
  | _ => .fail

readList% slotReps : SlotRep using slotRep

private def discSpec (r : RoBytes) (p : UInt64) : Read DiscSpec :=
  match byte r p with
  | .ok 0 q => .ok .unit q
  | .ok 1 q => fields% r q (.tag) [nat, intWidth]
  | .ok 2 q => fields% r q (.nicheZero) [nat]
  | _ => .fail

private def packDisc (r : RoBytes) (p : UInt64) : Read PackDisc :=
  match byte r p with
  | .ok 0 q => .ok .unit q
  | .ok 1 q => .ok .tag q
  | .ok 2 q => fields% r q (.nicheNull) [nat]
  | .ok 3 q => fields% r q (.nicheZero) [nat]
  | _ => .fail

local macro "elemTy% " r:ident p:ident pools:ident : term =>
  `(match (byte $r $p) with
    | .ok 0 q => fields% $r q (.bits) [bitsRep, bool]
    | .ok 1 q => fields% $r q (.data) [nat, $pools]
    | .ok 2 q => fields% $r q (.pack) [nat, $pools, slotReps]
    | _ => .fail)

private def elemTy (r : RoBytes) (p : UInt64) : Read (ElemTy PoolRef) :=
  elemTy% r p poolRefs

private def packElemTy (r : RoBytes) (p : UInt64) : Read (ElemTy PackPool) :=
  elemTy% r p packPools

private def declElem (r : RoBytes) (p : UInt64) : Read (ElemTy DeclPool) :=
  elemTy% r p declPools

private def fieldLayout (r : RoBytes) (p : UInt64) : Read FieldLayout :=
  fields% r p (.mk) [nat, declElem]

readList% fieldLayouts : FieldLayout using fieldLayout

private def armLayout (r : RoBytes) (p : UInt64) : Read ArmLayout :=
  fields% r p (.mk) [fieldLayouts, natPairs]

readList% armLayouts : ArmLayout using armLayout

private def containerLayout (r : RoBytes) (p : UInt64) : Read ContainerLayout :=
  fields% r p (.mk) [nat, nat, discSpec, armLayouts, nat]

local macro "atomicTy% " r:ident p:ident pools:ident : term =>
  `(match (byte $r $p) with
    | .ok 0 q => fields% $r q (.scalar) [intWidth]
    | .ok 1 q => fields% $r q (.pair128) [nat]
    | .ok 2 q => fields% $r q (.ptr) [nat, $pools]
    | _ => .fail)

private def atomicTy (r : RoBytes) (p : UInt64) : Read (AtomicTy PoolRef) :=
  atomicTy% r p poolRefs

private def packAtomicTy (r : RoBytes) (p : UInt64) : Read (AtomicTy PackPool) :=
  atomicTy% r p packPools

private def poolArg (r : RoBytes) (p : UInt64) : Read (PoolRef × Nat) :=
  fields% r p (.mk) [poolRef, nat]

readList% poolArgs : (PoolRef × Nat) using poolArg

private def packPoolArg (r : RoBytes) (p : UInt64) : Read (PackPool × Nat) :=
  fields% r p (.mk) [packPool, nat]

readList% packPoolArgs : (PackPool × Nat) using packPoolArg

local macro "valTy% " r:ident p:ident pool:ident args:ident elem:ident own:ident pools:ident packOwn:ident : term =>
  `(match (byte $r $p) with
    | .ok 0 q => fields% $r q (.bits) [bitsRep]
    | .ok 1 q => .ok .nz q
    | .ok 2 q => fields% $r q (.fnPtr) [nat]
    | .ok 3 q => fields% $r q (.closure) [$pool, nat, nat, $args]
    | .ok 4 q => fields% $r q (.mmioPtr) [intWidth]
    | .ok 5 q => fields% $r q (.ptr) [$elem, $own, posExpr, posExpr]
    | .ok 6 q => fields% $r q (.len) [nat, posExpr, posExpr]
    | .ok 7 q => fields% $r q (.idx) [nat, posExpr, posExpr]
    | .ok 8 q => fields% $r q (.cut) [nat, posExpr, posExpr]
    | .ok 9 q => fields% $r q (.isOne) [nat, posExpr, posExpr]
    | .ok 10 q => fields% $r q (.eqPos) [posExpr, posExpr]
    | .ok 11 q => fields% $r q (.ltPos) [posExpr, posExpr]
    | .ok 12 q => fields% $r q (.align) [nat, posExpr, nat]
    | .ok 13 q => fields% $r q (.packTag) [nat, $pools, nat, $packOwn]
    | .ok 14 q => fields% $r q (.packSlot) [nat, $pools, nat, nat, bool, $packOwn]
    | .ok 15 q => fields% $r q (.threadId) [nat]
    | _ => .fail)

private def valTy (r : RoBytes) (p : UInt64) : Read (ValTy PoolRef) :=
  valTy% r p poolRef poolArgs elemTy owner poolRefs packOwner

private def packValTy (r : RoBytes) (p : UInt64) : Read (ValTy PackPool) :=
  valTy% r p packPool packPoolArgs packElemTy packPoolOwner packPools packOwnerInDecl

local macro "capTy% " r:ident p:ident elem:ident pool:ident pools:ident atomic:ident : term =>
  `(match (byte $r $p) with
    | .ok 0 q => fields% $r q (.mem) [$elem, nat, posExpr, posExpr, memPerm]
    | .ok 1 q => fields% $r q (.pad) [nat, posExpr, posExpr, memPerm]
    | .ok 2 q => fields% $r q (.tagTok) [nat, nat, nat, posExpr, posExpr, nat, nat, memPerm]
    | .ok 3 q => fields% $r q (.base) [nat, posExpr, posExpr]
    | .ok 4 q => fields% $r q (.poolCap) [$pool, readPerm, poolMode]
    | .ok 5 q => fields% $r q (.poolDead) [$pool]
    | .ok 6 q => fields% $r q (.reclaim) [$pool, $elem, nat, posExpr, posExpr, memPerm]
    | .ok 7 q => fields% $r q (.brand) [nat]
    | .ok 8 q => fields% $r q (.packCap) [nat, $pools, nat]
    | .ok 9 q => fields% $r q (.stackTop) [nat, nat]
    | .ok 10 q => fields% $r q (.stackFrame) [nat, posExpr, posExpr, nat, nat, nat, nat, nat]
    | .ok 11 q => fields% $r q (.effect) [effectKind]
    | .ok 12 q => fields% $r q (.feat) [isaFeat]
    | .ok 13 q => fields% $r q (.opaque) [nat, nat, share, bool]
    | .ok 14 q => fields% $r q (.atomic) [$atomic, nat, posExpr, posExpr, share]
    | .ok 15 q => fields% $r q (.threadHandle) [nat, nat, callSubst]
    | _ => .fail)

private def capTy (r : RoBytes) (p : UInt64) : Read (CapTy PoolRef) :=
  capTy% r p elemTy poolRef poolRefs atomicTy

private def packCapTy (r : RoBytes) (p : UInt64) : Read (CapTy PackPool) :=
  capTy% r p packElemTy packPool packPools packAtomicTy

readList% packVals : (ValTy PackPool) using packValTy

readList% packCaps : (CapTy PackPool) using packCapTy

readList% valTypes : (ValTy PoolRef) using valTy

readList% capTypes : (CapTy PoolRef) using capTy

private def packArm (r : RoBytes) (p : UInt64) : Read PackArm :=
  fields% r p (.mk) [nomQuant, packVals, packVals, packCaps]

readList% packArms : PackArm using packArm

private def packDecl (r : RoBytes) (p : UInt64) : Read PackDecl :=
  fields% r p (.mk) [nat, packDisc, nat, packArms, bool, bool]

private def funcSig (r : RoBytes) (p : UInt64) : Read FuncSig :=
  fields% r p (.mk) [funcQuant, valTypes, capTypes, valTypes, capTypes]

-- Only static payloads are byte lists in the result. Read backward
-- into the final spine so no temporary reversed copy is needed.
private def staticBytes (r : RoBytes) (p : UInt64) : Read (List UInt8) :=
  match count r p with
  | .fail => .fail
  | .ok n q =>
    let stop := q + UInt64.ofNat n
    .ok (loop r n stop []) stop
where
  loop (r : RoBytes) : Nat → UInt64 → List UInt8 → List UInt8
    | 0, _, acc => acc
    | k+1, q, acc => loop r k (q-1) (r.getByte (q-1) :: acc)

private def staticDecl (r : RoBytes) (p : UInt64) : Read StaticDecl :=
  fields% r p (.mk) [nat, nat, declElem, staticBytes, staticRelocs]

readList% staticDecls : StaticDecl using staticDecl

private def externDecl (r : RoBytes) (p : UInt64) : Read ExternDecl :=
  fields% r p (.mk) [nat, callConv, string, funcSig, nat]

readList% externDecls : ExternDecl using externDecl

/-! Instructions and narrowing. -/

private def pureOp (r : RoBytes) (p : UInt64) : Read PureOp :=
  match byte r p with
  | .ok 0 q => fields% r q (.const) [intWidth, uint64]
  | .ok 1 q => .ok .toWord q
  | .ok 2 q => fields% r q (.unop) [unOp]
  | .ok 3 q => fields% r q (.alu) [aluOp]
  | .ok 4 q => fields% r q (.divNz) [bool, bool]
  | .ok 5 q => .ok .ptrAddr q
  | .ok 6 q => .ok .ptrEq q
  | .ok 7 q => fields% r q (.simd) [simdOp, nats]
  | .ok 8 q => fields% r q (.select) [intWidth]
  | _ => .fail

private def ghostOp (r : RoBytes) (p : UInt64) : Read GhostOp :=
  match byte r p with
  | .ok 0 q => fields% r q (.castPosVal) [nat, nat, nat, bool]
  | .ok 1 q => fields% r q (.castPosCap) [nat, bool, nat, nat]
  | .ok 2 q => fields% r q (.alignWeaken) [nat, nat, nat]
  | .ok 3 q => fields% r q (.alignStep) [nat, nat, nat]
  | .ok 4 q => fields% r q (.memSplit) [nat, nat, nat, nat, nat]
  | .ok 5 q => fields% r q (.joinMem) [nat, nat, nat]
  | .ok 6 q => fields% r q (.splitCap) [nat, nat, nat, share, share]
  | .ok 7 q => fields% r q (.joinCap) [nat, nat, nat]
  | .ok 8 q => fields% r q (.dupImm) [nat, nat, nat]
  | .ok 9 q => fields% r q (.dropImm) [nat]
  | .ok 10 q => fields% r q (.splitFields) [nat, nat, nats, nats]
  | .ok 11 q => fields% r q (.joinFields) [nat, nat, memPerm, nats, nats, nat, nat, poolRefs]
  | .ok 12 q => fields% r q (.splitUninitVariant) [nat, nat, nat, nat, nat, nats, nats]
  | .ok 13 q => fields% r q (.dropTag) [nat, nat]
  | .ok 14 q =>
    fields% r q (.joinVariant) [nat, nat, nat, memPerm, nat, nats, nats, nat, nat, poolRefs]
  | .ok 15 q => fields% r q (.padUninit) [nat, nat]
  | .ok 16 q => fields% r q (.uninitPad) [nat, nat, memPerm]
  | .ok 17 q => fields% r q (.dropMem) [nat, nat]
  | .ok 18 q => fields% r q (.emptyMem) [bool, nat, nat]
  | .ok 19 q => fields% r q (.castMem) [elemTy, nat, nat, nat, nat, nat, nat]
  | .ok 20 q => fields% r q (.uncastMem) [nat, nat, optPair]
  | .ok 21 q => fields% r q (.brandNew) [nat, nat]
  | .ok 22 q => fields% r q (.dropBrand) [nat]
  | .ok 23 q => fields% r q (.poolNew) [nat, nat, poolMode]
  | .ok 24 q => fields% r q (.staticCap) [nat]
  | .ok 25 q => fields% r q (.deposit) [nat, nat, nat, nat, nat]
  | .ok 26 q => fields% r q (.reclaimUninit) [nat, nat, nat]
  | .ok 27 q => fields% r q (.joinReclaim) [nat, nat, nat]
  | .ok 28 q => fields% r q (.reclaimSplit) [nat, nat, nat, nat, nat]
  | .ok 29 q => fields% r q (.poolDestroy) [nat, nat]
  | .ok 30 q => fields% r q (.redeem) [nat, nat, nat]
  | .ok 31 q => fields% r q (.promoteAtomic) [nat, nat, nat, optNat, nat]
  | .ok 32 q => fields% r q (.demoteAtomic) [nat, nat, nat, optNat, nat]
  | _ => .fail

private def outPack (r : RoBytes) (p : UInt64) : Read (Nat × Option Nat) :=
  fields% r p (.mk) [nat, optNat]

readOption% optOutPack : (Nat × Option Nat) using outPack

private def memOp (r : RoBytes) (p : UInt64) : Read MemOp :=
  match byte r p with
  | .ok 0 q => fields% r q (.load) [nat, nat, nat, nats, optNat, nats, optOutPack]
  | .ok 1 q => fields% r q (.store) [nat, nat, nat, nats, optNat, nats]
  | .ok 2 q => fields% r q (.put) [nat, nat, nat, nat, nats, optNat, nats, optNat]
  | .ok 3 q => fields% r q (.take) [nat, nat, nat, nat, nats, optNat, nats, optOutPack]
  | .ok 4 q => fields% r q (.putTag) [nat, nat, nat, nat, nat, nat]
  | .ok 5 q =>
    fields% r q (.mkPack) [nat, poolRefs, nat, nat, existsWits, optNat, nats, optNat, nats, nats,
      nats]
  | .ok 6 q =>
    fields% r q (.openPack) [nat, poolRefs, nat, nomQuant, nats, optNat, nats, nats, nats]
  | .ok 7 q => fields% r q (.splitCut) [nat, nat, nat, nat, nat]
  | .ok 8 q => fields% r q (.splitIdxPos) [nat, nat, nat, nat, nat, nat, nat]
  | .ok 9 q => fields% r q (.lenJoin) [nat, nat, nat]
  | .ok 10 q => fields% r q (.lenBytes) [nat, nat, nat]
  | .ok 11 q => fields% r q (.oneLen) [nat, nat]
  | .ok 12 q => fields% r q (.zeroLen) [nat, nat, nat, bool]
  | .ok 13 q => fields% r q (.ptrSplit) [nat, nat, nat, nat, nat, nat]
  | .ok 14 q => fields% r q (.ptrJoin) [nat, nat, nat]
  | .ok 15 q => fields% r q (.ptrField) [nat, nat, nat, nat, nat, nat, nat]
  | .ok 16 q =>
    fields% r q (.pushStack) [nat, nat, nat, nat, nat, nat, nat, nat, nat, nat, nat, nat, nat]
  | .ok 17 q => fields% r q (.popStack) [nat, nat, nat, nat, nat]
  | .ok 18 q => fields% r q (.freeCell) [nat, nat, nat]
  | .ok 19 q => fields% r q (.staticPtr) [nat, nat, nat, nat, nat]
  | .ok 20 q => fields% r q (.mkFnPtr) [nat, nat, nat]
  | .ok 21 q => fields% r q (.mkClosure) [nat, nat, nat, nat, nat, nat, poolArgs]
  | _ => .fail

private def fenceKind (r : RoBytes) (p : UInt64) : Read FenceKind :=
  match byte r p with
  | .ok 0 q => .ok .compiler q
  | .ok 1 q => fields% r q (.mem) [syncFenceKind, syncScope]
  | .ok 2 q => .ok .globalExpedited q
  | _ => .fail

private def effectOp (r : RoBytes) (p : UInt64) : Read EffectOp :=
  match byte r p with
  | .ok 0 q => fields% r q (.ioEmit) [nat, nat]
  | .ok 1 q => fields% r q (.mmioLoad) [nat, intWidth, nat, nat]
  | .ok 2 q => fields% r q (.mmioStore) [intWidth, nat, nat, nat]
  | .ok 3 q =>
    fields% r q (.atomicLoad) [atomicTy, syncOrder, syncScope, nat, nat, nat, nat, optNat, optNat,
      nats, optNat]
  | .ok 4 q =>
    fields% r q (.atomicStore) [atomicTy, syncOrder, syncScope, nat, nat, nats, nat, nat, optNat,
      optNat]
  | .ok 5 q =>
    fields% r q (.atomicRmw) [atomicRmwOp, intWidth, syncOrder, syncScope, nat, nat, nat, optNat,
      nat, nat]
  | .ok 6 q =>
    fields% r q (.atomicCas) [atomicTy, bool, syncOrder, syncOrder, syncScope, nat, nat, nats,
      nats, nats, nat, nat, nat, optNat, optNat, optNat]
  | .ok 7 q => fields% r q (.fence) [fenceKind, nat, nats, nats]
  | .ok 8 q => fields% r q (.atomicWaitEq) [intWidth, nat, nat, nat, nat, nat]
  | .ok 9 q => fields% r q (.cpuRelax) [nat]
  | _ => .fail

private def instr (r : RoBytes) (p : UInt64) : Read Instr :=
  match byte r p with
  | .ok 0 q => fields% r q (.pure) [pureOp, nats, nat]
  | .ok 1 q => fields% r q (.ghost) [ghostOp]
  | .ok 2 q => fields% r q (.mem) [memOp]
  | .ok 3 q => fields% r q (.effect) [effectOp]
  | _ => .fail

private def matchArmSpec (r : RoBytes) (p : UInt64) : Read MatchArmSpec :=
  fields% r p (.mk) [nat, nats, nats]

readList% cellArms : MatchArmSpec using matchArmSpec

readList% armPairs : (List (Nat × Nat)) using natPairs

private def matchArmSpecs (r : RoBytes) (p : UInt64) : Read MatchArmSpecs :=
  match byte r p with
  | .ok 0 q => fields% r q (.cell) [cellArms]
  | .ok 1 q => fields% r q (.pool) [armPairs]
  | _ => .fail

private def openPackArmSpec (r : RoBytes) (p : UInt64) : Read OpenPackArmSpec :=
  fields% r p (.mk) [nomQuant, nats, nats, nats]

readList% openPackArmSpecs : OpenPackArmSpec using openPackArmSpec

private def narrowCond (r : RoBytes) (p : UInt64) : Read NarrowCond :=
  match byte r p with
  | .ok 0 q => fields% r q (.brSwitch) [nat, nat]
  | .ok 1 q => fields% r q (.brNz) [nat, nat]
  | .ok 2 q => fields% r q (.brLt) [nat, nat, nat]
  | .ok 3 q => fields% r q (.brLe) [nat, nat, nat]
  | .ok 4 q => fields% r q (.brUnconsLen) [nat, nat, nat, nat, nat]
  | .ok 5 q => fields% r q (.brTakeBytes) [nat, nat, nat, nat, nat]
  | .ok 6 q => fields% r q (.brLtIdx) [nat, nat, nat, nat, nat, nat, nat, nat, nat]
  | .ok 7 q => fields% r q (.brAdj) [nat, nat, nat, nat]
  | .ok 8 q => fields% r q (.brAligned) [nat, nat, nat]
  | .ok 9 q => fields% r q (.brDivLen) [nat, nat, nat]
  | .ok 10 q => fields% r q (.brPoolCastPod) [elemTy, nat, nat, nat, nat]
  | .ok 11 q => fields% r q (.brAllocCell) [nat, nat, nat, nat, nat, nat, nat, nat, nat, nat, nat]
  | .ok 12 q => fields% r q (.brMatch) [nat, nat, nat, nat, matchArmSpecs]
  | .ok 13 q =>
    fields% r q (.brOpenPack) [nat, poolRefs, nat, optNat, nats, optNat, openPackArmSpecs]
  | .ok 14 q => fields% r q (.brSpawn) [nat, nats, nats, nat, nat, nat, nat, callSubst]
  | .ok 15 q => fields% r q (.brHasFeat) [isaFeat, nat]
  | _ => .fail

private def callTarget (r : RoBytes) (p : UInt64) : Read CallTarget :=
  match byte r p with
  | .ok 0 q => fields% r q (.direct) [nat]
  | .ok 1 q => fields% r q (.indirect) [nat]
  | .ok 2 q => fields% r q (.closure) [nat]
  | .ok 3 q => fields% r q (.extern) [nat]
  | _ => .fail

/-! Preorder expressions. Each nested tree consumes a tag. A branch
also consumes a count before its first arm, and each subsequent arm
follows a complete tree. Thus the remaining byte count bounds both
recursions, including the transitions between them. -/

private def valPort (r : RoBytes) (p : UInt64) : Read (Nat × ValTy PoolRef) :=
  fields% r p (.mk) [nat, valTy]

private def capPort (r : RoBytes) (p : UInt64) : Read (Nat × CapTy PoolRef) :=
  fields% r p (.mk) [nat, capTy]

readList% valPorts : (Nat × ValTy PoolRef) using valPort
readList% capPorts : (Nat × CapTy PoolRef) using capPort

private inductive LinearPrefix where
  | step (i : Instr)
  | call (target : CallTarget) (argVals argCaps dstVals dstCaps : List Nat)
      (subst : CallSubst) (quant : NomQuant)
  | threadJoin (handle task : Nat) (dstVals dstCaps : List Nat) (quant : NomQuant)

private def unwindPrefix : List LinearPrefix → Expr → Expr
  | [], e => e
  | .step i :: ps, e => unwindPrefix ps (.step i e)
  | .call t av ac dv dc s q :: ps, e => unwindPrefix ps (.call t av ac dv dc s q e)
  | .threadJoin h k dv dc q :: ps, e => unwindPrefix ps (.threadJoin h k dv dc q e)

private def callPrefix (r : RoBytes) (p : UInt64) : Read LinearPrefix :=
  fields% r p (.call) [callTarget, nats, nats, nats, nats, callSubst, nomQuant]

private def joinPrefix (r : RoBytes) (p : UInt64) : Read LinearPrefix :=
  fields% r p (.threadJoin) [nat, nat, nats, nats, nomQuant]

mutual
  private def treeAux : List LinearPrefix → Nat → RoBytes → UInt64 → Read Expr
    | _, 0, _, _ => .fail
    | acc, k+1, r, p =>
      match byte r p with
      | .ok 0 q =>
        match instr r q with
        | .fail => .fail
        | .ok i s => treeAux (.step i :: acc) k r s
      | .ok 1 q =>
        match callPrefix r q with
        | .fail => .fail
        | .ok c s => treeAux (c :: acc) k r s
      | .ok 2 q =>
        match joinPrefix r q with
        | .fail => .fail
        | .ok j s => treeAux (j :: acc) k r s
      | .ok 3 q =>
        match fields% r q (Expr.jp) [nat, valPorts, capPorts, nomQuant, treeAux [] k, treeAux [] k] with
        | .fail => .fail
        | .ok e s => .ok (unwindPrefix acc e) s
      | .ok 4 q =>
        match fields% r q (Expr.loop) [nats, nats, existsWits, valPorts, capPorts, nomQuant, treeAux [] k] with
        | .fail => .fail
        | .ok e s => .ok (unwindPrefix acc e) s
      | .ok 5 q =>
        match narrowCond r q with
        | .fail => .fail
        | .ok cond s =>
          match count r s with
          | .fail => .fail
          | .ok n t =>
            match arms k n [] r t with
            | .fail => .fail
            | .ok es u => .ok (unwindPrefix acc (.branch cond es)) u
      | .ok 6 q =>
        match fields% r q (Expr.jmp) [nat, nats, nats, existsWits] with
        | .fail => .fail
        | .ok e s => .ok (unwindPrefix acc e) s
      | .ok 7 q =>
        match fields% r q (Expr.contLoop) [nats, nats, existsWits] with
        | .fail => .fail
        | .ok e s => .ok (unwindPrefix acc e) s
      | .ok 8 q =>
        match fields% r q (Expr.tailCall) [callTarget, nats, nats, callSubst, existsWits] with
        | .fail => .fail
        | .ok e s => .ok (unwindPrefix acc e) s
      | .ok 9 q =>
        match fields% r q (Expr.ret) [nats, nats, existsWits] with
        | .fail => .fail
        | .ok e s => .ok (unwindPrefix acc e) s
      | .ok 10 q =>
        match fields% r q (Expr.exit) [nat, nat] with
        | .fail => .fail
        | .ok e s => .ok (unwindPrefix acc e) s
      | .ok 11 q =>
        match fields% r q (Expr.trap) [nat] with
        | .fail => .fail
        | .ok e s => .ok (unwindPrefix acc e) s
      | _ => .fail

  private def arms : Nat → Nat → List Expr → RoBytes → UInt64 → Read (List Expr)
    | _, 0, acc, _, p => .ok acc.reverse p
    | 0, _+1, _, _, _ => .fail
    | k+1, n+1, acc, r, p =>
      match treeAux [] k r p with
      | .fail => .fail
      | .ok a q => arms k n (a :: acc) r q
end

private def tree (k : Nat) (r : RoBytes) (p : UInt64) : Read Expr :=
  treeAux [] k r p

private def body (r : RoBytes) (p : UInt64) : Read Expr :=
  tree (r.len - p).toNat r p

private def func (r : RoBytes) (p : UInt64) : Read Func :=
  fields% r p (.mk) [nat, callConv, funcQuant, valPorts, capPorts, valTypes, capTypes,
    body, nat, nat, nat]

readList% funcs : Func using func

private def mkSymbol (name : String) (id : Nat) (cc : CallConv) (sig : FuncSig) :=
  (name, id, cc, sig)

private def symbol (r : RoBytes) (p : UInt64) : Read (String × Nat × CallConv × FuncSig) :=
  fields% r p (mkSymbol) [string, nat, callConv, funcSig]

private def layoutEntry (r : RoBytes) (p : UInt64) : Read (Nat × ContainerLayout) :=
  fields% r p (.mk) [nat, containerLayout]

private def packEntry (r : RoBytes) (p : UInt64) : Read (Nat × PackDecl) :=
  fields% r p (.mk) [nat, packDecl]

private def sigEntry (r : RoBytes) (p : UInt64) : Read (Nat × FuncSig) :=
  fields% r p (.mk) [nat, funcSig]

readList% symbols : (String × Nat × CallConv × FuncSig) using symbol
readList% schema : (Nat × ContainerLayout) using layoutEntry
readList% packs : (Nat × PackDecl) using packEntry
readList% sigs : (Nat × FuncSig) using sigEntry

private def moduleIface (r : RoBytes) (p : UInt64) : Read ModuleIface :=
  fields% r p (.mk) [symbols, symbols, schema, packs, sigs]

readOption% optIface : ModuleIface using moduleIface

private def mkProg (ww : WordWidth) (layouts : Schema) (ps : PackTable) (ss : List (Nat × FuncSig))
    (data : List StaticDecl) (ext : List ExternDecl) (fs : List Func)
    (main : FuncId) (tau recurs foreign : Bool) (iface : Option ModuleIface) : Prog :=
  ⟨layouts, ps, ss, data, ext, fs, main, tau, recurs, foreign, iface, ww⟩

private def prog (ww : WordWidth) (r : RoBytes) (p : UInt64) : Read Prog :=
  fields% r p (mkProg ww) [schema, packs, sigs, staticDecls, externDecls, funcs,
    nat, bool, bool, bool, optIface]

/-! First-order LIRB v1 function writer. The field order and tags mirror
CodecBin.func. Each field prepends its bytes to the supplied suffix. -/
namespace Writer
private abbrev Bytes := List UInt8

-- Expand the product directly, so no codec or closure reaches extraction.
local syntax "emit% " term:max "[" term,* "]" : term
local macro_rules
  | `(emit% $ts [$f]) => `($f $ts)
  | `(emit% $ts [$f, $fs,*]) => `($f (emit% $ts [$fs,*]))

local macro "writeList% " name:ident " : " ty:term " using " item:ident : command =>
  `(private def $name (xs : List $ty) (ts : Bytes) : Bytes :=
      CodecBin.putVarNat xs.length (loop xs ts)
    where
      loop : List $ty → Bytes → Bytes
        | [], tail => tail
        | x::rest, tail => $item x (loop rest tail))

local macro "writeOption% " name:ident " : " ty:term " using " item:ident : command =>
  `(private def $name (x : Option $ty) (ts : Bytes) : Bytes :=
      match x with
      | none => 0 :: ts
      | some a => 1 :: $item a ts)

private def putNat (n : Nat) (ts : Bytes) := CodecBin.putVarNat n ts
private def putUint64 (n : UInt64) (ts : Bytes) := putNat n.toNat ts
private def putDyadic (d : PosDyadic) (ts : Bytes) := putNat d.num (putNat d.exp ts)

private def putBool (v : Bool) (ts : Bytes) : Bytes :=
  match v with
  | .false => 0 :: ts
  | .true => 1 :: ts

private def putInt (v : Int) (ts : Bytes) : Bytes :=
  match v with
  | .ofNat n => 0 :: putNat n ts
  | .negSucc n => 1 :: putNat n ts

private def putCoeff (v : PosDyadicCoeff) (ts : Bytes) : Bytes :=
  emit% ts [putNat v.num, putInt v.exp]

writeOption% putOptDyadic : PosDyadic using putDyadic

private def putNatCoeffPair (v : (Nat × PosDyadicCoeff)) (ts : Bytes) :=
  putNat v.1 (putCoeff v.2 ts)

writeList% putNatCoeffPairs : (Nat × PosDyadicCoeff) using putNatCoeffPair

private def putShare (v : ShareExpr) (ts : Bytes) : Bytes :=
  emit% ts [putOptDyadic v.const, putNatCoeffPairs v.terms]

private def putIntWidth (v : IntWidth) (ts : Bytes) : Bytes :=
  match v with
  | .u8 => 0 :: ts
  | .u16 => 1 :: ts
  | .u32 => 2 :: ts
  | .u64 => 3 :: ts

private def putFloatWidth (v : FloatWidth) (ts : Bytes) : Bytes :=
  match v with
  | .f32 => 0 :: ts
  | .f64 => 1 :: ts

private def putSimdWidth (v : SimdWidth) (ts : Bytes) : Bytes :=
  match v with
  | .v128 => 0 :: ts
  | .v256 => 1 :: ts
  | .v512 => 2 :: ts

private def putSimdShape (v : SimdShape) (ts : Bytes) : Bytes :=
  emit% ts [putSimdWidth v.width, putIntWidth v.lane]

private def putBitsRep (v : BitsRep) (ts : Bytes) : Bytes :=
  match v with
  | .int w => 0 :: putIntWidth w ts
  | .vec sh => 1 :: putSimdShape sh ts
  | .float w => 2 :: putFloatWidth w ts

private def putUnOp (v : UnOp) (ts : Bytes) : Bytes :=
  match v with
  | .bnot w => 0 :: putIntWidth w ts
  | .trunc w => 1 :: putIntWidth w ts
  | .sext w => 2 :: putIntWidth w ts
  | .clz w => 3 :: putIntWidth w ts
  | .ctz w => 4 :: putIntWidth w ts
  | .bswap w => 5 :: putIntWidth w ts
  | .popcnt w => 6 :: putIntWidth w ts

private def putAluOp (v : AluOp) (ts : Bytes) : Bytes :=
  match v with
  | .add => 0 :: ts
  | .sub => 1 :: ts
  | .mul => 2 :: ts
  | .umulhi => 3 :: ts
  | .smulhi => 4 :: ts
  | .and => 5 :: ts
  | .or => 6 :: ts
  | .xor => 7 :: ts
  | .shl => 8 :: ts
  | .shr => 9 :: ts
  | .sar => 10 :: ts
  | .rol => 11 :: ts
  | .ror => 12 :: ts
  | .eq => 13 :: ts
  | .lt => 14 :: ts
  | .le => 15 :: ts
  | .slt => 16 :: ts
  | .sle => 17 :: ts

private def putEffectKind (v : EffectKind) (ts : Bytes) : Bytes :=
  match v with
  | .io => 0 :: ts
  | .exit => 1 :: ts
  | .mmio => 2 :: ts
  | .tau => 3 :: ts
  | .sync => 4 :: ts

private def putIsaFeat (v : IsaFeat) (ts : Bytes) : Bytes :=
  match v with
  | .cx16 => 0 :: ts
  | .avx2 => 1 :: ts
  | .fma3 => 2 :: ts
  | .avx512 => 3 :: ts
  | .neon => 4 :: ts
  | .ssse3 => 5 :: ts
  | .pclmul => 6 :: ts
  | .vpclmul => 7 :: ts
  | .vnni => 8 :: ts
  | .popcnt => 9 :: ts

private def putSyncOrder (v : SyncOrder) (ts : Bytes) : Bytes :=
  match v with
  | .relaxed => 0 :: ts
  | .acquire => 1 :: ts
  | .release => 2 :: ts
  | .acqRel => 3 :: ts
  | .seqCst => 4 :: ts

private def putSyncScope (v : SyncScope) (ts : Bytes) : Bytes :=
  match v with
  | .system => 0 :: ts
  | .dma => 1 :: ts

private def putSyncFenceKind (v : SyncFenceKind) (ts : Bytes) : Bytes :=
  match v with
  | .acquire => 0 :: ts
  | .release => 1 :: ts
  | .acqRel => 2 :: ts
  | .seqCst => 3 :: ts
  | .storeStore => 4 :: ts

private def putAtomicRmwOp (v : AtomicRmwOp) (ts : Bytes) : Bytes :=
  match v with
  | .xchg => 0 :: ts
  | .add => 1 :: ts
  | .sub => 2 :: ts
  | .and => 3 :: ts
  | .or => 4 :: ts
  | .xor => 5 :: ts

private def putCallConv (v : CallConv) (ts : Bytes) : Bytes :=
  match v with
  | .fast => 0 :: ts
  | .sysv => 1 :: ts
  | .bare => 2 :: ts

private def putSimdBinOp (v : SimdBinOp) (ts : Bytes) : Bytes :=
  match v with
  | .add => 0 :: ts
  | .sub => 1 :: ts
  | .and => 2 :: ts
  | .or => 3 :: ts
  | .xor => 4 :: ts
  | .umin => 5 :: ts
  | .umax => 6 :: ts
  | .smin => 7 :: ts
  | .smax => 8 :: ts
  | .eq => 9 :: ts
  | .lt => 10 :: ts
  | .slt => 11 :: ts
  | .hadd => 12 :: ts
  | .mul => 13 :: ts
  | .andnot => 14 :: ts
  | .uaddSat => 15 :: ts
  | .usubSat => 16 :: ts
  | .saddSat => 17 :: ts
  | .ssubSat => 18 :: ts
  | .umulhi => 19 :: ts
  | .smulhi => 20 :: ts

private def putSimdShiftOp (v : SimdShiftOp) (ts : Bytes) : Bytes :=
  match v with
  | .shl => 0 :: ts
  | .shr => 1 :: ts
  | .sar => 2 :: ts

writeOption% putOptBool : Bool using putBool

private def putSimdOp (v : SimdOp) (ts : Bytes) : Bytes :=
  match v with
  | .bin op sh => 0 :: emit% ts [putSimdBinOp op, putSimdShape sh]
  | .shift op sh => 1 :: emit% ts [putSimdShiftOp op, putSimdShape sh]
  | .splat sh => 2 :: putSimdShape sh ts
  | .extract sh idx => 3 :: emit% ts [putSimdShape sh, putNat idx]
  | .insert sh idx => 4 :: emit% ts [putSimdShape sh, putNat idx]
  | .hsum sh => 5 :: putSimdShape sh ts
  | .bitcast fromSh toSh => 6 :: emit% ts [putSimdShape fromSh, putSimdShape toSh]
  | .permute w => 7 :: putSimdWidth w ts
  | .alignr w imm => 8 :: emit% ts [putSimdWidth w, putNat imm]
  | .clmul w imm => 9 :: emit% ts [putSimdWidth w, putNat imm]
  | .bitmask sh => 10 :: putSimdShape sh ts
  | .widen w lane signed hi =>
    11 :: emit% ts [putSimdWidth w, putIntWidth lane, putBool signed, putBool hi]
  | .narrow w lane satSigned => 12 :: emit% ts [putSimdWidth w, putIntWidth lane, putOptBool satSigned]
  | .dot4 w signedB => 13 :: emit% ts [putSimdWidth w, putBool signedB]
  | .select w => 14 :: putSimdWidth w ts

private def putPoolRef (v : PoolRef) (ts : Bytes) : Bytes :=
  match v with
  | .static => 0 :: ts
  | .var r => 1 :: putNat r ts

private def putPosExpr (v : PosExpr) (ts : Bytes) : Bytes :=
  match v with
  | .var p => 0 :: putNat p ts
  | .offset p k => 1 :: emit% ts [putNat p, putNat k]

private def putReadPerm (v : ReadPerm) (ts : Bytes) : Bytes :=
  match v with
  | .share s => 0 :: putShare s ts
  | .imm => 1 :: ts

private def putMemPerm (v : MemPerm) (ts : Bytes) : Bytes :=
  match v with
  | .uninit => 0 :: ts
  | .read p => 1 :: putReadPerm p ts

private def putPoolMode (v : PoolMode) (ts : Bytes) : Bytes :=
  match v with
  | .rw => 0 :: ts
  | .ro sync => 1 :: putBool sync ts

private def putPackOwner (v : (PackOwner PoolRef)) (ts : Bytes) : Bytes :=
  match v with
  | .own => 0 :: ts
  | .ro r => 1 :: putPoolRef r ts

writeList% putNats : Nat using putNat

private def putNomMap (v : (NomMap (List Nat))) (ts : Bytes) : Bytes :=
  emit% ts [putNats v.cell, putNats v.pool, putNats v.brand, putNats v.pack, putNats v.handle,
    putNats v.stack]

private def putNomQuant (v : NomQuant) (ts : Bytes) : Bytes :=
  emit% ts [putNats v.cells, putNats v.pools, putNats v.packs, putNats v.handles, putNats v.pos]

private def putNatPair (v : (Nat × Nat)) (ts : Bytes) :=
  putNat v.1 (putNat v.2 ts)

writeList% putNatPairs : (Nat × Nat) using putNatPair

private def putNatPoolRefPair (v : (Nat × PoolRef)) (ts : Bytes) :=
  putNat v.1 (putPoolRef v.2 ts)

writeList% putNatPoolRefPairs : (Nat × PoolRef) using putNatPoolRefPair

private def putNatPosExprPair (v : (Nat × PosExpr)) (ts : Bytes) :=
  putNat v.1 (putPosExpr v.2 ts)

writeList% putNatPosExprPairs : (Nat × PosExpr) using putNatPosExprPair

private def putExistsWits (v : ExistsWits) (ts : Bytes) : Bytes :=
  emit% ts [putNatPairs v.cells, putNatPoolRefPairs v.pools, putNatPairs v.packs,
    putNatPairs v.handles, putNatPosExprPairs v.pos]

private def putFuncQuant (v : FuncQuant) (ts : Bytes) : Bytes :=
  emit% ts [putNomMap v.forallNoms, putNats v.forallPos, putNats v.forallShares,
    putNomQuant v.existsQuant]

private def putNatSharePair (v : (Nat × ShareExpr)) (ts : Bytes) :=
  putNat v.1 (putShare v.2 ts)

writeList% putNatSharePairs : (Nat × ShareExpr) using putNatSharePair

private def putCallSubst (v : CallSubst) (ts : Bytes) : Bytes :=
  emit% ts [putNatPairs v.cells, putNatPoolRefPairs v.pools, putNatPairs v.brands, putNatPairs v.packs,
    putNatPairs v.handles, putNatPosExprPairs v.pos, putNatSharePairs v.shares]

private def putOwner (v : (Owner PoolRef)) (ts : Bytes) : Bytes :=
  match v with
  | .cell c => 0 :: putNat c ts
  | .pool r dep => 1 :: emit% ts [putPoolRef r, putBool dep]

private def putSlotRep (v : SlotRep) (ts : Bytes) : Bytes :=
  match v with
  | .word isNz => 0 :: putBool isNz ts
  | .ptr => 1 :: ts
  | .optPtr => 2 :: ts

writeList% putPoolRefs : PoolRef using putPoolRef

writeList% putSlotReps : SlotRep using putSlotRep

private def putElemTy (v : (ElemTy PoolRef)) (ts : Bytes) : Bytes :=
  match v with
  | .bits rep align1 => 0 :: emit% ts [putBitsRep rep, putBool align1]
  | .data tid pools => 1 :: emit% ts [putNat tid, putPoolRefs pools]
  | .pack pid pools reps => 2 :: emit% ts [putNat pid, putPoolRefs pools, putSlotReps reps]

private def putAtomicTy (v : (AtomicTy PoolRef)) (ts : Bytes) : Bytes :=
  match v with
  | .scalar w => 0 :: putIntWidth w ts
  | .pair128 tid => 1 :: putNat tid ts
  | .ptr pid pools => 2 :: emit% ts [putNat pid, putPoolRefs pools]

private def putPoolRefNatPair (v : (PoolRef × Nat)) (ts : Bytes) :=
  putPoolRef v.1 (putNat v.2 ts)

writeList% putPoolRefNatPairs : (PoolRef × Nat) using putPoolRefNatPair

private def putValTy (v : (ValTy PoolRef)) (ts : Bytes) : Bytes :=
  match v with
  | .bits rep => 0 :: putBitsRep rep ts
  | .nz => 1 :: ts
  | .fnPtr sid => 2 :: putNat sid ts
  | .closure r sid envPoolIdx extraPools =>
    3 :: emit% ts [putPoolRef r, putNat sid, putNat envPoolIdx, putPoolRefNatPairs extraPools]
  | .mmioPtr w => 4 :: putIntWidth w ts
  | .ptr ty o lo hi => 5 :: emit% ts [putElemTy ty, putOwner o, putPosExpr lo, putPosExpr hi]
  | .len stride lo hi => 6 :: emit% ts [putNat stride, putPosExpr lo, putPosExpr hi]
  | .idx stride lo hi => 7 :: emit% ts [putNat stride, putPosExpr lo, putPosExpr hi]
  | .cut stride lo hi => 8 :: emit% ts [putNat stride, putPosExpr lo, putPosExpr hi]
  | .isOne stride lo hi => 9 :: emit% ts [putNat stride, putPosExpr lo, putPosExpr hi]
  | .eqPos p1 p2 => 10 :: emit% ts [putPosExpr p1, putPosExpr p2]
  | .ltPos lo hi => 11 :: emit% ts [putPosExpr lo, putPosExpr hi]
  | .align c p a => 12 :: emit% ts [putNat c, putPosExpr p, putNat a]
  | .packTag pid pools pv owner =>
    13 :: emit% ts [putNat pid, putPoolRefs pools, putNat pv, putPackOwner owner]
  | .packSlot pid pools pv idx dep owner =>
    14 :: emit% ts [putNat pid, putPoolRefs pools, putNat pv, putNat idx, putBool dep,
      putPackOwner owner]
  | .threadId hVar => 15 :: putNat hVar ts

private def putCapTy (v : (CapTy PoolRef)) (ts : Bytes) : Bytes :=
  match v with
  | .mem ty c lo hi m =>
    0 :: emit% ts [putElemTy ty, putNat c, putPosExpr lo, putPosExpr hi, putMemPerm m]
  | .pad c lo hi m => 1 :: emit% ts [putNat c, putPosExpr lo, putPosExpr hi, putMemPerm m]
  | .tagTok tid armIdx c lo hi discOff discLen m =>
    2 :: emit% ts [putNat tid, putNat armIdx, putNat c, putPosExpr lo, putPosExpr hi, putNat discOff,
      putNat discLen, putMemPerm m]
  | .base c lo hi => 3 :: emit% ts [putNat c, putPosExpr lo, putPosExpr hi]
  | .poolCap r p mode => 4 :: emit% ts [putPoolRef r, putReadPerm p, putPoolMode mode]
  | .poolDead r => 5 :: putPoolRef r ts
  | .reclaim r ty c lo hi m =>
    6 :: emit% ts [putPoolRef r, putElemTy ty, putNat c, putPosExpr lo, putPosExpr hi, putMemPerm m]
  | .brand r => 7 :: putNat r ts
  | .packCap pid pools pv => 8 :: emit% ts [putNat pid, putPoolRefs pools, putNat pv]
  | .stackTop depth s => 9 :: emit% ts [putNat depth, putNat s]
  | .stackFrame c lo hi prevDepth paddedBytes align prev next =>
    10 :: emit% ts [putNat c, putPosExpr lo, putPosExpr hi, putNat prevDepth, putNat paddedBytes,
      putNat align, putNat prev, putNat next]
  | .effect e => 11 :: putEffectKind e ts
  | .feat f => 12 :: putIsaFeat f ts
  | .opaque oid tag p send => 13 :: emit% ts [putNat oid, putNat tag, putShare p, putBool send]
  | .atomic ty c lo hi p =>
    14 :: emit% ts [putAtomicTy ty, putNat c, putPosExpr lo, putPosExpr hi, putShare p]
  | .threadHandle hVar fn subst => 15 :: emit% ts [putNat hVar, putNat fn, putCallSubst subst]

private def putPureOp (v : PureOp) (ts : Bytes) : Bytes :=
  match v with
  | .const w val => 0 :: emit% ts [putIntWidth w, putUint64 val]
  | .toWord => 1 :: ts
  | .unop op => 2 :: putUnOp op ts
  | .alu op => 3 :: putAluOp op ts
  | .divNz isRem isSigned => 4 :: emit% ts [putBool isRem, putBool isSigned]
  | .ptrAddr => 5 :: ts
  | .ptrEq => 6 :: ts
  | .simd op featCaps => 7 :: emit% ts [putSimdOp op, putNats featCaps]
  | .select w => 8 :: putIntWidth w ts

writeOption% putOptNatPair : (Nat × Nat) using putNatPair

writeOption% putOptNat : Nat using putNat

private def putGhostOp (v : GhostOp) (ts : Bytes) : Bytes :=
  match v with
  | .castPosVal dst eqReg src sym => 0 :: emit% ts [putNat dst, putNat eqReg, putNat src, putBool sym]
  | .castPosCap eqReg sym inCap outCap =>
    1 :: emit% ts [putNat eqReg, putBool sym, putNat inCap, putNat outCap]
  | .alignWeaken dst src a => 2 :: emit% ts [putNat dst, putNat src, putNat a]
  | .alignStep dst alignReg lenReg => 3 :: emit% ts [putNat dst, putNat alignReg, putNat lenReg]
  | .memSplit inCap outLo outHi lenLo lenHi =>
    4 :: emit% ts [putNat inCap, putNat outLo, putNat outHi, putNat lenLo, putNat lenHi]
  | .joinMem capLo capHi outCap => 5 :: emit% ts [putNat capLo, putNat capHi, putNat outCap]
  | .splitCap inCap out1 out2 s1 s2 =>
    6 :: emit% ts [putNat inCap, putNat out1, putNat out2, putShare s1, putShare s2]
  | .joinCap cap1 cap2 outCap => 7 :: emit% ts [putNat cap1, putNat cap2, putNat outCap]
  | .dupImm inCap out1 out2 => 8 :: emit% ts [putNat inCap, putNat out1, putNat out2]
  | .dropImm inCap => 9 :: putNat inCap ts
  | .splitFields inCap one outFields outPads =>
    10 :: emit% ts [putNat inCap, putNat one, putNats outFields, putNats outPads]
  | .joinFields tid c m inFields inPads one outCap pools =>
    11 :: emit% ts [putNat tid, putNat c, putMemPerm m, putNats inFields, putNats inPads, putNat one,
      putNat outCap, putPoolRefs pools]
  | .splitUninitVariant tid armIdx inCap one outTag outFields outPads =>
    12 :: emit% ts [putNat tid, putNat armIdx, putNat inCap, putNat one, putNat outTag,
      putNats outFields, putNats outPads]
  | .dropTag inTag outTag => 13 :: emit% ts [putNat inTag, putNat outTag]
  | .joinVariant tid armIdx c m inTag inFields inPads one outCap pools =>
    14 :: emit% ts [putNat tid, putNat armIdx, putNat c, putMemPerm m, putNat inTag, putNats inFields,
      putNats inPads, putNat one, putNat outCap, putPoolRefs pools]
  | .padUninit inCap outCap => 15 :: emit% ts [putNat inCap, putNat outCap]
  | .uninitPad inCap outCap m => 16 :: emit% ts [putNat inCap, putNat outCap, putMemPerm m]
  | .dropMem inCap outCap => 17 :: emit% ts [putNat inCap, putNat outCap]
  | .emptyMem toShare inCap outCap => 18 :: emit% ts [putBool toShare, putNat inCap, putNat outCap]
  | .castMem targetTy dstPtr ptr alignR lenR inCap outCap =>
    19 :: emit% ts [putElemTy targetTy, putNat dstPtr, putNat ptr, putNat alignR, putNat lenR,
      putNat inCap, putNat outCap]
  | .uncastMem dstPtr ptr caps => 20 :: emit% ts [putNat dstPtr, putNat ptr, putOptNatPair caps]
  | .brandNew r outCap => 21 :: emit% ts [putNat r, putNat outCap]
  | .dropBrand cv => 22 :: putNat cv ts
  | .poolNew r outCap mode => 23 :: emit% ts [putNat r, putNat outCap, putPoolMode mode]
  | .staticCap outCap => 24 :: putNat outCap ts
  | .deposit dstPtr poolCap ptr memCap outReclaim =>
    25 :: emit% ts [putNat dstPtr, putNat poolCap, putNat ptr, putNat memCap, putNat outReclaim]
  | .reclaimUninit poolCap memCap outReclaim =>
    26 :: emit% ts [putNat poolCap, putNat memCap, putNat outReclaim]
  | .joinReclaim capLo capHi outCap => 27 :: emit% ts [putNat capLo, putNat capHi, putNat outCap]
  | .reclaimSplit inCap outLo outHi lenLo lenHi =>
    28 :: emit% ts [putNat inCap, putNat outLo, putNat outHi, putNat lenLo, putNat lenHi]
  | .poolDestroy poolCap outDead => 29 :: emit% ts [putNat poolCap, putNat outDead]
  | .redeem deadCap reclaimCap outMem =>
    30 :: emit% ts [putNat deadCap, putNat reclaimCap, putNat outMem]
  | .promoteAtomic ptr one src tgtPool dst =>
    31 :: emit% ts [putNat ptr, putNat one, putNat src, putOptNat tgtPool, putNat dst]
  | .demoteAtomic ptr one src tgtPool dst =>
    32 :: emit% ts [putNat ptr, putNat one, putNat src, putOptNat tgtPool, putNat dst]

private def putNatOptNatPair (v : (Nat × (Option Nat))) (ts : Bytes) :=
  putNat v.1 (putOptNat v.2 ts)

writeOption% putOptNatOptNatPair : (Nat × (Option Nat)) using putNatOptNatPair

private def putMemOp (v : MemOp) (ts : Bytes) : Bytes :=
  match v with
  | .load ptr one cap tgtPools featCap dsts outPack =>
    0 :: emit% ts [putNat ptr, putNat one, putNat cap, putNats tgtPools, putOptNat featCap,
      putNats dsts, putOptNatOptNatPair outPack]
  | .store ptr one cap tgtPools featCap vals =>
    1 :: emit% ts [putNat ptr, putNat one, putNat cap, putNats tgtPools, putOptNat featCap,
      putNats vals]
  | .put ptr one inCap outCap tgtPools featCap vals inPackCap =>
    2 :: emit% ts [putNat ptr, putNat one, putNat inCap, putNat outCap, putNats tgtPools,
      putOptNat featCap, putNats vals, putOptNat inPackCap]
  | .take ptr one inCap outCap tgtPools featCap dsts outPack =>
    3 :: emit% ts [putNat ptr, putNat one, putNat inCap, putNat outCap, putNats tgtPools,
      putOptNat featCap, putNats dsts, putOptNatOptNatPair outPack]
  | .putTag tid armIdx ptr one inTag outTag =>
    4 :: emit% ts [putNat tid, putNat armIdx, putNat ptr, putNat one, putNat inTag, putNat outTag]
  | .mkPack pid pools armIdx pv wits tagDst slotDsts capDst valArgs zeroWitArgs capArgs =>
    5 :: emit% ts [putNat pid, putPoolRefs pools, putNat armIdx, putNat pv, putExistsWits wits,
      putOptNat tagDst, putNats slotDsts, putOptNat capDst, putNats valArgs, putNats zeroWitArgs,
      putNats capArgs]
  | .openPack pid pools pv binders slotSrcs capSrc valDsts zeroWitDsts capDsts =>
    6 :: emit% ts [putNat pid, putPoolRefs pools, putNat pv, putNomQuant binders, putNats slotSrcs,
      putOptNat capSrc, putNats valDsts, putNats zeroWitDsts, putNats capDsts]
  | .splitCut dstLoLen dstHiLen mid cutR lenR =>
    7 :: emit% ts [putNat dstLoLen, putNat dstHiLen, putNat mid, putNat cutR, putNat lenR]
  | .splitIdxPos dstPre dstOne dstPost i0 i1 idxR lenR =>
    8 :: emit% ts [putNat dstPre, putNat dstOne, putNat dstPost, putNat i0, putNat i1, putNat idxR,
      putNat lenR]
  | .lenJoin dst len1 len2 => 9 :: emit% ts [putNat dst, putNat len1, putNat len2]
  | .lenBytes dst stride lenR => 10 :: emit% ts [putNat dst, putNat stride, putNat lenR]
  | .oneLen dst oneR => 11 :: emit% ts [putNat dst, putNat oneR]
  | .zeroLen dst stride anchorR useHi =>
    12 :: emit% ts [putNat dst, putNat stride, putNat anchorR, putBool useHi]
  | .ptrSplit dstLo dstHi stride ptr lenLo lenHi =>
    13 :: emit% ts [putNat dstLo, putNat dstHi, putNat stride, putNat ptr, putNat lenLo, putNat lenHi]
  | .ptrJoin dst ptrLo ptrHi => 14 :: emit% ts [putNat dst, putNat ptrLo, putNat ptrHi]
  | .ptrField dstPtr dstOne tid armIdx fieldIdx ptr one =>
    15 :: emit% ts [putNat dstPtr, putNat dstOne, putNat tid, putNat armIdx, putNat fieldIdx,
      putNat ptr, putNat one]
  | .pushStack bytes align c lo hi sNext dstLen dstPtr dstAlign inTop outTop outFrame outMem =>
    16 :: emit% ts [putNat bytes, putNat align, putNat c, putNat lo, putNat hi, putNat sNext,
      putNat dstLen, putNat dstPtr, putNat dstAlign, putNat inTop, putNat outTop, putNat outFrame,
      putNat outMem]
  | .popStack ptr inTop inFrame inMem outTop =>
    17 :: emit% ts [putNat ptr, putNat inTop, putNat inFrame, putNat inMem, putNat outTop]
  | .freeCell ptr baseCap memCap => 18 :: emit% ts [putNat ptr, putNat baseCap, putNat memCap]
  | .staticPtr dstPtr dstLen lo hi staticId =>
    19 :: emit% ts [putNat dstPtr, putNat dstLen, putNat lo, putNat hi, putNat staticId]
  | .mkFnPtr dst fid sid => 20 :: emit% ts [putNat dst, putNat fid, putNat sid]
  | .mkClosure dst sid envPoolIdx cellPtr cellOne poolCap extraPools =>
    21 :: emit% ts [putNat dst, putNat sid, putNat envPoolIdx, putNat cellPtr, putNat cellOne,
      putNat poolCap, putPoolRefNatPairs extraPools]

private def putFenceKind (v : FenceKind) (ts : Bytes) : Bytes :=
  match v with
  | .compiler => 0 :: ts
  | .mem kind scope => 1 :: emit% ts [putSyncFenceKind kind, putSyncScope scope]
  | .globalExpedited => 2 :: ts

private def putEffectOp (v : EffectOp) (ts : Bytes) : Bytes :=
  match v with
  | .ioEmit val ioCap => 0 :: emit% ts [putNat val, putNat ioCap]
  | .mmioLoad dst w addr mmioCap =>
    1 :: emit% ts [putNat dst, putIntWidth w, putNat addr, putNat mmioCap]
  | .mmioStore w addr val mmioCap =>
    2 :: emit% ts [putIntWidth w, putNat addr, putNat val, putNat mmioCap]
  | .atomicLoad ty ord scope ptr one cap syncCap tgtPool featCap dsts outPack =>
    3 :: emit% ts [putAtomicTy ty, putSyncOrder ord, putSyncScope scope, putNat ptr, putNat one,
      putNat cap, putNat syncCap, putOptNat tgtPool, putOptNat featCap, putNats dsts,
      putOptNat outPack]
  | .atomicStore ty ord scope ptr one vals cap syncCap tgtPool featCap =>
    4 :: emit% ts [putAtomicTy ty, putSyncOrder ord, putSyncScope scope, putNat ptr, putNat one,
      putNats vals, putNat cap, putNat syncCap, putOptNat tgtPool, putOptNat featCap]
  | .atomicRmw op w ord scope ptr one val dstOld cap syncCap =>
    5 :: emit% ts [putAtomicRmwOp op, putIntWidth w, putSyncOrder ord, putSyncScope scope, putNat ptr,
      putNat one, putNat val, putOptNat dstOld, putNat cap, putNat syncCap]
  | .atomicCas ty isWeak succOrd failOrd scope ptr one exp des dstOld dstOk cap syncCap tgtPool featCap outPack =>
    6 :: emit% ts [putAtomicTy ty, putBool isWeak, putSyncOrder succOrd, putSyncOrder failOrd,
      putSyncScope scope, putNat ptr, putNat one, putNats exp, putNats des, putNats dstOld,
      putNat dstOk, putNat cap, putNat syncCap, putOptNat tgtPool, putOptNat featCap,
      putOptNat outPack]
  | .fence kind syncCap upgradeSrcs upgradeDsts =>
    7 :: emit% ts [putFenceKind kind, putNat syncCap, putNats upgradeSrcs, putNats upgradeDsts]
  | .atomicWaitEq w ptr one exp cap syncCap =>
    8 :: emit% ts [putIntWidth w, putNat ptr, putNat one, putNat exp, putNat cap, putNat syncCap]
  | .cpuRelax syncCap => 9 :: putNat syncCap ts

private def putInstr (v : Instr) (ts : Bytes) : Bytes :=
  match v with
  | .pure op args dst => 0 :: emit% ts [putPureOp op, putNats args, putNat dst]
  | .ghost op => 1 :: putGhostOp op ts
  | .mem op => 2 :: putMemOp op ts
  | .effect op => 3 :: putEffectOp op ts

private def putMatchArmSpec (v : MatchArmSpec) (ts : Bytes) : Bytes :=
  emit% ts [putNat v.outTag, putNats v.outFields, putNats v.outPads]

writeList% putCellArms : MatchArmSpec using putMatchArmSpec

writeList% putPairLists : (List (Nat × Nat)) using putNatPairs

private def putMatchArmSpecs (v : MatchArmSpecs) (ts : Bytes) : Bytes :=
  match v with
  | .cell arms => 0 :: putCellArms arms ts
  | .pool arms => 1 :: putPairLists arms ts

private def putOpenPackArmSpec (v : OpenPackArmSpec) (ts : Bytes) : Bytes :=
  emit% ts [putNomQuant v.binders, putNats v.valDsts, putNats v.zeroWitDsts, putNats v.capDsts]

writeList% putOpenPackArmSpecs : OpenPackArmSpec using putOpenPackArmSpec

private def putNarrowCond (v : NarrowCond) (ts : Bytes) : Bytes :=
  match v with
  | .brSwitch scrut numArms => 0 :: emit% ts [putNat scrut, putNat numArms]
  | .brNz src dstNz => 1 :: emit% ts [putNat src, putNat dstNz]
  | .brLt val len dstIdx => 2 :: emit% ts [putNat val, putNat len, putNat dstIdx]
  | .brLe val len dstCut => 3 :: emit% ts [putNat val, putNat len, putNat dstCut]
  | .brUnconsLen len mid dstEq dstOne dstTail =>
    4 :: emit% ts [putNat len, putNat mid, putNat dstEq, putNat dstOne, putNat dstTail]
  | .brTakeBytes len k mid dstOne dstTail =>
    5 :: emit% ts [putNat len, putNat k, putNat mid, putNat dstOne, putNat dstTail]
  | .brLtIdx i j len p0 p1 dstPre dstOne dstPost dstRemIdx =>
    6 :: emit% ts [putNat i, putNat j, putNat len, putNat p0, putNat p1, putNat dstPre, putNat dstOne,
      putNat dstPost, putNat dstRemIdx]
  | .brAdj ptr1 len1 ptr2 dstEq => 7 :: emit% ts [putNat ptr1, putNat len1, putNat ptr2, putNat dstEq]
  | .brAligned ptr a dstAlign => 8 :: emit% ts [putNat ptr, putNat a, putNat dstAlign]
  | .brDivLen len stride dstLen => 9 :: emit% ts [putNat len, putNat stride, putNat dstLen]
  | .brPoolCastPod targetTy ptr len dstPtr dstLen =>
    10 :: emit% ts [putElemTy targetTy, putNat ptr, putNat len, putNat dstPtr, putNat dstLen]
  | .brAllocCell bytes alignReg minAlign c lo hi dstLen dstPtr dstAlign memCap baseCap =>
    11 :: emit% ts [putNat bytes, putNat alignReg, putNat minAlign, putNat c, putNat lo, putNat hi,
      putNat dstLen, putNat dstPtr, putNat dstAlign, putNat memCap, putNat baseCap]
  | .brMatch tid ptr one cap armSpecs =>
    12 :: emit% ts [putNat tid, putNat ptr, putNat one, putNat cap, putMatchArmSpecs armSpecs]
  | .brOpenPack pid pools pv tagSrc slotSrcs capSrc armSpecs =>
    13 :: emit% ts [putNat pid, putPoolRefs pools, putNat pv, putOptNat tagSrc, putNats slotSrcs,
      putOptNat capSrc, putOpenPackArmSpecs armSpecs]
  | .brSpawn fn argVals argCaps syncCap hVar dstId handle subst =>
    14 :: emit% ts [putNat fn, putNats argVals, putNats argCaps, putNat syncCap, putNat hVar,
      putNat dstId, putNat handle, putCallSubst subst]
  | .brHasFeat f dstCap => 15 :: emit% ts [putIsaFeat f, putNat dstCap]

private def putCallTarget (v : CallTarget) (ts : Bytes) : Bytes :=
  match v with
  | .direct fn => 0 :: putNat fn ts
  | .indirect fnReg => 1 :: putNat fnReg ts
  | .closure clReg => 2 :: putNat clReg ts
  | .extern id => 3 :: putNat id ts

private def putNatValTyPair (v : (Nat × (ValTy PoolRef))) (ts : Bytes) :=
  putNat v.1 (putValTy v.2 ts)

writeList% putNatValTyPairs : (Nat × (ValTy PoolRef)) using putNatValTyPair

private def putNatCapTyPair (v : (Nat × (CapTy PoolRef))) (ts : Bytes) :=
  putNat v.1 (putCapTy v.2 ts)

writeList% putNatCapTyPairs : (Nat × (CapTy PoolRef)) using putNatCapTyPair

private def unwindChunks : List Bytes → Bytes → Bytes
  | [], ts => ts
  | chunk :: rest, ts => unwindChunks rest (chunk.reverse.reverseAux ts)

private partial def putWork (work : List Expr) (chunks : List Bytes) (ts : Bytes) : Bytes :=
  match work with
  | [] => unwindChunks chunks ts
  | e :: rest =>
    match e with
    | .step i next =>
      putWork (next :: rest) ((0 :: putInstr i []) :: chunks) ts
    | .call target args caps outVals outCaps subst fresh next =>
      let hdr := 1 :: emit% [] [putCallTarget target, putNats args, putNats caps, putNats outVals,
        putNats outCaps, putCallSubst subst, putNomQuant fresh]
      putWork (next :: rest) (hdr :: chunks) ts
    | .threadJoin tid handle outVals outCaps fresh next =>
      let hdr := 2 :: emit% [] [putNat tid, putNat handle, putNats outVals, putNats outCaps,
        putNomQuant fresh]
      putWork (next :: rest) (hdr :: chunks) ts
    | .jp j paramVals paramCaps ex joinBody cont =>
      let hdr := 3 :: emit% [] [putNat j, putNatValTyPairs paramVals,
        putNatCapTyPairs paramCaps, putNomQuant ex]
      putWork (joinBody :: cont :: rest) (hdr :: chunks) ts
    | .loop initVals initCaps initWits paramVals paramCaps ex body =>
      let hdr := 4 :: emit% [] [putNats initVals, putNats initCaps, putExistsWits initWits,
        putNatValTyPairs paramVals, putNatCapTyPairs paramCaps, putNomQuant ex]
      putWork (body :: rest) (hdr :: chunks) ts
    | .branch cond arms =>
      let hdr := 5 :: putNarrowCond cond (putNat arms.length [])
      putWork (arms ++ rest) (hdr :: chunks) ts
    | .jmp j argVals argCaps wits =>
      let hdr := 6 :: emit% [] [putNat j, putNats argVals, putNats argCaps, putExistsWits wits]
      putWork rest (hdr :: chunks) ts
    | .contLoop nextVals nextCaps wits =>
      let hdr := 7 :: emit% [] [putNats nextVals, putNats nextCaps, putExistsWits wits]
      putWork rest (hdr :: chunks) ts
    | .tailCall target args caps subst wits =>
      let hdr := 8 :: emit% [] [putCallTarget target, putNats args, putNats caps, putCallSubst subst,
        putExistsWits wits]
      putWork rest (hdr :: chunks) ts
    | .ret vals caps wits =>
      let hdr := 9 :: emit% [] [putNats vals, putNats caps, putExistsWits wits]
      putWork rest (hdr :: chunks) ts
    | .exit code exitCap =>
      let hdr := 10 :: emit% [] [putNat code, putNat exitCap]
      putWork rest (hdr :: chunks) ts
    | .trap tauCap =>
      putWork rest ((11 :: putNat tauCap []) :: chunks) ts

private def putTree (e : Expr) (ts : Bytes) : Bytes :=
  putWork [e] [] ts

writeList% putValTys : (ValTy PoolRef) using putValTy

writeList% putCapTys : (CapTy PoolRef) using putCapTy

private def putFunc (v : Func) (ts : Bytes) : Bytes :=
  emit% ts [putNat v.id, putCallConv v.cc, putFuncQuant v.quant, putNatValTyPairs v.paramVals,
    putNatCapTyPairs v.paramCaps, putValTys v.retVals, putCapTys v.retCaps, putTree v.body,
    putNat v.numVals, putNat v.numCaps, putNat v.numPacks]

end Writer

/-- Encode a single function without the program header or function count. -/
def encodeFunc (f : Func) : List UInt8 := Writer.putFunc f []

/- The compiler's private chunk stream uses the same canonical primitive
encodings as LIRB. Keep the validation and cursor arithmetic in one place. -/
namespace Cursor
abbrev Reader (α : Type) := RoBytes → UInt64 → Option (α × UInt64)

private def unpack : Read α → Option (α × UInt64)
  | .fail => none
  | .ok a p => some (a,p)

def natural : Reader Nat := fun r p => unpack (nat r p)
def integer : Reader Int := fun r p => unpack (int r p)
def name : Reader String := fun r p => unpack (string r p)
def bytes : Reader (List UInt8) := fun r p => unpack (staticBytes r p)
def ids : Reader (List Nat) := fun r p => unpack (nats r p)
def pairs : Reader (List (Nat × Nat)) := fun r p => unpack (natPairs r p)
def items (item : Reader α) (r : RoBytes) (p : UInt64) : Option (List α × UInt64) := do
  let (n,q) ← unpack (count r p)
  loop n q []
where
  loop : Nat → UInt64 → List α → Option (List α × UInt64)
    | 0, q, acc => some (acc.reverse, q)
    | k+1, q, acc => do
      let (x,next) ← item r q
      loop k next (x::acc)
end Cursor

private abbrev Spans := Array (UInt64 × UInt64)

-- Every well-formed expression consumes at least a tag. Reuse the full
-- reader for validation, keeping only its cursor across the mark.
private def skipBody (r : RoBytes) (p : UInt64) : Read Expr :=
  let q := withArenaMark p fun start =>
    match body r start with
    | .fail => start
    | .ok _ stop => stop
  if q == p then .fail else .ok (.trap 0) q

private def stub (r : RoBytes) (p : UInt64) : Read Func :=
  fields% r p (.mk) [nat, callConv, funcQuant, valPorts, capPorts, valTypes, capTypes,
    skipBody, nat, nat, nat]

private def indexedFuncs (r : RoBytes) (p : UInt64) : Read (List Func × Spans) :=
  match count r p with
  | .fail => .fail
  | .ok n q => loop n q [] []
where
  loop : Nat → UInt64 → List Func → List (UInt64 × UInt64) → Read (List Func × Spans)
    | 0, q, fs, spans => .ok (fs.reverse, spans.reverse.toArray) q
    | k+1, q, fs, spans =>
      match stub r q with
      | .fail => .fail
      | .ok f stop => loop k stop (f :: fs) ((q, stop) :: spans)

private def mkIndex (ww : WordWidth) (layouts : Schema) (ps : PackTable) (ss : List (Nat × FuncSig))
    (data : List StaticDecl) (ext : List ExternDecl) (index : List Func × Spans)
    (main : FuncId) (tau recurs foreign : Bool) (iface : Option ModuleIface) : Prog × Spans :=
  (mkProg ww layouts ps ss data ext index.1 main tau recurs foreign iface, index.2)

private def headerWidth (r : RoBytes) : Option WordWidth :=
  if r.len < 5 ∨ r.readU32LE 0 ≠ 0x4252494c then none
  else match r.getByte 4 with
    | 1 => some .w64
    | 0x81 => some .w32
    | _ => none

private def indexedProg (ww : WordWidth) (r : RoBytes) (p : UInt64) : Read (Prog × Spans) :=
  fields% r p (mkIndex ww) [schema, packs, sigs, staticDecls, externDecls, indexedFuncs,
    nat, bool, bool, bool, optIface]

/-- Declaration index and half-open function spans in wire order. Bodies
in the index are placeholders and must never be used for feature tests. -/
def indexProgRo (r : RoBytes) : Except String (Prog × Array (UInt64 × UInt64)) :=
  match headerWidth r with
  | none => .error "expected LIRB version 1"
  | some ww =>
    match indexedProg ww r 5 with
    | .fail => .error "invalid or truncated LIRB program"
    | .ok x p => if p = r.len then .ok x else .error "trailing LIRB bytes"

def decodeFuncAtRo (r : RoBytes) (startOff endOff : UInt64) : Except String Func :=
  if startOff >= endOff || endOff > r.len then .error "invalid function span" else
    match func r startOff with
    | .ok f p => if p == endOff then .ok f else .error "function span mismatch"
    | .fail => .error "invalid LIRB function"

/-- Decode exactly one LIRB v1 program from a read-only pool. -/
def decodeProgRo (r : RoBytes) : Except String Prog :=
  match headerWidth r with
  | none => .error "expected LIRB version 1"
  | some ww =>
    match prog ww r 5 with
    | .fail => .error "invalid or truncated LIRB program"
    | .ok x p => if p = r.len then .ok x else .error "trailing LIRB bytes"

def decodeProgBytes (bs : ByteArray) : Except String Prog :=
  decodeProgRo (RoBytes.ofByteArray bs)

/-- Standalone extraction probe. Reject a full buffer to avoid accepting
a prefix when the input exceeds the smoke test's 128 MiB limit. -/
@[noinline] def smokeMain : BaseIO UInt64 := do
  match ← Io.readAllStdin 134217729 with
  | none => return 1
  | some b =>
    if b.len > 134217728 then return b.freeThen 1
    match decodeProgRo b.toRoBytes with
    | .ok p => return if p.funcs.length > 0 then 0 else 1
    | .error _ => return 1

end LambekOracles.CodecBinFast
