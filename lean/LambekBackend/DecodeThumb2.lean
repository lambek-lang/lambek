import LambekBackend.EncodeThumb2

/-! Decode a Thumb instruction from the head of a byte stream. The prefix
selects the length. Exact re-encoding checks every fixed or repeated bit
and rejects reserved operands, including invalid register combinations. -/
namespace LambekBackend
open LambekSpec T2

namespace T2

def signed (half u : Nat) : Int :=
  if u < half then ↑u else (u : Int) - ↑(half + half)

theorem signed_signedBits {h : Nat} {d : Int} (a : fits h d) : signed h (signedBits h d) = d := by
  unfold signedBits
  split
  · have lo := (negative a ‹_›).1
    have nn := Int.add_nonneg_iff_neg_le.mpr a.1
    have nonneg : 0 ≤ d + ↑(h + h) := by
      rw [Int.natCast_add, ← Int.add_assoc]
      exact Int.add_nonneg nn (Int.natCast_nonneg h)
    rw [signed, ite_eq_right (Nat.not_lt.mpr lo), Int.toNat_of_nonneg nonneg, Int.add_sub_cancel]
  · have nn := Int.not_lt.mp ‹_›
    rw [signed, ite_eq_left ((Int.toNat_lt nn).mpr a.2), Int.toNat_of_nonneg nn]

theorem pack_div {r hi lo : Nat} (a : lo < r) : pack r hi lo / r = hi := by
  rw [pack, Nat.add_mul_div_left _ _ (Nat.zero_lt_of_lt a), Nat.div_eq_of_lt a, Nat.zero_add]

theorem pack_mod {r hi lo : Nat} (a : lo < r) : pack r hi lo % r = lo := by
  rw [pack, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt a]

private def reg (n : Nat) := (T2ValReg.ofEncoding n).getD .r0
private def base (n : Nat) := (T2Reg.ofEncoding n).getD .sp

private def narrowOp (a : Nat) : T2Instr :=
  let op := a / 256
  let lo := a % 256
  let h := lo / 128
  let m := lo % 128 / 8
  if op = 0x46 then .movReg16 (base (lo % 128 % 8 + 8 * h)) (base m)
  else if op = 0x47 then
    if h = 0 then .bx (reg m) else .blx (reg m)
  else if op = 0xbe then .bkpt lo
  else if lo = 16 then .yield
  else if lo = 32 then .wfe
  else .nop

private def branchOffset (s imm10 j1 j2 imm11 : Nat) : Int :=
  signed 8388608 (imm11 + 2048 * (imm10 + 1024 * (jBit s j2 + 2 * (jBit s j1 + 2 * s))))

private def condOffset (s imm6 j1 j2 imm11 : Nat) : Int :=
  signed 524288 (imm11 + 2048 * (imm6 + 64 * (j1 + 2 * (j2 + 2 * s))))

private def control (s x y : Nat) : T2Instr :=
  let hi := y / 2048
  let lo := y % 2048
  let j1 := hi / 2 / 2 % 2
  let j2 := hi % 2
  if hi / 2 % 2 = 1 then
    let i := branchOffset s x j1 j2 lo
    if hi / 2 / 2 / 2 = 0 then .bW i else .bl i
  else if x / 64 = 14 then
    if lo / 16 = 0x75 then .dmb ((T2DmbOpt.ofEncoding (lo % 16)).getD .sy)
    else .isb
  else .bCondW ((T2Cond.ofEncoding (x / 64)).getD .eq) (condOffset s (x % 64) j1 j2 lo)

private def aluImm (i x y : Nat) : T2Instr :=
  let op := x / 16
  let n := x % 16
  let d := reg (y / 256 % 16)
  let lo := y % 256
  let mid := y / 256 / 16
  let u := lo + 256 * (mid + 8 * i)
  let v := lo + 256 * (mid + 8 * (i + 2 * n))
  if op = 0x24 then .movw d v
  else if op = 0x2c then .movt d v
  else if op = 0x20 then
    if n = 13 then .addSpImm12 u else .addImm12 d (reg n) u
  else if op = 0x2a then
    if n = 13 then .subSpImm12 u else .subImm12 d (reg n) u
  else if op = 0x1b then .cmpImm8 (reg n) lo
  else
    let p := y / 64
    let lsb := p % 4 + 4 * (p / 4 / 16)
    let w := y % 64 + 1
    let rd := reg (p / 4 % 16)
    if op = 0x3c then .ubfx rd (reg n) lsb w else .sbfx rd (reg n) lsb w

private def memory (op n b : Nat) : T2Instr :=
  let load := op % 2
  let sz := (T2MemSize.ofEncoding (op / 2 % 4)).getD .w32
  let t := reg (b / 4096)
  let off := b % 4096
  if op / 2 / 4 % 2 = 1 then
    if load = 1 then .ldrImm12 sz t (base n) off else .strImm12 sz t (base n) off
  else if off / 256 = 12 then
    if load = 1 then .ldrNeg8 sz t (base n) (off % 256)
    else .strNeg8 sz t (base n) (off % 256)
  else
    let m := reg (off % 256 % 16)
    let s := off % 256 / 16
    if load = 1 then .ldrReg sz t (reg n) m s else .strReg sz t (reg n) m s

private def atomic (op n a f m : Nat) : T2Instr :=
  let sz := (T2MemSize.ofEncoding (f % 4)).getD .w32
  let t := reg a
  if op = 0xe8d then
    if n = 15 then .tbhPc (reg m)
    else if f / 4 = 2 then .lda sz t (base n)
    else .ldaex sz t (base n)
  else if f / 4 = 2 then .stl sz t (base n)
  else .stlex sz (reg m) t (base n)

private def rightAmount (s : Nat) := if s = 0 then 32 else s

private def shifted (a f : Nat) (d m : T2ValReg) : T2Instr :=
  let kind := f % 4
  let s := f / 4 + 4 * a
  if kind = 0 then .lslImm d m s
  else if kind = 1 then .lsrImm d m (rightAmount s)
  else if kind = 2 then .asrImm d m (rightAmount s)
  else .rorImm d m s

private def register (op rn a rd f rm : Nat) : T2Instr :=
  let d := reg rd
  let n := reg rn
  let m := reg rm
  if op = 0xeb0 then
    if rn = 13 then .addSpReg m else .addReg d n m
  else if op = 0xeb1 then .addsReg d n m
  else if op = 0xeba then
    if rn = 13 then .subSpReg m else .subReg d n m
  else if op = 0xebb then
    if rd = 15 then .cmpReg n m else .subsReg d n m
  else if op = 0xea0 then .andReg d n m
  else if op = 0xea4 then
    if rn = 15 then shifted a f d m else .orrReg d n m
  else if op = 0xea8 then .eorReg d n m
  else if op = 0xea6 then .mvnReg d m
  else if op = 0xfb0 then
    if f = 0 then .mul d n m else .mls d n m (reg a)
  else if op = 0xfbb then .udiv d n m
  else if op = 0xfb9 then .sdiv d n m
  else if op = 0xfba then .umull (reg a) d n m
  else if op = 0xfb8 then .smull (reg a) d n m
  else if op = 0xfa0 then .lslReg d n m
  else if op = 0xfa2 then .lsrReg d n m
  else if op = 0xfa4 then .asrReg d n m
  else if op = 0xfa6 then .rorReg d n m
  else if op = 0xfab then .clz d m
  else if op = 0xfa9 then
    if f = 10 then .rbit d m
    else if f = 8 then .revW d m
    else .rev16W d m
  else atomic op rn a f rm

private def wideOp (a b : Nat) : T2Instr :=
  let op := a / 16
  let n := a % 16
  if a / 1024 / 2 = 30 then
    let s := a / 1024 % 2
    let x := a % 1024
    let y := b % 32768
    if b / 32768 = 1 then control s x y else aluImm s x y
  else if op / 2 / 4 / 2 = 0xf8 then memory op n b
  else if op = 0xe92 then .pushFrame
  else if op = 0xe8b then .popFrame
  else
    let p := b / 16
    let q := p / 16
    register op n (q / 16) (q % 16) (p % 16) (b % 16)

private def candidate : Halfwords → T2Instr
  | .narrow a => narrowOp a
  | .wide a b => wideOp a b

end T2

def decodeT2Halfwords (hw : Halfwords) : Option T2Instr :=
  let i := candidate hw
  match encodeT2Halfwords i with
  | .ok w => if w = hw then some i else none
  | .error _ => none

namespace T2

theorem pack_lt {r hi lo limit : Nat} (a : lo < r) (b : hi < limit / r) :
    pack r hi lo < limit := by
  have c := Nat.add_lt_add_right a (r * hi)
  rw [Nat.add_comm r, ← Nat.mul_succ] at c
  exact Nat.lt_of_lt_of_le c (Nat.le_trans (Nat.mul_le_mul_left r b) (Nat.mul_div_le limit r))

private theorem pack_ge {r hi lo limit : Nat} (a : limit ≤ r * (limit / r))
    (b : limit / r ≤ hi) : limit ≤ pack r hi lo :=
  Nat.le_trans a (Nat.le_trans (Nat.mul_le_mul_left r b) (Nat.le_add_left _ _))

private theorem div_bound {a b k : Nat} (p : 0 < b) (h : a < k * b) : a / b < k :=
  (Nat.div_lt_iff_lt_mul p).mpr h

private theorem topOp {op n : Nat} (h : n < 16) :
    pack 16 op n / 1024 = op / 64 := by
  rw [show 1024 = 16 * 64 from rfl, ← Nat.div_div_eq_div_mul, pack_div h]

private theorem memTop {p l : Nat} {s : T2MemSize} (hp : p < 2) (hl : l < 2) :
    pack 2 (pack 4 (pack 2 0xf8 p) s.encoding) l / 64 = 62 := by
  rw [show 64 = 2 * 4 * 2 * 4 from rfl, ← Nat.div_div_eq_div_mul,
    ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, pack_div hl,
    pack_div s.encoding_lt, pack_div hp]

private theorem jBit_lt {i : Nat} {s : Nat} (a : i < 2) : jBit s i < 2 := by
  unfold jBit
  split
  · exact Nat.lt_of_le_of_lt (Nat.sub_le _ _) (by decide)
  · exact a

private theorem jBit_jBit {i s : Nat} (a : i < 2) : jBit s (jBit s i) = i := by
  unfold jBit
  split
  · exact Nat.sub_sub_self (Nat.le_of_lt_succ a)
  · rfl

private theorem shiftBits_lt {n : Nat} (h : n < 33) : shiftBits n < 32 := by
  unfold shiftBits
  split
  · decide
  · exact Nat.lt_of_le_of_ne (Nat.le_of_lt_succ h) ‹_›

private theorem shiftBound {n : Nat} (h : n < 33) : shiftBits n < 64 :=
  Nat.lt_of_lt_of_le (shiftBits_lt h) (by decide)

private theorem shiftBits_small {n : Nat} (h : n < 32) : shiftBits n = n :=
  ite_eq_right (Nat.ne_of_lt h)

private theorem rightAmount_bits {n : Nat} (h : 1 ≤ n) : rightAmount (shiftBits n) = n := by
  unfold shiftBits
  split
  · subst n
    rfl
  · exact ite_eq_right (Nat.ne_of_gt h)

private theorem immHigh {u : Nat} (h : u < 4096) :
    u / 256 / 8 % 2 = u / 256 / 8 :=
  Nat.mod_eq_of_lt (div_bound (by decide) (div_bound (by decide) h))

private theorem width_lt {l w : Nat} (h : l + w ≤ 32) : w - 1 < 64 :=
  Nat.lt_of_le_of_lt (Nat.le_trans (Nat.sub_le _ _) (Nat.le_trans (Nat.le_add_left _ _) h))
    (by decide)

private theorem cond_lt (c : T2Cond) : c.encoding < 16 :=
  Nat.lt_of_lt_of_le c.encoding_lt (by decide)

private theorem cond_ne (c : T2Cond) : c.encoding ≠ 14 := Nat.ne_of_lt c.encoding_lt

local macro "fieldBound" : tactic => `(tactic|
  (repeat' first
    | assumption
    | exact T2ValReg.encoding_lt _
    | exact T2Reg.encoding_lt _
    | exact T2MemSize.encoding_lt _
    | exact T2DmbOpt.encoding_lt _
    | exact cond_lt _
    | exact Nat.lt_trans (show _ < 4 by assumption) (by decide)
    | exact Nat.mod_lt _ (by decide)
    | exact signedBits_lt (by assumption)
    | exact shiftBound (by assumption)
    | exact shiftBound (Nat.lt_succ_of_lt (by assumption))
    | exact width_lt (by assumption)
    | apply jBit_lt
    | apply pack_lt
    | apply pack_ge (by decide)
    | apply div_bound (by decide)
    | decide))

private def Valid : Halfwords → Prop
  | .narrow a => a < 0xe800
  | .wide a b => 0xe800 ≤ a ∧ a < 65536 ∧ b < 65536

private def Inverts (i : T2Instr) : Prop :=
  ∀ {w : Halfwords}, encodeT2Halfwords i = .ok w → Valid w ∧ candidate w = i

local macro "invertOp" : tactic => `(tactic|
  (intro w h
   simp only [encodeT2Halfwords, alu, dataOp, longMul, constant, immediate, shift,
     extractBits, memImm, memNeg, memReg, branch, condBranch] at h
   try split at h <;> try contradiction
   try
     rename_i guard
     have hl := And.left guard
     have hu := And.right guard
     try
       have hw := And.left hu
       have hsum := And.right hu
   cases h
   try simp only [regOp, immOp, memOp, atomicOp]
   constructor
   · simp only [Valid]
     repeat' apply And.intro
     all_goals fieldBound
   · simp +decide (disch := fieldBound) only [candidate, narrowOp, wideOp, topOp, memTop,
       pack_div, pack_mod, register, shifted, shiftBits_small, rightAmount_bits,
       memory, atomic, aluImm, immHigh, control, branchOffset, condOffset, jBit_jBit,
       Nat.mod_add_div, Nat.sub_add_cancel, Nat.reduceDiv, Nat.reduceMod, ↓reduceIte,
       reg, base, signed_signedBits, T2ValReg.encoding_ne_13, T2ValReg.encoding_ne_15,
       T2Reg.encoding_ne_15, cond_ne, T2ValReg.ofEncoding_encoding, T2Reg.ofEncoding_encoding,
       T2Cond.ofEncoding_encoding, T2MemSize.ofEncoding_encoding, T2DmbOpt.ofEncoding_encoding,
       Option.getD_some]
     try rfl))

-- Each constructor has a separate proof to bound elaboration work.
section
variable {d n m a : T2ValReg} {r b : T2Reg} {u l : Nat} {z : Int} {c : T2Cond}
  {s : T2MemSize} {k : T2DmbOpt}

private theorem inv_movReg16 : Inverts (.movReg16 r b) := by invertOp
private theorem inv_bx : Inverts (.bx m) := by invertOp
private theorem inv_blx : Inverts (.blx m) := by invertOp
private theorem inv_bkpt : Inverts (.bkpt u) := by invertOp
private theorem inv_yield : Inverts (.yield) := by invertOp
private theorem inv_wfe : Inverts (.wfe) := by invertOp
private theorem inv_nop : Inverts (.nop) := by invertOp
private theorem inv_movw : Inverts (.movw d u) := by invertOp
private theorem inv_movt : Inverts (.movt d u) := by invertOp
private theorem inv_addReg : Inverts (.addReg d n m) := by invertOp
private theorem inv_addsReg : Inverts (.addsReg d n m) := by invertOp
private theorem inv_subReg : Inverts (.subReg d n m) := by invertOp
private theorem inv_subsReg : Inverts (.subsReg d n m) := by invertOp
private theorem inv_andReg : Inverts (.andReg d n m) := by invertOp
private theorem inv_orrReg : Inverts (.orrReg d n m) := by invertOp
private theorem inv_eorReg : Inverts (.eorReg d n m) := by invertOp
private theorem inv_mvnReg : Inverts (.mvnReg d m) := by invertOp
private theorem inv_mul : Inverts (.mul d n m) := by invertOp
private theorem inv_udiv : Inverts (.udiv d n m) := by invertOp
private theorem inv_sdiv : Inverts (.sdiv d n m) := by invertOp
private theorem inv_mls : Inverts (.mls d n m a) := by invertOp
private theorem inv_lslReg : Inverts (.lslReg d n m) := by invertOp
private theorem inv_lsrReg : Inverts (.lsrReg d n m) := by invertOp
private theorem inv_asrReg : Inverts (.asrReg d n m) := by invertOp
private theorem inv_rorReg : Inverts (.rorReg d n m) := by invertOp
private theorem inv_umull : Inverts (.umull d a n m) := by invertOp
private theorem inv_smull : Inverts (.smull d a n m) := by invertOp
private theorem inv_addImm12 : Inverts (.addImm12 d n u) := by invertOp
private theorem inv_subImm12 : Inverts (.subImm12 d n u) := by invertOp
private theorem inv_addSpImm12 : Inverts (.addSpImm12 u) := by invertOp
private theorem inv_subSpImm12 : Inverts (.subSpImm12 u) := by invertOp
private theorem inv_addSpReg : Inverts (.addSpReg m) := by invertOp
private theorem inv_subSpReg : Inverts (.subSpReg m) := by invertOp
private theorem inv_cmpReg : Inverts (.cmpReg n m) := by invertOp
private theorem inv_cmpImm8 : Inverts (.cmpImm8 n u) := by invertOp
private theorem inv_lslImm : Inverts (.lslImm d m u) := by invertOp
private theorem inv_lsrImm : Inverts (.lsrImm d m u) := by invertOp
private theorem inv_asrImm : Inverts (.asrImm d m u) := by invertOp
private theorem inv_rorImm : Inverts (.rorImm d m u) := by invertOp
private theorem inv_ubfx : Inverts (.ubfx d n l u) := by invertOp
private theorem inv_sbfx : Inverts (.sbfx d n l u) := by invertOp
private theorem inv_clz : Inverts (.clz d m) := by invertOp
private theorem inv_rbit : Inverts (.rbit d m) := by invertOp
private theorem inv_revW : Inverts (.revW d m) := by invertOp
private theorem inv_rev16W : Inverts (.rev16W d m) := by invertOp
private theorem inv_ldrImm12 : Inverts (.ldrImm12 s a b u) := by invertOp
private theorem inv_strImm12 : Inverts (.strImm12 s a b u) := by invertOp
private theorem inv_ldrNeg8 : Inverts (.ldrNeg8 s a b u) := by invertOp
private theorem inv_strNeg8 : Inverts (.strNeg8 s a b u) := by invertOp
private theorem inv_ldrReg : Inverts (.ldrReg s a n m u) := by invertOp
private theorem inv_strReg : Inverts (.strReg s a n m u) := by invertOp
private theorem inv_pushFrame : Inverts (.pushFrame) := by invertOp
private theorem inv_popFrame : Inverts (.popFrame) := by invertOp
private theorem inv_bW : Inverts (.bW z) := by invertOp
private theorem inv_bCondW : Inverts (.bCondW c z) := by invertOp
private theorem inv_bl : Inverts (.bl z) := by invertOp
private theorem inv_tbhPc : Inverts (.tbhPc m) := by invertOp
private theorem inv_lda : Inverts (.lda s a b) := by invertOp
private theorem inv_stl : Inverts (.stl s a b) := by invertOp
private theorem inv_ldaex : Inverts (.ldaex s a b) := by invertOp
private theorem inv_stlex : Inverts (.stlex s d a b) := by invertOp
private theorem inv_dmb : Inverts (.dmb k) := by invertOp
private theorem inv_isb : Inverts (.isb) := by invertOp
end

private theorem inverse (i : T2Instr) : Inverts i := by
  cases i with
  | movReg16 => exact inv_movReg16
  | bx => exact inv_bx
  | blx => exact inv_blx
  | bkpt => exact inv_bkpt
  | yield => exact inv_yield
  | wfe => exact inv_wfe
  | nop => exact inv_nop
  | movw => exact inv_movw
  | movt => exact inv_movt
  | addReg => exact inv_addReg
  | addsReg => exact inv_addsReg
  | subReg => exact inv_subReg
  | subsReg => exact inv_subsReg
  | andReg => exact inv_andReg
  | orrReg => exact inv_orrReg
  | eorReg => exact inv_eorReg
  | mvnReg => exact inv_mvnReg
  | mul => exact inv_mul
  | udiv => exact inv_udiv
  | sdiv => exact inv_sdiv
  | mls => exact inv_mls
  | lslReg => exact inv_lslReg
  | lsrReg => exact inv_lsrReg
  | asrReg => exact inv_asrReg
  | rorReg => exact inv_rorReg
  | umull => exact inv_umull
  | smull => exact inv_smull
  | addImm12 => exact inv_addImm12
  | subImm12 => exact inv_subImm12
  | addSpImm12 => exact inv_addSpImm12
  | subSpImm12 => exact inv_subSpImm12
  | addSpReg => exact inv_addSpReg
  | subSpReg => exact inv_subSpReg
  | cmpReg => exact inv_cmpReg
  | cmpImm8 => exact inv_cmpImm8
  | lslImm => exact inv_lslImm
  | lsrImm => exact inv_lsrImm
  | asrImm => exact inv_asrImm
  | rorImm => exact inv_rorImm
  | ubfx => exact inv_ubfx
  | sbfx => exact inv_sbfx
  | clz => exact inv_clz
  | rbit => exact inv_rbit
  | revW => exact inv_revW
  | rev16W => exact inv_rev16W
  | ldrImm12 => exact inv_ldrImm12
  | strImm12 => exact inv_strImm12
  | ldrNeg8 => exact inv_ldrNeg8
  | strNeg8 => exact inv_strNeg8
  | ldrReg => exact inv_ldrReg
  | strReg => exact inv_strReg
  | pushFrame => exact inv_pushFrame
  | popFrame => exact inv_popFrame
  | bW => exact inv_bW
  | bCondW => exact inv_bCondW
  | bl => exact inv_bl
  | tbhPc => exact inv_tbhPc
  | lda => exact inv_lda
  | stl => exact inv_stl
  | ldaex => exact inv_ldaex
  | stlex => exact inv_stlex
  | dmb => exact inv_dmb
  | isb => exact inv_isb

end T2

theorem decodeT2Halfwords_encodeT2Halfwords {i : T2Instr} {w : Halfwords}
    (h : encodeT2Halfwords i = .ok w) : decodeT2Halfwords w = some i := by
  simp only [decodeT2Halfwords, (inverse i h).2, h, ↓reduceIte]

theorem encodeT2Halfwords_decodeT2Halfwords {i : T2Instr} {w : Halfwords}
    (h : decodeT2Halfwords w = some i) : encodeT2Halfwords i = .ok w := by
  simp only [decodeT2Halfwords] at h
  split at h
  · rename_i v hv
    split at h
    · cases h
      rw [hv, ‹v = w›]
    · contradiction
  · contradiction

namespace T2

private def readHalf : List UInt8 → Option (Nat × List UInt8)
  | a :: b :: rest => some (decodeBytesNat [a,b], rest)
  | _ => none

-- Prefixes 11101, 11110 and 11111 introduce a second halfword.
private def fetch (bs : List UInt8) : Option (Halfwords × List UInt8) :=
  match readHalf bs with
  | none => none
  | some (a, tail) =>
    if a < 0xe800 then some (.narrow a, tail)
    else
      match readHalf tail with
      | none => none
      | some (b, rest) => some (.wide a b, rest)

private theorem readHalf_bytes {a : Nat} (h : a < 65536) (rest : List UInt8) :
    readHalf (encodeBytesNat 2 a ++ rest) = some (a, rest) := by
  change some (decodeBytesNat (encodeBytesNat 2 a), rest) = _
  rw [decodeBytesNat_encodeBytesNat, Nat.mod_eq_of_lt (show a < 256 ^ 2 from h)]

private theorem fetch_bytes {w : Halfwords} (h : Valid w) (rest : List UInt8) :
    fetch (w.bytes ++ rest) = some (w, rest) := by
  cases w with
  | narrow a =>
    have ha : a < 65536 := Nat.lt_trans (show a < 0xe800 from h) (by decide)
    simp only [fetch, Halfwords.bytes, readHalf_bytes ha, ite_eq_left (show a < 0xe800 from h)]
  | wide a b =>
    obtain ⟨lo, ha, hb⟩ := h
    simp only [fetch, Halfwords.bytes, List.append_assoc, readHalf_bytes ha,
      ite_eq_right (Nat.not_lt.mpr lo), readHalf_bytes hb]

private theorem bytes_readHalf {bs rest : List UInt8} {a : Nat}
    (h : readHalf bs = some (a, rest)) : encodeBytesNat 2 a ++ rest = bs := by
  unfold readHalf at h
  split at h
  · rename_i x y tail
    cases h
    rw [show encodeBytesNat 2 (decodeBytesNat [x,y]) = [x,y] from encodeBytesNat_decodeBytesNat [x,y]]
    rfl
  · contradiction

private theorem bytes_fetch {bs rest : List UInt8} {w : Halfwords}
    (h : fetch bs = some (w, rest)) : w.bytes ++ rest = bs := by
  unfold fetch at h
  split at h
  · contradiction
  · rename_i a tail ha
    split at h
    · cases h
      exact bytes_readHalf ha
    · split at h
      · contradiction
      · rename_i b rem hb
        cases h
        rw [Halfwords.bytes, List.append_assoc, bytes_readHalf hb, bytes_readHalf ha]

end T2

def decodeT2 (bs : List UInt8) : Option (T2Instr × List UInt8) :=
  match fetch bs with
  | none => none
  | some (w, rest) =>
    match decodeT2Halfwords w with
    | none => none
    | some i => some (i, rest)

theorem decodeT2_encodeT2 {i : T2Instr} {bs : List UInt8}
    (h : encodeT2Bytes i = .ok bs) (rest : List UInt8) :
    decodeT2 (bs ++ rest) = some (i, rest) := by
  unfold encodeT2Bytes at h
  split at h
  · contradiction
  · rename_i w hw
    cases h
    simp only [decodeT2, fetch_bytes (inverse i hw).1, decodeT2Halfwords_encodeT2Halfwords hw]

/-- Every consumed byte, including all reserved fields, must match the encoder. -/
theorem encodeT2_decodeT2 {i : T2Instr} {bs rest : List UInt8}
    (h : decodeT2 bs = some (i, rest)) :
    ∃ head, encodeT2Bytes i = .ok head ∧ bs = head ++ rest := by
  unfold decodeT2 at h
  split at h
  · contradiction
  · rename_i w tail hw
    split at h
    · contradiction
    · rename_i j hj
      cases h
      exact ⟨w.bytes, by rw [encodeT2Bytes, encodeT2Halfwords_decodeT2Halfwords hj], (bytes_fetch hw).symm⟩

end LambekBackend
