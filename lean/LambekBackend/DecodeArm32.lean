import LambekBackend.EncodeArm32

/-! Decode the discriminating fields and check the candidate by exact
re-encoding. This also checks fixed bits, operand classes and alias rules. -/
namespace LambekBackend
open LambekSpec Arm32

namespace Arm32

def signed (half u : Nat) : Int :=
  if u < half then ↑u else (u : Int) - ↑(half + half)

theorem signed_signedBits {half : Nat} {d : Int} (h : fits half d = true) :
    signed half (signedBits half d) = d := by
  simp only [fits, decide_eq_true_eq] at h
  unfold signed signedBits
  split <;> split <;> omega

private def val (r : Nat) := (Arm32ValReg.ofEncoding r).getD .r0
private def reg (r : Nat) := (Arm32Reg.ofEncoding r).getD .sp
private def condOf (c : Nat) := (Arm32Cond.ofEncoding c).getD .al

private def rightShift (s : Nat) := if s = 0 then 32 else s

-- Bits 6:4 encode the shift kind and distinguish register counts from
-- immediate counts. The register count occupies bits 11:8.
private def move (c d tag m : Nat) : Arm32Instr :=
  let k := tag % 8
  let s := tag / 8
  let r := val (tag / 16)
  if k = 0 then
    if s = 0 then .movReg (condOf c) (reg d) (reg m) else .lslImm (val d) (val m) s
  else if k = 2 then .lsrImm (val d) (val m) (rightShift s)
  else if k = 4 then .asrImm (val d) (val m) (rightShift s)
  else if k = 6 then .rorImm (val d) (val m) s
  else if k = 1 then .lslReg (val d) (val m) r
  else if k = 3 then .lsrReg (val d) (val m) r
  else if k = 5 then .asrReg (val d) (val m) r
  else .rorReg (val d) (val m) r

private def aluReg (op tag : Nat) (n d m : Arm32ValReg) : Arm32Instr :=
  let r := val (tag / 16)
  if op = 0 then
    if tag % 16 = 9 then .mul n m r else .andReg d n m
  else if op = 2 then .eorReg d n m
  else if op = 4 then .subReg d n m
  else if op = 5 then .subsReg d n m
  else if op = 8 then
    if tag % 8 = 1 then .umull d n m r
    else if tag / 8 = 0 then .addReg d n m else .addRegLsl d n m (tag / 8)
  else if op = 9 then .addsReg d n m
  else .smull d n m r

private def halfword (op n d tag m : Nat) : Arm32Instr :=
  let i := m + 16 * (tag / 16)
  if op = 0x18 then .strReg .h16 (val d) (reg n) (val m) 0
  else if op = 0x19 then .ldrReg .h16 (val d) (reg n) (val m) 0
  else if op = 0x14 then .strImm .h16 false (val d) (reg n) i
  else if op = 0x15 then .ldrImm .h16 false (val d) (reg n) i
  else if op = 0x1c then .strImm .h16 true (val d) (reg n) i
  else .ldrImm .h16 true (val d) (reg n) i

private def exclusive (op : Nat) (n d m : Arm32ValReg) : Arm32Instr :=
  if op = 0x18 then .strex .w32 d m n
  else if op = 0x19 then .ldrex .w32 d n
  else if op = 0x1c then .strex .b8 d m n
  else if op = 0x1d then .ldrex .b8 d n
  else if op = 0x1e then .strex .h16 d m n
  else .ldrex .h16 d n

-- Under 0001, bits 7:4 separate halfwords (1011), exclusives (1001)
-- and unshifted ALU operations (0000).
private def misc (c op n d tag m : Nat) : Arm32Instr :=
  if op = 0x1a then move c d tag m
  else if tag % 16 = 11 then halfword op n d tag m
  else if tag % 16 = 9 then exclusive op (val n) (val d) (val m)
  else if op = 0x11 then .tstReg (val n) (val m)
  else if op = 0x15 then .cmpReg (val n) (val m)
  else if op = 0x16 then .clz (val d) (val m)
  else if op = 0x18 then .orrReg (val d) (val n) (val m)
  else if op = 0x1c then .bicReg (val d) (val n) (val m)
  else .mvnReg (val d) (val m)

private def aluImm (c op n d u : Nat) : Arm32Instr :=
  let r := u / 256
  let i := u % 256
  if op = 0x24 then .subImm (reg d) (reg n) r i
  else if op = 0x25 then .subsImm (val d) (val n) r i
  else if op = 0x26 then .rsbImm (val d) (val n) r i
  else if op = 0x28 then
    if n = 15 then .addPcImm (val d) r i else .addImm (condOf c) (reg d) (reg n) r i
  else if op = 0x29 then .addsImm (val d) (val n) r i
  else if op = 0x31 then .tstImm (val n) r i
  else if op = 0x32 then if u = 0 then .nop else .yield
  else if op = 0x35 then .cmpImm (val n) r i
  else if op = 0x38 then .orrImm (val d) (val n) r i
  else if op = 0x3a then .movImm (condOf c) (val d) r i
  else .mvnImm (val d) r i

private def transfer (op u : Nat) (n : Arm32Reg) (t : Arm32ValReg) : Arm32Instr :=
  let sz := if op % 8 < 4 then Arm32MemSize.w32 else .b8
  let up := decide (op % 16 ≥ 8)
  let m := val (u % 16)
  let s := u / 16 / 8
  if op = 0x57 then .clrex
  else if op < 0x60 then
    if op % 2 = 1 then .ldrImm sz up t n u else .strImm sz up t n u
  else if op % 2 = 1 then .ldrReg sz t n m s else .strReg sz t n m s

private def media (op tag : Nat) (d m : Arm32ValReg) : Arm32Instr :=
  if op = 0x6a then .sxtb d m
  else if op = 0x6e then .uxtb d m
  else if op = 0x6f then .uxth d m
  else if tag = 7 then .sxth d m
  else if tag = 0xf3 then .rev d m
  else .rev16 d m

private def operands (c op n d u : Nat) : Arm32Instr :=
  let tag := u / 16
  let m := u % 16
  if op < 0x10 then aluReg op tag (val n) (val d) (val m)
  else if op < 0x20 then misc c op n d tag m
  else if op < 0x40 then aluImm c op n d u
  else if op / 16 = 6 then media op tag (val d) (val m)
  else if op < 0x80 then transfer op u (reg n) (val d)
  else if u = 0xfba then .dmbCp15 (val d)
  else if u = 0xf9a then .dsbCp15 (val d)
  else .isbCp15 (val d)

private def narrow (c op p : Nat) : Arm32Instr :=
  if op = 0x92 then .pushMask (p % 65536)
  else if op = 0x8b then .popMask (p % 65536)
  else if op = 0x12 then
    let m := p % 16
    let k := p / 16 % 16
    if k = 7 then .bkpt (m + 16 * (p / 16 / 16))
    else if k = 1 then .bx (val m) else .blx (val m)
  else operands c op (p / 4096 / 16) (p / 4096 % 16) (p % 4096)

private def dispatch (c major p : Nat) : Arm32Instr :=
  if major = 10 then
    let z := signed 0x800000 p
    if condOf c = .al then .b z else .bCond (condOf c) z
  else if major = 11 then .bl (signed 0x800000 p)
  else if major = 15 then .svc p
  else narrow c (p / 0x100000 + 16 * major) (p % 0x100000)

private def candidate (w : Nat) : Arm32Instr :=
  let head := w / 0x1000000
  dispatch (head / 16) (head % 16) (w % 0x1000000)

end Arm32

def decodeArm32Word (word : Nat) : Option Arm32Instr :=
  let i := candidate word
  match encodeArm32Word i with
  | .ok w => if w = word then some i else none
  | .error _ => none

namespace Arm32

theorem pack_div {r hi lo : Nat} (a : lo < r) : pack r hi lo / r = hi := by
  rw [pack, Nat.add_mul_div_left _ _ (Nat.zero_lt_of_lt a), Nat.div_eq_of_lt a, Nat.zero_add]

theorem pack_mod {r hi lo : Nat} (a : lo < r) : pack r hi lo % r = lo := by
  rw [pack, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt a]

private theorem candidate_wide {c major p : Nat} (a : major < 16) (b : p < 0x1000000) :
    candidate (wide c major p) = dispatch c major p := by
  rw [candidate, wide, pack_div b, pack_mod b]
  dsimp only
  rw [pack_div a, pack_mod a]

private theorem candidate_normal {c op p : Nat} (a : op < 256) (b : p < 0x100000)
    (k : op / 16 ≠ 10 ∧ op / 16 ≠ 11 ∧ op / 16 ≠ 15) :
    candidate (normal c op p) = narrow c op p := by
  rw [normal, candidate_wide (by omega) (pack_lt b (Nat.mod_lt _ (by decide)))]
  simp only [dispatch, k.1, k.2.1, k.2.2, ↓reduceIte, pack_div b, pack_mod b, Nat.mod_add_div]

private theorem candidate_fields {c op n d u : Nat} (a : op < 256) (x : n < 16) (y : d < 16)
    (z : u < 4096) (k : op / 16 ≠ 10 ∧ op / 16 ≠ 11 ∧ op / 16 ≠ 15)
    (l : op ≠ 0x92 ∧ op ≠ 0x8b ∧ op ≠ 0x12) :
    candidate (fields c op n d u) = operands c op n d u := by
  rw [fields, candidate_normal a (pack_lt z (pack_lt y x)) k]
  simp only [narrow, l.1, l.2.1, l.2.2, ↓reduceIte, pack_div z, pack_mod z, pack_div y, pack_mod y]

private theorem tag_mod {r k : Nat} : pack 16 r k % 8 = k % 8 := by
  unfold pack
  omega

private theorem shift_short {s : Nat} (h : 0 < s ∧ s ≤ 31) : s % 32 = s := by omega

private theorem shift_long {s : Nat} (h : 0 < s ∧ s ≤ 32) :
    rightShift (s % 32) = s := by unfold rightShift; split <;> omega

private theorem shifted_ne_zero {s : Nat} (h : 0 < s ∧ s ≤ 31) : s ≠ 0 := by omega

private def Inverts (i : Arm32Instr) : Prop :=
  ∀ {w : Nat}, encodeArm32Word i = .ok w → candidate w = i

local macro "fieldBound" : tactic => `(tactic|
  (repeat' first
    | assumption
    | exact Arm32ValReg.encoding_lt _
    | exact Arm32Reg.encoding_lt _
    | exact signedBits_lt (by assumption)
    | exact Nat.mod_lt _ (by decide)
    | apply pack_lt
    | decide
    | omega))

local macro "invertOp" : tactic => `(tactic|
  (intro w h
   simp +decide only [encodeArm32Word, immediate, shiftImm, longMul, memImm, memReg,
     exclusiveOp, stack, branch, Bool.toNat, ↓reduceIte, Nat.reduceAdd] at h
   repeat' first | contradiction | split at h
   cases h
   simp +decide (disch := fieldBound) only [regOp, candidate_fields, candidate_normal,
     candidate_wide, dispatch, narrow, operands, aluReg, misc, move, halfword, exclusive,
     aluImm, transfer, media, tag_mod, pack_mod, pack_div, Nat.mod_add_div,
     Nat.reduceDiv, Nat.reduceMod, Nat.reduceAdd, Nat.reduceMul, ↓reduceIte,
     shift_short, shift_long, shifted_ne_zero, signed_signedBits, val, reg, condOf,
     Arm32Reg.encoding_ne_15, Arm32ValReg.ofEncoding_encoding, Arm32Reg.ofEncoding_encoding,
     Arm32Cond.ofEncoding_encoding, Option.getD_some, *]
   try rfl))

section
variable {d n m t : Arm32ValReg} {a b : Arm32Reg} {r i : Nat} {z : Int} {c : Arm32Cond}
  {sz : Arm32MemSize} {up : Bool}

private theorem inv_movReg : Inverts (.movReg c a b) := by invertOp
private theorem inv_movImm : Inverts (.movImm c d r i) := by invertOp
private theorem inv_mvnReg : Inverts (.mvnReg d m) := by invertOp
private theorem inv_mvnImm : Inverts (.mvnImm d r i) := by invertOp
private theorem inv_addReg : Inverts (.addReg d n m) := by invertOp
private theorem inv_addsReg : Inverts (.addsReg d n m) := by invertOp
private theorem inv_subReg : Inverts (.subReg d n m) := by invertOp
private theorem inv_subsReg : Inverts (.subsReg d n m) := by invertOp
private theorem inv_andReg : Inverts (.andReg d n m) := by invertOp
private theorem inv_orrReg : Inverts (.orrReg d n m) := by invertOp
private theorem inv_eorReg : Inverts (.eorReg d n m) := by invertOp
private theorem inv_bicReg : Inverts (.bicReg d n m) := by invertOp
private theorem inv_addRegLsl : Inverts (.addRegLsl d n m i) := by invertOp
private theorem inv_addImm : Inverts (.addImm c a b r i) := by invertOp
private theorem inv_addsImm : Inverts (.addsImm d n r i) := by invertOp
private theorem inv_subImm : Inverts (.subImm a b r i) := by invertOp
private theorem inv_subsImm : Inverts (.subsImm d n r i) := by invertOp
private theorem inv_rsbImm : Inverts (.rsbImm d n r i) := by invertOp
private theorem inv_orrImm : Inverts (.orrImm d n r i) := by invertOp
private theorem inv_addPcImm : Inverts (.addPcImm d r i) := by invertOp
private theorem inv_cmpReg : Inverts (.cmpReg n m) := by invertOp
private theorem inv_cmpImm : Inverts (.cmpImm n r i) := by invertOp
private theorem inv_tstReg : Inverts (.tstReg n m) := by invertOp
private theorem inv_tstImm : Inverts (.tstImm n r i) := by invertOp
private theorem inv_mul : Inverts (.mul d n m) := by invertOp
private theorem inv_umull : Inverts (.umull d t n m) := by invertOp
private theorem inv_smull : Inverts (.smull d t n m) := by invertOp
private theorem inv_lslImm : Inverts (.lslImm d m i) := by invertOp
private theorem inv_lsrImm : Inverts (.lsrImm d m i) := by invertOp
private theorem inv_asrImm : Inverts (.asrImm d m i) := by invertOp
private theorem inv_rorImm : Inverts (.rorImm d m i) := by invertOp
private theorem inv_lslReg : Inverts (.lslReg d n m) := by invertOp
private theorem inv_lsrReg : Inverts (.lsrReg d n m) := by invertOp
private theorem inv_asrReg : Inverts (.asrReg d n m) := by invertOp
private theorem inv_rorReg : Inverts (.rorReg d n m) := by invertOp
private theorem inv_uxtb : Inverts (.uxtb d m) := by invertOp
private theorem inv_uxth : Inverts (.uxth d m) := by invertOp
private theorem inv_sxtb : Inverts (.sxtb d m) := by invertOp
private theorem inv_sxth : Inverts (.sxth d m) := by invertOp
private theorem inv_clz : Inverts (.clz d m) := by invertOp
private theorem inv_rev : Inverts (.rev d m) := by invertOp
private theorem inv_rev16 : Inverts (.rev16 d m) := by invertOp
private theorem inv_ldrImm : Inverts (.ldrImm sz up t a i) := by cases sz <;> cases up <;> invertOp
private theorem inv_strImm : Inverts (.strImm sz up t a i) := by cases sz <;> cases up <;> invertOp
private theorem inv_ldrReg : Inverts (.ldrReg sz t a m i) := by cases sz <;> invertOp
private theorem inv_strReg : Inverts (.strReg sz t a m i) := by cases sz <;> invertOp
private theorem inv_pushMask : Inverts (.pushMask i) := by invertOp
private theorem inv_popMask : Inverts (.popMask i) := by invertOp
private theorem inv_b : Inverts (.b z) := by invertOp
private theorem inv_bCond : Inverts (.bCond c z) := by invertOp
private theorem inv_bl : Inverts (.bl z) := by invertOp
private theorem inv_bx : Inverts (.bx m) := by invertOp
private theorem inv_blx : Inverts (.blx m) := by invertOp
private theorem inv_ldrex : Inverts (.ldrex sz t n) := by cases sz <;> invertOp
private theorem inv_strex : Inverts (.strex sz d t n) := by cases sz <;> invertOp
private theorem inv_clrex : Inverts (.clrex) := by intro w h; cases h; rfl
private theorem inv_dmbCp15 : Inverts (.dmbCp15 t) := by invertOp
private theorem inv_dsbCp15 : Inverts (.dsbCp15 t) := by invertOp
private theorem inv_isbCp15 : Inverts (.isbCp15 t) := by invertOp
private theorem inv_nop : Inverts (.nop) := by intro w h; cases h; rfl
private theorem inv_yield : Inverts (.yield) := by intro w h; cases h; rfl
private theorem inv_svc : Inverts (.svc i) := by invertOp
private theorem inv_bkpt : Inverts (.bkpt i) := by invertOp
end

private theorem inverse (i : Arm32Instr) : Inverts i := by
  cases i with
  | movReg => exact inv_movReg
  | movImm => exact inv_movImm
  | mvnReg => exact inv_mvnReg
  | mvnImm => exact inv_mvnImm
  | addReg => exact inv_addReg
  | addsReg => exact inv_addsReg
  | subReg => exact inv_subReg
  | subsReg => exact inv_subsReg
  | andReg => exact inv_andReg
  | orrReg => exact inv_orrReg
  | eorReg => exact inv_eorReg
  | bicReg => exact inv_bicReg
  | addRegLsl => exact inv_addRegLsl
  | addImm => exact inv_addImm
  | addsImm => exact inv_addsImm
  | subImm => exact inv_subImm
  | subsImm => exact inv_subsImm
  | rsbImm => exact inv_rsbImm
  | orrImm => exact inv_orrImm
  | addPcImm => exact inv_addPcImm
  | cmpReg => exact inv_cmpReg
  | cmpImm => exact inv_cmpImm
  | tstReg => exact inv_tstReg
  | tstImm => exact inv_tstImm
  | mul => exact inv_mul
  | umull => exact inv_umull
  | smull => exact inv_smull
  | lslImm => exact inv_lslImm
  | lsrImm => exact inv_lsrImm
  | asrImm => exact inv_asrImm
  | rorImm => exact inv_rorImm
  | lslReg => exact inv_lslReg
  | lsrReg => exact inv_lsrReg
  | asrReg => exact inv_asrReg
  | rorReg => exact inv_rorReg
  | uxtb => exact inv_uxtb
  | uxth => exact inv_uxth
  | sxtb => exact inv_sxtb
  | sxth => exact inv_sxth
  | clz => exact inv_clz
  | rev => exact inv_rev
  | rev16 => exact inv_rev16
  | ldrImm => exact inv_ldrImm
  | strImm => exact inv_strImm
  | ldrReg => exact inv_ldrReg
  | strReg => exact inv_strReg
  | pushMask => exact inv_pushMask
  | popMask => exact inv_popMask
  | b => exact inv_b
  | bCond => exact inv_bCond
  | bl => exact inv_bl
  | bx => exact inv_bx
  | blx => exact inv_blx
  | ldrex => exact inv_ldrex
  | strex => exact inv_strex
  | clrex => exact inv_clrex
  | dmbCp15 => exact inv_dmbCp15
  | dsbCp15 => exact inv_dsbCp15
  | isbCp15 => exact inv_isbCp15
  | nop => exact inv_nop
  | yield => exact inv_yield
  | svc => exact inv_svc
  | bkpt => exact inv_bkpt

end Arm32

theorem decodeArm32Word_encodeArm32Word {i : Arm32Instr} {w : Nat} (h : encodeArm32Word i = .ok w) :
    decodeArm32Word w = some i := by
  simp only [decodeArm32Word, inverse i h, h, ↓reduceIte]

/-- The images of distinct instructions are disjoint, including across formats. -/
theorem encodeArm32Word_injective {i j : Arm32Instr} {w : Nat}
    (hi : encodeArm32Word i = .ok w) (hj : encodeArm32Word j = .ok w) : i = j :=
  Option.some.inj ((decodeArm32Word_encodeArm32Word hi).symm.trans
    (decodeArm32Word_encodeArm32Word hj))

/-- Accepted words contain no ignored bits, including in reserved fields. -/
theorem encodeArm32Word_decodeArm32Word {i : Arm32Instr} {w : Nat} (h : decodeArm32Word w = some i) :
    encodeArm32Word i = .ok w := by
  simp only [decodeArm32Word] at h
  split at h
  · rename_i v hv
    split at h
    · cases h
      rw [hv, ‹v = w›]
    · contradiction
  · contradiction

def decodeArm32Bytes (bs : List UInt8) : Option Arm32Instr :=
  if bs.length = 4 then decodeArm32Word (decodeBytesNat bs) else none

private def consume : List UInt8 → List Arm32Instr → Option (List Arm32Instr)
  | [], rev => some rev.reverse
  | a :: b :: c :: d :: rest, rev =>
    match decodeArm32Word (decodeBytesNat [a,b,c,d]) with
    | none => none
    | some i => consume rest (i :: rev)
  | _, _ => none

def decodeArm32Stream (bs : List UInt8) : Option (List Arm32Instr) := consume bs []

private theorem bytes_word {i : Arm32Instr} {w : Nat} (h : encodeArm32Word i = .ok w) :
    decodeArm32Word (decodeBytesNat (encodeBytesNat 4 w)) = some i := by
  rw [decodeBytesNat_encodeBytesNat, Nat.mod_eq_of_lt (show w < 256 ^ 4 from encodeArm32Word_lt h)]
  exact decodeArm32Word_encodeArm32Word h

theorem decodeArm32Bytes_encodeArm32Bytes {i : Arm32Instr} {bs : List UInt8}
    (h : encodeArm32Bytes i = .ok bs) : decodeArm32Bytes bs = some i := by
  unfold encodeArm32Bytes at h
  split at h
  · contradiction
  · rename_i w hw
    cases h
    rw [decodeArm32Bytes, encodeBytesNat_length, ite_eq_left rfl]
    exact bytes_word hw

private theorem consume_word {i : Arm32Instr} {w : Nat} (h : encodeArm32Word i = .ok w)
    (tail : List UInt8) (acc : List Arm32Instr) :
    consume (encodeBytesNat 4 w ++ tail) acc = consume tail (i :: acc) := by
  have hw := bytes_word h
  simp only [encodeBytesNat, List.cons_append, List.nil_append] at hw ⊢
  rw [consume, hw]

/-- The two reverse accumulators represent the same prefix at every step. -/
private theorem consume_emit {is : List Arm32Instr} {bs rev : List UInt8} {acc : List Arm32Instr}
    (prefixOK : ∀ tail, consume (rev.reverse ++ tail) [] = consume tail acc)
    (h : emit is rev = .ok bs) : decodeArm32Stream bs = some (acc.reverse ++ is) := by
  induction is generalizing rev acc with
  | nil =>
    rw [emit] at h
    cases h
    have e := prefixOK []
    rw [List.append_nil, consume] at e
    rw [List.append_nil]
    exact e
  | cons i rest ih =>
    rw [emit, encodeArm32Bytes] at h
    cases hw : encodeArm32Word i with
    | error e => simp only [hw] at h; contradiction
    | ok w =>
      simp only [hw] at h
      have step : ∀ tail, consume (((encodeBytesNat 4 w).reverseAux rev).reverse ++ tail) [] =
          consume tail (i :: acc) := by
        intro tail
        rw [List.reverseAux_eq, List.reverse_append, List.reverse_reverse, List.append_assoc,
          prefixOK, consume_word hw]
      have result := ih step h
      rw [List.reverse_cons, List.append_assoc, List.singleton_append] at result
      exact result

theorem decodeArm32Stream_encodeArm32Words {is : List Arm32Instr} {bs : List UInt8}
    (h : encodeArm32Words is = .ok bs) : decodeArm32Stream bs = some is :=
  consume_emit (rev := []) (acc := []) (fun _ => rfl) h

/-- Decode the instruction placeholders before the linker resolves fixups. -/
def decodeChunkArm32 (c : Arm32Chunk) : Option (List Arm32Instr) := decodeArm32Stream c.bytes

theorem decodeChunkArm32_encodeItems {items : List Arm32Item} {c : Arm32Chunk}
    (h : encodeArm32Items items = .ok c) :
    decodeChunkArm32 c = some (items.map Arm32Item.placeholder) := by
  unfold encodeArm32Items at h
  split at h
  · contradiction
  split at h
  · contradiction
  · rename_i bs hb
    cases h
    exact decodeArm32Stream_encodeArm32Words hb

end LambekBackend
