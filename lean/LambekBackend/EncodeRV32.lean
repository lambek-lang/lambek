import LambekBackend.RV32Spec

/-! Hazard3 little-endian encoder. Build the six RV32 formats from the
opcode upward. Each radix is the size of the next low field. -/
namespace LambekBackend
open LambekSpec

namespace RV32

/-- Concatenate high and low fields, with the low field in radix r. -/
@[inline] def pack (r hi lo : Nat) := lo + r * hi

def signedBits (half : Nat) (d : Int) : Nat :=
  if d < 0 then (d + ↑(half + half)).toNat else d.toNat

def fits (half : Nat) (d : Int) : Prop := - (half : Int) ≤ d ∧ d < (half : Int)
instance (half : Nat) (d : Int) : Decidable (fits half d) :=
  inferInstanceAs (Decidable (- (half : Int) ≤ d ∧ d < (half : Int)))

theorem negative {h : Nat} {d : Int} (a : fits h d) (b : d < 0) :
    h ≤ (d + ↑(h + h)).toNat ∧ (d + ↑(h + h)).toNat < h + h := by
  have lo := Int.add_le_add_right a.1 (↑(h + h) : Int)
  rw [Int.natCast_add, Int.neg_add_cancel_left] at lo
  have nn := Int.le_trans (Int.natCast_nonneg h) lo
  rw [Int.natCast_add]
  constructor
  · apply Int.ofNat_le.mp
    rwa [Int.toNat_of_nonneg nn]
  · apply (Int.toNat_lt nn).mpr
    rw [Int.natCast_add]
    have lt := Int.add_lt_add_right b ((h : Int) + ↑h)
    rwa [Int.zero_add] at lt

theorem signedBits_lt {h : Nat} {d : Int} (a : fits h d) : signedBits h d < h + h := by
  unfold signedBits
  split
  · exact (negative a ‹_›).2
  · exact Nat.lt_of_lt_of_le ((Int.toNat_lt (Int.not_lt.mp ‹_›)).mpr a.2) (Nat.le_add_right h h)

theorem pack_lt {r hi lo limit : Nat} (a : lo < r) (b : hi < limit / r) :
    pack r hi lo < limit := by
  have c := Nat.add_lt_add_right a (r * hi)
  rw [Nat.add_comm r, ← Nat.mul_succ] at c
  exact Nat.lt_of_lt_of_le c (Nat.le_trans (Nat.mul_le_mul_left r b) (Nat.mul_div_le limit r))

-- Bits 31:12 | rd | opcode
@[inline] def uType (op : Nat) (d : RV32Reg) (u : Nat) :=
  pack 128 (pack 32 u d.encoding) op

-- Bits 31:20 | rs1 | funct3 | rd (or S/B immediate fragment) | opcode
@[inline] def fields (op d f : Nat) (n : RV32Reg) (hi : Nat) :=
  pack 128 (pack 32 (pack 8 (pack 32 hi n.encoding) f) d) op

@[inline] def upper (op : Nat) (d : RV32Reg) (u : Nat) : Except String Nat :=
  if u < 1048576 then .ok (uType op d u)
  else .error "RV32: unsigned 20-bit immediate out of range"

@[inline] def immediate (op f : Nat) (d n : RV32Reg) (i : Int) : Except String Nat :=
  if fits 2048 i then .ok (fields op d.encoding f n (signedBits 2048 i))
  else .error "RV32: signed 12-bit immediate out of range"

@[inline] def regOp (f7 f3 : Nat) (d n m : RV32Reg) : Except String Nat :=
  .ok (fields 0x33 d.encoding f3 n (pack 32 f7 m.encoding))

@[inline] def shift (f7 f3 : Nat) (d n : RV32Reg) (s : Nat) : Except String Nat :=
  if s < 32 then .ok (fields 0x13 d.encoding f3 n (pack 32 f7 s))
  else .error "RV32: shift amount out of range"

@[inline] def atomicOp (f5 : Nat) (aq rl : Bool) (d n m : RV32Reg) : Except String Nat :=
  let f7 := pack 2 (pack 2 f5 aq.toNat) rl.toNat
  .ok (fields 0x2f d.encoding 2 n (pack 32 f7 m.encoding))

-- J-format byte displacement bits [20 | 10:1 | 11 | 19:12].
def jumpBits (u : Nat) : Nat :=
  let mid := u / 1024
  let hi := mid / 2
  pack 256 (pack 2 (pack 1024 (hi / 256) (u % 1024)) (mid % 2)) (hi % 256)

-- B-format byte displacement bits [12 | 10:5] and [4:1 | 11].
def branchHi (u : Nat) : Nat := pack 64 (u / 16 / 64 / 2) (u / 16 % 64)
def branchLo (u : Nat) : Nat := pack 2 (u % 16) (u / 16 / 64 % 2)

end RV32
open RV32

def encodeRV32Word : RV32Instr → Except String Nat
  | .lui d i => upper 0x37 d i
  | .auipc d i => upper 0x17 d i
  | .jal d i =>
    if fits 524288 i then .ok (uType 0x6f d (jumpBits (signedBits 524288 i)))
    else .error "RV32: signed 20-bit jump out of range"
  | .jalr d n i => immediate 0x67 0 d n i
  | .bCond c n m i =>
    if fits 2048 i then
      let u := signedBits 2048 i
      .ok (fields 0x63 (branchLo u) c.encoding n (pack 32 (branchHi u) m.encoding))
    else .error "RV32: signed 12-bit branch out of range"
  | .ebreak => .ok 0x00100073
  | .load k d n i => immediate 0x03 k.encoding d n i
  | .store k n m i =>
    if fits 2048 i then
      let u := signedBits 2048 i
      .ok (fields 0x23 (u % 32) k.encoding n (pack 32 (u / 32) m.encoding))
    else .error "RV32: signed 12-bit store offset out of range"
  | .addi d n i => immediate 0x13 0 d n i
  | .sltiu d n i => immediate 0x13 3 d n i
  | .xori d n i => immediate 0x13 4 d n i
  | .ori d n i => immediate 0x13 6 d n i
  | .andi d n i => immediate 0x13 7 d n i
  | .slli d n s => shift 0x00 1 d n s
  | .srli d n s => shift 0x00 5 d n s
  | .srai d n s => shift 0x20 5 d n s
  | .rori d n s => shift 0x30 5 d n s
  | .add d n m => regOp 0x00 0 d n m
  | .sub d n m => regOp 0x20 0 d n m
  | .sll d n m => regOp 0x00 1 d n m
  | .slt d n m => regOp 0x00 2 d n m
  | .sltu d n m => regOp 0x00 3 d n m
  | .xor d n m => regOp 0x00 4 d n m
  | .srl d n m => regOp 0x00 5 d n m
  | .sra d n m => regOp 0x20 5 d n m
  | .or d n m => regOp 0x00 6 d n m
  | .and d n m => regOp 0x00 7 d n m
  | .mul d n m => regOp 0x01 0 d n m
  | .mulh d n m => regOp 0x01 1 d n m
  | .mulhu d n m => regOp 0x01 3 d n m
  | .div d n m => regOp 0x01 4 d n m
  | .divu d n m => regOp 0x01 5 d n m
  | .rem d n m => regOp 0x01 6 d n m
  | .remu d n m => regOp 0x01 7 d n m
  | .sh1add d n m => regOp 0x10 2 d n m
  | .sh2add d n m => regOp 0x10 4 d n m
  | .sh3add d n m => regOp 0x10 6 d n m
  | .rol d n m => regOp 0x30 1 d n m
  | .ror d n m => regOp 0x30 5 d n m
  | .clz d n => .ok (fields 0x13 d.encoding 1 n 0x600)
  | .ctz d n => .ok (fields 0x13 d.encoding 1 n 0x601)
  | .cpop d n => .ok (fields 0x13 d.encoding 1 n 0x602)
  | .sextB d n => .ok (fields 0x13 d.encoding 1 n 0x604)
  | .sextH d n => .ok (fields 0x13 d.encoding 1 n 0x605)
  | .rev8 d n => .ok (fields 0x13 d.encoding 5 n 0x698)
  | .zextH d n => regOp 0x04 4 d n .x0
  | .lrW a r d n => atomicOp 2 a r d n .x0
  | .scW a r d n m => atomicOp 3 a r d n m
  | .amoW op a r d n m => atomicOp op.encoding a r d n m
  | .fence k => .ok (fields 0x0f 0 0 .x0 (pack 16 k.encoding.1 k.encoding.2))
  | .fenceI => .ok 0x0000100f

namespace RV32

private theorem div_bound {a b k : Nat} (h : a < b * k) : a / b < k := by
  apply Nat.lt_of_not_ge
  intro ge
  exact Nat.not_le_of_lt h (Nat.le_trans (Nat.mul_le_mul_left b ge) (Nat.mul_div_le a b))

private theorem fields_lt {op d f hi : Nat} {n : RV32Reg} (a : op < 128) (b : d < 32)
    (c : f < 8) (e : hi < 4096) : fields op d f n hi < 2 ^ 32 :=
  pack_lt a (pack_lt b (pack_lt c (pack_lt n.encoding_lt e)))

private theorem pred_lt (k : RV32FenceKind) : k.encoding.1 < 256 :=
  Nat.lt_of_lt_of_le k.pred_lt (by decide)

private theorem uType_lt {op u : Nat} {d : RV32Reg} (a : op < 128) (b : u < 1048576) :
    uType op d u < 2 ^ 32 := pack_lt a (pack_lt d.encoding_lt b)

private theorem regOp_lt {f7 f3 : Nat} {d n m : RV32Reg} {w : Nat}
    (a : f7 < 128) (b : f3 < 8) (h : regOp f7 f3 d n m = .ok w) : w < 2 ^ 32 := by
  cases h
  exact fields_lt (by decide) d.encoding_lt b (pack_lt m.encoding_lt a)

private theorem shift_lt {f7 f3 s : Nat} {d n : RV32Reg} {w : Nat}
    (a : f7 < 128) (b : f3 < 8) (h : shift f7 f3 d n s = .ok w) : w < 2 ^ 32 := by
  unfold shift at h
  split at h
  · cases h
    exact fields_lt (by decide) d.encoding_lt b (pack_lt ‹s < 32› a)
  · contradiction

private theorem immediate_lt {op f : Nat} {d n : RV32Reg} {i : Int} {w : Nat}
    (a : op < 128) (b : f < 8) (h : immediate op f d n i = .ok w) : w < 2 ^ 32 := by
  unfold immediate at h
  split at h
  · cases h
    exact fields_lt a d.encoding_lt b (signedBits_lt ‹_›)
  · contradiction

private theorem atomicOp_lt {f : Nat} {aq rl : Bool} {d n m : RV32Reg} {w : Nat}
    (a : f < 32) (h : atomicOp f aq rl d n m = .ok w) : w < 2 ^ 32 := by
  cases h
  exact fields_lt (by decide) d.encoding_lt (by decide)
    (pack_lt m.encoding_lt (pack_lt rl.toNat_lt (pack_lt aq.toNat_lt a)))

private theorem jumpBits_lt {u : Nat} (a : u < 1048576) : jumpBits u < 1048576 :=
  pack_lt (Nat.mod_lt _ (by decide)) (pack_lt (Nat.mod_lt _ (by decide))
    (pack_lt (Nat.mod_lt _ (by decide)) (div_bound (div_bound (div_bound a)))))

private theorem branchHi_lt {u : Nat} (a : u < 4096) : branchHi u < 128 :=
  pack_lt (Nat.mod_lt _ (by decide)) (div_bound (div_bound (div_bound a)))

theorem branchLo_lt (u : Nat) : branchLo u < 32 :=
  pack_lt (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))

end RV32

theorem encodeRV32Word_lt {i : RV32Instr} {w : Nat} (h : encodeRV32Word i = .ok w) :
    w < 2 ^ 32 := by
  cases i with
  | lui d i | auipc d i =>
    simp only [encodeRV32Word, upper] at h
    split at h
    · cases h
      exact uType_lt (by decide) ‹_›
    · contradiction
  | jal d i =>
    rw [encodeRV32Word] at h
    split at h
    · cases h
      exact uType_lt (by decide) (jumpBits_lt (signedBits_lt ‹_›))
    · contradiction
  | bCond c n m i =>
    rw [encodeRV32Word] at h
    split at h
    · cases h
      exact fields_lt (by decide) (branchLo_lt _) c.encoding_lt
        (pack_lt m.encoding_lt (branchHi_lt (signedBits_lt ‹_›)))
    · contradiction
  | store k n m i =>
    rw [encodeRV32Word] at h
    split at h
    · cases h
      exact fields_lt (by decide) (Nat.mod_lt _ (by decide)) k.encoding_lt
        (pack_lt m.encoding_lt (div_bound (signedBits_lt ‹_›)))
    · contradiction
  | load k => rw [encodeRV32Word] at h; exact immediate_lt (by decide) k.encoding_lt h
  | jalr | addi | sltiu | xori | ori | andi => rw [encodeRV32Word] at h; exact immediate_lt (by decide) (by decide) h
  | slli | srli | srai | rori => rw [encodeRV32Word] at h; exact shift_lt (by decide) (by decide) h
  | add | sub | sll | slt | sltu | xor | srl | sra | or | and
  | mul | mulh | mulhu | div | divu | rem | remu
  | sh1add | sh2add | sh3add | rol | ror | zextH => rw [encodeRV32Word] at h; exact regOp_lt (by decide) (by decide) h
  | clz d | ctz d | cpop d | sextB d | sextH d | rev8 d =>
    rw [encodeRV32Word] at h
    cases h
    exact fields_lt (by decide) d.encoding_lt (by decide) (by decide)
  | lrW | scW => rw [encodeRV32Word] at h; exact atomicOp_lt (by decide) h
  | amoW op => rw [encodeRV32Word] at h; exact atomicOp_lt op.encoding_lt h
  | fence k =>
    rw [encodeRV32Word] at h
    cases h
    exact fields_lt (by decide) (by decide) (by decide) (pack_lt k.succ_lt (pred_lt k))
  | ebreak | fenceI => rw [encodeRV32Word] at h; cases h; decide

def encodeRV32Bytes (i : RV32Instr) : Except String (List UInt8) :=
  match encodeRV32Word i with
  | .error e => .error e
  | .ok w => .ok (encodeBytesNat 4 w)

theorem encodeRV32Bytes_length {i : RV32Instr} {bs : List UInt8}
    (h : encodeRV32Bytes i = .ok bs) : bs.length = 4 := by
  unfold encodeRV32Bytes at h
  split at h
  · contradiction
  · cases h
    exact encodeBytesNat_length _ _

/-- Accumulate in reverse so a long function uses constant call stack. -/
def RV32.emit : List RV32Instr → List UInt8 → Except String (List UInt8)
  | [], rev => .ok rev.reverse
  | i :: rest, rev =>
    match encodeRV32Bytes i with
    | .error e => .error e
    | .ok bs => emit rest (bs.reverseAux rev)

def encodeRV32Words (is : List RV32Instr) : Except String (List UInt8) := emit is []

def RV32Item.placeholder : RV32Item → RV32Instr
  | .word i => i
  | .symJal d _ => .jal d 0
  | .symBranch c n m _ => .bCond c n m 0
  | .symHi20 d _ => .lui d 0
  | .symLo12I op d n _ =>
    match op with
    | .addi => .addi d n 0
    | .lw => .load .lw d n 0
    | .jalr => .jalr d n 0
  | .symPcrelHi20 d _ => .auipc d 0
  | .symPcrelLo12I d n _ => .addi d n 0

def RV32Item.fixups (off : Nat) (rev : List RV32Fixup) : RV32Item → List RV32Fixup
  | .word _ => rev
  | .symJal _ t => ⟨off, .jal20, t⟩ :: rev
  | .symBranch _ _ _ t => ⟨off, .branch12, t⟩ :: rev
  | .symHi20 _ t => ⟨off, .hi20, t⟩ :: rev
  | .symLo12I _ _ _ t => ⟨off, .lo12I, t⟩ :: rev
  | .symPcrelHi20 _ t => ⟨off, .pcrelHi20, t⟩ :: rev
  | .symPcrelLo12I _ _ t => ⟨off, .pcrelLo12I, t⟩ :: rev

private def collectFixups : List RV32Item → Nat → List RV32Fixup → List RV32Fixup
  | [], _, rev => rev.reverse
  | x :: xs, off, rev => collectFixups xs (off + 4) (x.fixups off rev)

def encodeRV32Items (items : List RV32Item) : Except String RV32Chunk :=
  match encodeRV32Words (items.map RV32Item.placeholder) with
  | .error e => .error e
  | .ok bs => .ok ⟨bs, collectFixups items 0 []⟩

end LambekBackend
