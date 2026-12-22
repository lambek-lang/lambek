import LambekBackend.EncodeRV32

/-! Decode a candidate by opcode and function fields. Exact re-encoding
checks all fixed bits, including reserved register and immediate fields. -/
namespace LambekBackend
open LambekSpec RV32

namespace RV32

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

private def reg (n : Nat) := (RV32Reg.ofEncoding n).getD .x0
private def flag (n : Nat) := decide (n = 1)
private theorem flag_bit (b : Bool) : flag b.toNat = b := by cases b <;> rfl

-- Reassemble the halfword counts from the scattered J and B fields.
private def jumpOffset (u : Nat) : Int :=
  let p := u / 256
  let q := p / 2
  signed 524288 (q % 1024 + 1024 * (p % 2 + 2 * (u % 256 + 256 * (q / 1024))))

private def branchOffset (hi lo : Nat) : Int :=
  signed 2048 (lo / 2 + 16 * (hi % 64 + 64 * (lo % 2 + 2 * (hi / 64))))

private def register (f7 f3 : Nat) (d n m : RV32Reg) : RV32Instr :=
  if f7 = 0 then
    if f3 = 0 then .add d n m
    else if f3 = 1 then .sll d n m
    else if f3 = 2 then .slt d n m
    else if f3 = 3 then .sltu d n m
    else if f3 = 4 then .xor d n m
    else if f3 = 5 then .srl d n m
    else if f3 = 6 then .or d n m
    else .and d n m
  else if f7 = 1 then
    if f3 = 0 then .mul d n m
    else if f3 = 1 then .mulh d n m
    else if f3 = 3 then .mulhu d n m
    else if f3 = 4 then .div d n m
    else if f3 = 5 then .divu d n m
    else if f3 = 6 then .rem d n m
    else .remu d n m
  else if f7 = 4 then .zextH d n
  else if f7 = 0x10 then
    if f3 = 2 then .sh1add d n m
    else if f3 = 4 then .sh2add d n m
    else .sh3add d n m
  else if f7 = 0x20 then
    if f3 = 0 then .sub d n m else .sra d n m
  else if f3 = 1 then .rol d n m else .ror d n m

private def aluImm (f u : Nat) (d n : RV32Reg) : RV32Instr :=
  let i := signed 2048 u
  if f = 0 then .addi d n i
  else if f = 1 then
    if u / 32 = 0 then .slli d n (u % 32)
    else if u = 0x600 then .clz d n
    else if u = 0x601 then .ctz d n
    else if u = 0x602 then .cpop d n
    else if u = 0x604 then .sextB d n
    else .sextH d n
  else if f = 3 then .sltiu d n i
  else if f = 4 then .xori d n i
  else if f = 5 then
    let hi := u / 32
    if hi = 0 then .srli d n (u % 32)
    else if hi = 0x20 then .srai d n (u % 32)
    else if hi = 0x30 then .rori d n (u % 32)
    else .rev8 d n
  else if f = 6 then .ori d n i
  else .andi d n i

private def atomic (f7 : Nat) (d n m : RV32Reg) : RV32Instr :=
  let aq := flag (f7 / 2 % 2)
  let rl := flag (f7 % 2)
  let op := f7 / 2 / 2
  if op = 2 then .lrW aq rl d n
  else if op = 3 then .scW aq rl d n m
  else .amoW ((RV32AmoOp.ofEncoding op).getD .add) aq rl d n m

private def candidate (w : Nat) : RV32Instr :=
  let op := w % 128
  let p := w / 128
  let lo := p % 32
  let d := reg lo
  let q := p / 32
  let f := q % 8
  let n := reg (q / 8 % 32)
  let u := q / 8 / 32
  let m := reg (u % 32)
  let hi := u / 32
  if op = 0x37 then .lui d q
  else if op = 0x17 then .auipc d q
  else if op = 0x6f then .jal d (jumpOffset q)
  else if op = 0x67 then .jalr d n (signed 2048 u)
  else if op = 0x63 then .bCond ((RV32Cond.ofEncoding f).getD .eq) n m (branchOffset hi lo)
  else if op = 0x03 then .load ((RV32LoadKind.ofEncoding f).getD .lb) d n (signed 2048 u)
  else if op = 0x23 then .store ((RV32StoreKind.ofEncoding f).getD .sb) n m (signed 2048 (lo + 32 * hi))
  else if op = 0x13 then aluImm f u d n
  else if op = 0x33 then register hi f d n m
  else if op = 0x2f then atomic hi d n m
  else if op = 0x0f then
    if f = 1 then .fenceI
    else .fence ((RV32FenceKind.ofEncoding (u / 16, u % 16)).getD .iorw)
  else .ebreak

end RV32

def decodeRV32Word (word : Nat) : Option RV32Instr :=
  let i := candidate word
  match encodeRV32Word i with
  | .ok w => if w = word then some i else none
  | .error _ => none

namespace RV32

local macro "fieldBound" : tactic => `(tactic|
  (first
    | assumption
    | exact RV32Reg.encoding_lt _
    | exact RV32Cond.encoding_lt _
    | exact RV32LoadKind.encoding_lt _
    | exact RV32StoreKind.encoding_lt _
    | exact RV32FenceKind.succ_lt _
    | exact Bool.toNat_lt _
    | exact branchLo_lt _
    | exact Nat.mod_lt _ (by decide)
    | decide))

private theorem jumpOffset_bits {i : Int} (a : fits 524288 i) :
    jumpOffset (jumpBits (signedBits 524288 i)) = i := by
  simp (disch := fieldBound) only [jumpOffset, jumpBits, pack_div, pack_mod,
    Nat.mod_add_div, signed_signedBits]

private theorem branchOffset_bits {i : Int} (a : fits 2048 i) :
    branchOffset (branchHi (signedBits 2048 i)) (branchLo (signedBits 2048 i)) = i := by
  simp (disch := fieldBound) only [branchOffset, branchHi, branchLo, pack_div, pack_mod,
    Nat.mod_add_div, signed_signedBits]

private def Inverts (i : RV32Instr) : Prop :=
  ∀ {w : Nat}, encodeRV32Word i = .ok w → candidate w = i

local macro "invertOp" : tactic => `(tactic|
  (intro w h
   simp only [encodeRV32Word, upper, immediate, regOp, shift, atomicOp] at h
   try split at h <;> try contradiction
   cases h
   simp +decide (disch := fieldBound) only [candidate, fields, uType, pack_div, pack_mod,
     aluImm, register, atomic, reg, flag_bit, Nat.mod_add_div, Nat.reduceDiv, Nat.reduceMod,
     ↓reduceIte, signed_signedBits, branchOffset_bits, jumpOffset_bits,
     RV32Reg.ofEncoding_encoding, RV32Cond.ofEncoding_encoding, RV32LoadKind.ofEncoding_encoding,
     RV32StoreKind.ofEncoding_encoding, RV32FenceKind.ofEncoding_encoding,
     RV32AmoOp.ofEncoding_encoding, Option.getD_some]
   try rfl))

-- Keep each opcode proof independent of the elaboration cost of the others.
section
variable {d n m : RV32Reg} {j : Nat} {z : Int} {c : RV32Cond} {l : RV32LoadKind}
  {s : RV32StoreKind} {a r : Bool} {op : RV32AmoOp} {k : RV32FenceKind}

private theorem inv_lui : Inverts (.lui d j) := by invertOp
private theorem inv_auipc : Inverts (.auipc d j) := by invertOp
private theorem inv_jal : Inverts (.jal d z) := by invertOp
private theorem inv_jalr : Inverts (.jalr d n z) := by invertOp
private theorem inv_bCond : Inverts (.bCond c n m z) := by invertOp
private theorem inv_ebreak : Inverts (.ebreak) := by invertOp
private theorem inv_load : Inverts (.load l d n z) := by invertOp
private theorem inv_store : Inverts (.store s n m z) := by invertOp
private theorem inv_add : Inverts (.add d n m) := by invertOp
private theorem inv_sub : Inverts (.sub d n m) := by invertOp
private theorem inv_sll : Inverts (.sll d n m) := by invertOp
private theorem inv_slt : Inverts (.slt d n m) := by invertOp
private theorem inv_sltu : Inverts (.sltu d n m) := by invertOp
private theorem inv_xor : Inverts (.xor d n m) := by invertOp
private theorem inv_srl : Inverts (.srl d n m) := by invertOp
private theorem inv_sra : Inverts (.sra d n m) := by invertOp
private theorem inv_or : Inverts (.or d n m) := by invertOp
private theorem inv_and : Inverts (.and d n m) := by invertOp
private theorem inv_mul : Inverts (.mul d n m) := by invertOp
private theorem inv_mulh : Inverts (.mulh d n m) := by invertOp
private theorem inv_mulhu : Inverts (.mulhu d n m) := by invertOp
private theorem inv_div : Inverts (.div d n m) := by invertOp
private theorem inv_divu : Inverts (.divu d n m) := by invertOp
private theorem inv_rem : Inverts (.rem d n m) := by invertOp
private theorem inv_remu : Inverts (.remu d n m) := by invertOp
private theorem inv_sh1add : Inverts (.sh1add d n m) := by invertOp
private theorem inv_sh2add : Inverts (.sh2add d n m) := by invertOp
private theorem inv_sh3add : Inverts (.sh3add d n m) := by invertOp
private theorem inv_rol : Inverts (.rol d n m) := by invertOp
private theorem inv_ror : Inverts (.ror d n m) := by invertOp
private theorem inv_slli : Inverts (.slli d n j) := by invertOp
private theorem inv_srli : Inverts (.srli d n j) := by invertOp
private theorem inv_srai : Inverts (.srai d n j) := by invertOp
private theorem inv_rori : Inverts (.rori d n j) := by invertOp
private theorem inv_addi : Inverts (.addi d n z) := by invertOp
private theorem inv_sltiu : Inverts (.sltiu d n z) := by invertOp
private theorem inv_xori : Inverts (.xori d n z) := by invertOp
private theorem inv_ori : Inverts (.ori d n z) := by invertOp
private theorem inv_andi : Inverts (.andi d n z) := by invertOp
private theorem inv_clz : Inverts (.clz d n) := by invertOp
private theorem inv_ctz : Inverts (.ctz d n) := by invertOp
private theorem inv_cpop : Inverts (.cpop d n) := by invertOp
private theorem inv_sextB : Inverts (.sextB d n) := by invertOp
private theorem inv_sextH : Inverts (.sextH d n) := by invertOp
private theorem inv_rev8 : Inverts (.rev8 d n) := by invertOp
private theorem inv_zextH : Inverts (.zextH d n) := by invertOp
private theorem inv_lrW : Inverts (.lrW a r d n) := by invertOp
private theorem inv_scW : Inverts (.scW a r d n m) := by invertOp
private theorem inv_amoW : Inverts (.amoW op a r d n m) := by cases op <;> invertOp
private theorem inv_fence : Inverts (.fence k) := by cases k <;> invertOp
private theorem inv_fenceI : Inverts (.fenceI) := by invertOp
end

private theorem inverse (i : RV32Instr) : Inverts i := by
  cases i with
  | lui => exact inv_lui
  | auipc => exact inv_auipc
  | jal => exact inv_jal
  | jalr => exact inv_jalr
  | bCond => exact inv_bCond
  | ebreak => exact inv_ebreak
  | load => exact inv_load
  | store => exact inv_store
  | add => exact inv_add
  | sub => exact inv_sub
  | sll => exact inv_sll
  | slt => exact inv_slt
  | sltu => exact inv_sltu
  | xor => exact inv_xor
  | srl => exact inv_srl
  | sra => exact inv_sra
  | or => exact inv_or
  | and => exact inv_and
  | mul => exact inv_mul
  | mulh => exact inv_mulh
  | mulhu => exact inv_mulhu
  | div => exact inv_div
  | divu => exact inv_divu
  | rem => exact inv_rem
  | remu => exact inv_remu
  | sh1add => exact inv_sh1add
  | sh2add => exact inv_sh2add
  | sh3add => exact inv_sh3add
  | rol => exact inv_rol
  | ror => exact inv_ror
  | slli => exact inv_slli
  | srli => exact inv_srli
  | srai => exact inv_srai
  | rori => exact inv_rori
  | addi => exact inv_addi
  | sltiu => exact inv_sltiu
  | xori => exact inv_xori
  | ori => exact inv_ori
  | andi => exact inv_andi
  | clz => exact inv_clz
  | ctz => exact inv_ctz
  | cpop => exact inv_cpop
  | sextB => exact inv_sextB
  | sextH => exact inv_sextH
  | rev8 => exact inv_rev8
  | zextH => exact inv_zextH
  | lrW => exact inv_lrW
  | scW => exact inv_scW
  | amoW => exact inv_amoW
  | fence => exact inv_fence
  | fenceI => exact inv_fenceI

end RV32

theorem decodeRV32Word_encodeRV32Word {i : RV32Instr} {w : Nat} (h : encodeRV32Word i = .ok w) :
    decodeRV32Word w = some i := by
  simp only [decodeRV32Word, inverse i h, h, ↓reduceIte]

/-- Accepted words contain no ignored bits, including in reserved fields. -/
theorem encodeRV32Word_decodeRV32Word {i : RV32Instr} {w : Nat} (h : decodeRV32Word w = some i) :
    encodeRV32Word i = .ok w := by
  simp only [decodeRV32Word] at h
  split at h
  · rename_i v hv
    split at h
    · cases h
      rw [hv, ‹v = w›]
    · contradiction
  · contradiction

def decodeRV32Bytes (bs : List UInt8) : Option RV32Instr :=
  if bs.length = 4 then decodeRV32Word (decodeBytesNat bs) else none

private def consume : List UInt8 → List RV32Instr → Option (List RV32Instr)
  | [], rev => some rev.reverse
  | a :: b :: c :: d :: rest, rev =>
    match decodeRV32Word (decodeBytesNat [a,b,c,d]) with
    | none => none
    | some i => consume rest (i :: rev)
  | _, _ => none

def decodeRV32Stream (bs : List UInt8) : Option (List RV32Instr) := consume bs []

private theorem bytes_word {i : RV32Instr} {w : Nat} (h : encodeRV32Word i = .ok w) :
    decodeRV32Word (decodeBytesNat (encodeBytesNat 4 w)) = some i := by
  rw [decodeBytesNat_encodeBytesNat, Nat.mod_eq_of_lt (show w < 256 ^ 4 from encodeRV32Word_lt h)]
  exact decodeRV32Word_encodeRV32Word h

theorem decodeRV32Bytes_encodeRV32Bytes {i : RV32Instr} {bs : List UInt8}
    (h : encodeRV32Bytes i = .ok bs) : decodeRV32Bytes bs = some i := by
  unfold encodeRV32Bytes at h
  split at h
  · contradiction
  · rename_i w hw
    cases h
    rw [decodeRV32Bytes, encodeBytesNat_length, ite_eq_left rfl]
    exact bytes_word hw

private theorem consume_word {i : RV32Instr} {w : Nat} (h : encodeRV32Word i = .ok w)
    (tail : List UInt8) (acc : List RV32Instr) :
    consume (encodeBytesNat 4 w ++ tail) acc = consume tail (i :: acc) := by
  have hw := bytes_word h
  simp only [encodeBytesNat, List.cons_append, List.nil_append] at hw ⊢
  rw [consume, hw]

/-- The two reverse accumulators represent the same prefix at every step. -/
private theorem consume_emit {is : List RV32Instr} {bs rev : List UInt8} {acc : List RV32Instr}
    (prefixOK : ∀ tail, consume (rev.reverse ++ tail) [] = consume tail acc)
    (h : emit is rev = .ok bs) : decodeRV32Stream bs = some (acc.reverse ++ is) := by
  induction is generalizing rev acc with
  | nil =>
    rw [emit] at h
    cases h
    have e := prefixOK []
    rw [List.append_nil, consume] at e
    rw [List.append_nil]
    exact e
  | cons i rest ih =>
    rw [emit, encodeRV32Bytes] at h
    cases hw : encodeRV32Word i with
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

theorem decodeRV32Stream_encodeRV32Words {is : List RV32Instr} {bs : List UInt8}
    (h : encodeRV32Words is = .ok bs) : decodeRV32Stream bs = some is :=
  consume_emit (rev := []) (acc := []) (fun _ => rfl) h

/-- Decode the instruction placeholders before the linker resolves fixups. -/
def decodeChunkRV32 (c : RV32Chunk) : Option (List RV32Instr) := decodeRV32Stream c.bytes

theorem decodeChunkRV32_encodeItems {items : List RV32Item} {c : RV32Chunk}
    (h : encodeRV32Items items = .ok c) :
    decodeChunkRV32 c = some (items.map RV32Item.placeholder) := by
  unfold encodeRV32Items at h
  split at h
  · contradiction
  · rename_i bs hb
    cases h
    exact decodeRV32Stream_encodeRV32Words hb

end LambekBackend
