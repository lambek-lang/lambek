import LambekBackend.EncodeAArch64

/-! Decode the ARMv8.0-A subset by instruction class, then check the exact
encoding. This last comparison rejects reserved fields, unsupported register
forms and noncanonical words, including all out-of-range Nat inputs. -/
namespace LambekBackend
open LambekSpec A64

namespace A64

def signed (half u : Nat) : Int :=
  if u < half then ↑u else (u : Int) - ↑(half + half)

private theorem negative {h : Nat} {d : Int} (a : fits h d) (b : d < 0) :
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

theorem pack_lt {r hi lo limit : Nat} (a : lo < r) (b : hi < limit / r) :
    pack r hi lo < limit := by
  have c := Nat.add_lt_add_right a (r * hi)
  rw [Nat.add_comm r, ← Nat.mul_succ] at c
  exact Nat.lt_of_lt_of_le c (Nat.le_trans (Nat.mul_le_mul_left r b) (Nat.mul_div_le limit r))

theorem pack_div {r hi lo : Nat} (a : lo < r) : pack r hi lo / r = hi := by
  rw [pack, Nat.add_mul_div_left _ _ (Nat.zero_lt_of_lt a), Nat.div_eq_of_lt a, Nat.zero_add]

theorem pack_mod {r hi lo : Nat} (a : lo < r) : pack r hi lo % r = lo := by
  rw [pack, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt a]

private def val (n : Nat) := (A64ValReg.ofEncoding n).getD .xzr
private def base (n : Nat) := (A64BaseReg.ofEncoding n).getD .sp
private def gp (n : Nat) := (A64Reg.ofEncoding n).getD .x0
private def width (n : Nat) := (A64Width.ofEncoding n).getD .w32
private def size (n : Nat) := (A64MemSize.ofEncoding n).getD .b8
private def cond (n : Nat) := (A64Cond.ofEncoding n).getD .nv
private def barrier (n : Nat) := (DmbOpt.ofEncoding n).getD .sy
private def flag (n : Nat) := decide (n = 1)

private theorem flag_bit (b : Bool) : flag b.toNat = b := by cases b <;> rfl

private def immediate (op top p : Nat) : A64Instr :=
  let w := width (top / 4)
  let tag := top % 4
  match op with
  | 0x10 =>
    let i := signed 1048576 (tag + 4 * (p / 32))
    if top / 4 = 0 then .adr (val (p % 32)) i else .adrp (val (p % 32)) i
  | 0x11 =>
    let lo := p % 0x400000
    let sh := flag (p / 0x400000)
    let i := lo / 1024
    let n := base (lo % 1024 / 32)
    let d := lo % 1024 % 32
    match tag with
    | 0 => .addImm w (base d) n i sh
    | 1 => .addsImm w (val d) n i sh
    | 2 => .subImm w (base d) n i sh
    | _ => .subsImm w (val d) n i sh
  | 0x12 =>
    let lo := p % 0x800000
    let hw := lo / 0x200000
    let i := lo % 0x200000 / 32
    let d := val (lo % 0x200000 % 32)
    match tag with
    | 0 => .movn w d i hw
    | 2 => .movz w d i hw
    | _ => .movk w d i hw
  | _ =>
    let lo := p % 0x400000
    let r := lo / 65536
    let s := lo % 65536 / 1024
    let nd := lo % 65536 % 1024
    let n := val (nd / 32)
    let d := val (nd % 32)
    if tag = 0 then .sbfm w d n r s else .ubfm w d n r s

private def register (op top p : Nat) : A64Instr :=
  let w := width (top / 4)
  let tag := top % 4
  let mode := p / 0x200000
  let lo := p % 0x200000
  let m := val (lo / 65536)
  let sub := lo % 65536 / 1024
  let nd := lo % 65536 % 1024
  let n := val (nd / 32)
  let d := val (nd % 32)
  match op with
  | 0x0a =>
    match tag with
    | 0 => .andReg w d n m
    | 1 => if mode = 0 then .orrReg w d n m else .ornReg w d n m
    | 2 => .eorReg w d n m
    | _ => .andsReg w d n m
  | 0x0b =>
    if mode = 1 then .addExtSp (base (nd % 32)) (base (nd / 32)) m
    else match tag with
    | 0 => .addReg w d n m
    | 1 => .addsReg w d n m
    | 2 => .subReg w d n m
    | _ => .subsReg w d n m
  | 0x1a =>
    if tag = 2 then
      let wide := flag (top / 4)
      let rd := gp (nd % 32)
      let rn := gp (nd / 32)
      match sub with
      | 0 => .rbit wide rd rn
      | 1 => .rev16 wide rd rn
      | 4 => .clz wide rd rn
      | _ => .rev wide rd rn
    else if mode = 4 then
      let c := cond (sub / 4)
      if sub % 4 = 0 then .csel w c d n m else .csinc w c d n m
    else match sub with
    | 2 => .udiv w d n m
    | 3 => .sdiv w d n m
    | 8 => .lslv w d n m
    | 9 => .lsrv w d n m
    | 10 => .asrv w d n m
    | _ => .rorv w d n m
  | _ =>
    if mode = 6 then .umulh (gp (nd % 32)) (gp (nd / 32)) (gp (lo / 65536))
    else if mode = 2 then .smulh (gp (nd % 32)) (gp (nd / 32)) (gp (lo / 65536))
    else
    let a := val (sub % 32)
    if sub / 32 = 0 then .madd w d n m a else .msub w d n m a

private def exclusive (top p : Nat) : A64Instr :=
  let s := size (top / 2)
  let lo := p % 0x200000
  let rs := val (lo / 65536)
  let sub := lo % 65536 / 1024
  let order := flag (sub / 32)
  let u := val (sub % 32)
  let nt := lo % 65536 % 1024
  let n := base (nt / 32)
  let t := val (nt % 32)
  match p / 0x200000 with
  | 0 => .stxr s order rs t n
  | 1 => .stxp order rs t u n
  | 2 => .ldxr s order t n
  | 3 => .ldxp order t u n
  | 4 => .stlr s t n
  | _ => .ldar s t n

private def memory (op top p : Nat) : A64Instr :=
  let s := size (top / 2)
  if op = 0x19 then
    let lo := p % 0x400000
    let i := lo / 1024
    let n := base (lo % 1024 / 32)
    let t := val (lo % 1024 % 32)
    match p / 0x400000 with
    | 0 => .strUoff s t n i
    | 1 => .ldrUoff s t n i
    | _ => .ldrswUoff t n i
  else
    let mode := p / 0x200000
    let lo := p % 0x200000
    if mode % 2 = 0 then
      let i := signed 256 (lo / 4096)
      let n := base (lo % 4096 / 32)
      let t := val (lo % 4096 % 32)
      if mode = 0 then .stur s t n i else .ldur s t n i
    else
      let m := val (lo / 65536)
      let nt := lo % 65536 % 1024
      let n := base (nt / 32)
      let t := val (nt % 32)
      if mode = 1 then .strReg s t n m else .ldrReg s t n m

private def pairMem (p : Nat) : A64Instr :=
  let lo := p % 0x400000
  let i := signed 64 (lo / 32768)
  let u := val (lo % 32768 / 1024)
  let nt := lo % 32768 % 1024
  let n := base (nt / 32)
  let t := val (nt % 32)
  match p / 0x400000 with
  | 0 => .stpOff t u n i
  | 1 => .ldpOff t u n i
  | 2 => .stpPre t u n i
  | _ => .ldpPost t u n i

private def systemOp (op p : Nat) : A64Instr :=
  match op with
  | 0 =>
    let i := p % 0x200000 / 32
    if p / 0x200000 = 0 then .svc i else .brk i
  | 1 =>
    if p / 4096 = 0x032 then
      if p % 4096 = 0x01f then .nop else .yield
    else if p % 4096 % 256 = 0xdf then .isb
    else .dmb (barrier (p % 4096 / 256))
  | _ =>
    let n := gp (p % 0x200000 % 65536 % 1024 / 32)
    match p / 0x200000 with
    | 0 => .br n
    | 1 => .blr n
    | _ => .ret n

private def control (top q : Nat) : A64Instr :=
  let sf := top / 4
  let op := q / 0x1000000
  let p := q % 0x1000000
  let i := signed 262144 (p / 32)
  match top % 4 with
  | 0 => if sf = 0 then .b (signed 33554432 q) else .bl (signed 33554432 q)
  | 1 =>
    let t := val (p % 32)
    if op = 0 then .cbz (width sf) t i else .cbnz (width sf) t i
  | _ => if sf = 0 then .bCond (cond (p % 32)) i else systemOp op p

private def candidate (word : Nat) : A64Instr :=
  let h := word / 0x4000000
  let top := h / 8
  let group := h % 8
  let q := word % 0x4000000
  if group = 5 then control top q
  else
    let op := q / 0x1000000 + 4 * group
    let p := q % 0x1000000
    match op with
    | 0x08 | 0x09 => if top % 2 = 0 then exclusive top p else pairMem p
    | 0x10 | 0x11 | 0x12 | 0x13 => immediate op top p
    | 0x18 | 0x19 => memory op top p
    | _ => register op top p

end A64

def decodeWord (word : Nat) : Option A64Instr :=
  let i := candidate word
  match encodeWord i with
  | .ok w => if w = word then some i else none
  | .error _ => none

namespace A64

private theorem hw_lt {n : Nat} {w : A64Width} (a : n < halfwords w) : n < 4 :=
  Nat.lt_of_lt_of_le a (by cases w <;> decide)

private theorem imm_lt {n : Nat} {w : A64Width} (a : n < bits w) : n < 64 :=
  Nat.lt_of_lt_of_le a (by cases w <;> decide)

private theorem gp_lt (r : A64Reg) : r.encoding < 32 := Nat.lt_succ_of_lt r.encoding_lt
private theorem cond_lt (c : A64Cond) : c.encoding < 32 :=
  Nat.lt_of_lt_of_le c.encoding_lt (by decide)

private theorem sh_lt (b : Bool) : b.toNat < 4 :=
  Nat.lt_of_lt_of_le b.toNat_lt (by decide)
private theorem sf_lt (w : A64Width) : w.sf < 4 :=
  Nat.lt_of_lt_of_le w.sf_lt (by decide)

private theorem unscaled_lt (n : A64BaseReg) : n.encoding < 128 :=
  Nat.lt_of_lt_of_le n.encoding_lt (by decide)

private theorem div_bound {a b k : Nat} (h : a < b * k) : a / b < k := by
  apply Nat.lt_of_not_ge
  intro ge
  exact Nat.not_le_of_lt h (Nat.le_trans (Nat.mul_le_mul_left b ge) (Nat.mul_div_le a b))

-- Each pack requires its low operand to fit the radix. Reuse the same
-- bounds for the whole word and for every quotient/remainder cancellation.
local macro "fieldBound" : tactic => `(tactic|
  (repeat' first
    | assumption
    | apply pack_lt
    | exact A64ValReg.encoding_lt _
    | exact A64BaseReg.encoding_lt _
    | exact A64Width.sf_lt _
    | exact A64MemSize.encoding_lt _
    | exact A64Cond.encoding_lt _
    | exact DmbOpt.encoding_lt _
    | exact Bool.toNat_lt _
    | exact unscaled_lt _
    | exact sh_lt _
    | exact sf_lt _
    | exact gp_lt _
    | exact cond_lt _
    | exact hw_lt ‹_›
    | exact imm_lt ‹_›
    | apply signedBits_lt
    | apply Nat.mod_lt
    | apply div_bound
    | decide))

local macro "invertFields" : tactic => `(tactic|
  simp +decide (disch := fieldBound) only [candidate, control, immediate, register, memory, pairMem,
    exclusive, systemOp, header, sfOp, sizeOp, regs, pack_div, pack_mod,
    Nat.reduceDiv, Nat.reduceMod, Nat.reduceAdd, Nat.reduceMul, Nat.mod_add_div,
    ↓reduceIte, signed_signedBits, flag_bit, val, base, width, size, gp, cond, barrier,
    A64Width.ofEncoding_sf, A64BaseReg.ofEncoding_encoding, A64ValReg.ofEncoding_encoding,
    A64Reg.ofEncoding_encoding, A64Cond.ofEncoding_encoding, A64MemSize.ofEncoding_encoding,
    DmbOpt.ofEncoding_encoding, Option.getD_some])

private def Inverts (i : A64Instr) : Prop :=
  ∀ {x : Nat}, encodeWord i = .ok x → x < 4294967296 ∧ candidate x = i

local macro "invertOp" : tactic => `(tactic|
  (intro x h
   simp only [encodeWord, aluImm, move, address, regOp, aluReg, bitfield,
     uoff, unscaled, pair, branch, condBranch, exception] at h
   try
     split at h <;> try contradiction
     rename_i a
     try
       have lo := And.left a
       have hi := And.right a
   cases h
   constructor
   · try simp only [header, sfOp, sizeOp, regs]
     fieldBound
   · invertFields))

-- Check each layout separately to keep elaboration costs local to one opcode.
section
variable {w : A64Width} {n q : A64BaseReg} {d t m a : A64ValReg} {g h k : A64Reg}
  {i j : Nat} {z : Int} {o : DmbOpt} {b : Bool} {s : A64MemSize} {c : A64Cond}

private theorem inv_addImm : Inverts (.addImm w n q i b) := by invertOp
private theorem inv_subImm : Inverts (.subImm w n q i b) := by invertOp
private theorem inv_addsImm : Inverts (.addsImm w d n i b) := by invertOp
private theorem inv_subsImm : Inverts (.subsImm w d n i b) := by invertOp
private theorem inv_movz : Inverts (.movz w d i j) := by invertOp
private theorem inv_movk : Inverts (.movk w d i j) := by invertOp
private theorem inv_movn : Inverts (.movn w d i j) := by invertOp
private theorem inv_adr : Inverts (.adr d z) := by invertOp
private theorem inv_adrp : Inverts (.adrp d z) := by invertOp
private theorem inv_addReg : Inverts (.addReg w d t m) := by invertOp
private theorem inv_subReg : Inverts (.subReg w d t m) := by invertOp
private theorem inv_addsReg : Inverts (.addsReg w d t m) := by invertOp
private theorem inv_subsReg : Inverts (.subsReg w d t m) := by invertOp
private theorem inv_andReg : Inverts (.andReg w d t m) := by invertOp
private theorem inv_andsReg : Inverts (.andsReg w d t m) := by invertOp
private theorem inv_orrReg : Inverts (.orrReg w d t m) := by invertOp
private theorem inv_eorReg : Inverts (.eorReg w d t m) := by invertOp
private theorem inv_ornReg : Inverts (.ornReg w d t m) := by invertOp
private theorem inv_lslv : Inverts (.lslv w d t m) := by invertOp
private theorem inv_lsrv : Inverts (.lsrv w d t m) := by invertOp
private theorem inv_asrv : Inverts (.asrv w d t m) := by invertOp
private theorem inv_rorv : Inverts (.rorv w d t m) := by invertOp
private theorem inv_udiv : Inverts (.udiv w d t m) := by invertOp
private theorem inv_sdiv : Inverts (.sdiv w d t m) := by invertOp
private theorem inv_clz : Inverts (.clz b g h) := by invertOp
private theorem inv_rbit : Inverts (.rbit b g h) := by invertOp
private theorem inv_rev : Inverts (.rev b g h) := by cases b <;> invertOp
private theorem inv_rev16 : Inverts (.rev16 b g h) := by invertOp
private theorem inv_umulh : Inverts (.umulh g h k) := by invertOp
private theorem inv_smulh : Inverts (.smulh g h k) := by invertOp
private theorem inv_madd : Inverts (.madd w d t m a) := by invertOp
private theorem inv_msub : Inverts (.msub w d t m a) := by invertOp
private theorem inv_sbfm : Inverts (.sbfm w d t i j) := by invertOp
private theorem inv_ubfm : Inverts (.ubfm w d t i j) := by invertOp
private theorem inv_csel : Inverts (.csel w c d t m) := by invertOp
private theorem inv_csinc : Inverts (.csinc w c d t m) := by invertOp
private theorem inv_addExtSp : Inverts (.addExtSp n q d) := by invertOp
private theorem inv_ldrUoff : Inverts (.ldrUoff s d n i) := by invertOp
private theorem inv_strUoff : Inverts (.strUoff s d n i) := by invertOp
private theorem inv_ldrswUoff : Inverts (.ldrswUoff d n i) := by invertOp
private theorem inv_ldur : Inverts (.ldur s d n z) := by invertOp
private theorem inv_stur : Inverts (.stur s d n z) := by invertOp
private theorem inv_ldrReg : Inverts (.ldrReg s d n t) := by invertOp
private theorem inv_strReg : Inverts (.strReg s d n t) := by invertOp
private theorem inv_stpOff : Inverts (.stpOff d t n z) := by invertOp
private theorem inv_ldpOff : Inverts (.ldpOff d t n z) := by invertOp
private theorem inv_stpPre : Inverts (.stpPre d t n z) := by invertOp
private theorem inv_ldpPost : Inverts (.ldpPost d t n z) := by invertOp
private theorem inv_b : Inverts (.b z) := by invertOp
private theorem inv_bl : Inverts (.bl z) := by invertOp
private theorem inv_bCond : Inverts (.bCond c z) := by invertOp
private theorem inv_cbz : Inverts (.cbz w d z) := by invertOp
private theorem inv_cbnz : Inverts (.cbnz w d z) := by invertOp
private theorem inv_br : Inverts (.br g) := by invertOp
private theorem inv_blr : Inverts (.blr g) := by invertOp
private theorem inv_ret : Inverts (.ret g) := by invertOp
private theorem inv_ldar : Inverts (.ldar s d n) := by invertOp
private theorem inv_stlr : Inverts (.stlr s d n) := by invertOp
private theorem inv_ldxr : Inverts (.ldxr s b d n) := by invertOp
private theorem inv_stxr : Inverts (.stxr s b d t n) := by invertOp
private theorem inv_ldxp : Inverts (.ldxp b d t n) := by invertOp
private theorem inv_stxp : Inverts (.stxp b d t m n) := by invertOp
private theorem inv_dmb : Inverts (.dmb o) := by invertOp
private theorem inv_isb : Inverts (.isb) := by invertOp
private theorem inv_yield : Inverts (.yield) := by invertOp
private theorem inv_nop : Inverts (.nop) := by invertOp
private theorem inv_svc : Inverts (.svc i) := by invertOp
private theorem inv_brk : Inverts (.brk i) := by invertOp
end

private theorem inverse (i : A64Instr) : Inverts i := by
  cases i with
  | addImm => exact inv_addImm
  | subImm => exact inv_subImm
  | addsImm => exact inv_addsImm
  | subsImm => exact inv_subsImm
  | movz => exact inv_movz
  | movk => exact inv_movk
  | movn => exact inv_movn
  | adr => exact inv_adr
  | adrp => exact inv_adrp
  | addReg => exact inv_addReg
  | subReg => exact inv_subReg
  | addsReg => exact inv_addsReg
  | subsReg => exact inv_subsReg
  | andReg => exact inv_andReg
  | andsReg => exact inv_andsReg
  | orrReg => exact inv_orrReg
  | eorReg => exact inv_eorReg
  | ornReg => exact inv_ornReg
  | lslv => exact inv_lslv
  | lsrv => exact inv_lsrv
  | asrv => exact inv_asrv
  | rorv => exact inv_rorv
  | udiv => exact inv_udiv
  | sdiv => exact inv_sdiv
  | clz => exact inv_clz
  | rbit => exact inv_rbit
  | rev => exact inv_rev
  | rev16 => exact inv_rev16
  | umulh => exact inv_umulh
  | smulh => exact inv_smulh
  | madd => exact inv_madd
  | msub => exact inv_msub
  | sbfm => exact inv_sbfm
  | ubfm => exact inv_ubfm
  | csel => exact inv_csel
  | csinc => exact inv_csinc
  | addExtSp => exact inv_addExtSp
  | ldrUoff => exact inv_ldrUoff
  | strUoff => exact inv_strUoff
  | ldrswUoff => exact inv_ldrswUoff
  | ldur => exact inv_ldur
  | stur => exact inv_stur
  | ldrReg => exact inv_ldrReg
  | strReg => exact inv_strReg
  | stpOff => exact inv_stpOff
  | ldpOff => exact inv_ldpOff
  | stpPre => exact inv_stpPre
  | ldpPost => exact inv_ldpPost
  | b => exact inv_b
  | bl => exact inv_bl
  | bCond => exact inv_bCond
  | cbz => exact inv_cbz
  | cbnz => exact inv_cbnz
  | br => exact inv_br
  | blr => exact inv_blr
  | ret => exact inv_ret
  | ldar => exact inv_ldar
  | stlr => exact inv_stlr
  | ldxr => exact inv_ldxr
  | stxr => exact inv_stxr
  | ldxp => exact inv_ldxp
  | stxp => exact inv_stxp
  | dmb => exact inv_dmb
  | isb => exact inv_isb
  | yield => exact inv_yield
  | nop => exact inv_nop
  | svc => exact inv_svc
  | brk => exact inv_brk

end A64

theorem encodeWord_lt {i : A64Instr} {w : Nat} (h : encodeWord i = .ok w) :
    w < 4294967296 := (inverse i h).1

theorem decodeWord_encodeWord {i : A64Instr} {w : Nat} (h : encodeWord i = .ok w) :
    decodeWord w = some i := by
  simp only [decodeWord, (inverse i h).2, h, ↓reduceIte]

/-- Accepted words contain no ignored bits, including in reserved fields. -/
theorem encodeWord_decodeWord {i : A64Instr} {w : Nat} (h : decodeWord w = some i) :
    encodeWord i = .ok w := by
  simp only [decodeWord] at h
  split at h
  · rename_i v hv
    split at h
    · cases h
      rw [hv, ‹v = w›]
    · contradiction
  · contradiction

def decodeBytes (bs : List UInt8) : Option A64Instr :=
  if bs.length = 4 then decodeWord (decodeBytesNat bs) else none

private def consume : List UInt8 → List A64Instr → Option (List A64Instr)
  | [], rev => some rev.reverse
  | a :: b :: c :: d :: rest, rev =>
    match decodeWord (decodeBytesNat [a,b,c,d]) with
    | none => none
    | some i => consume rest (i :: rev)
  | _, _ => none

def decodeStream (bs : List UInt8) : Option (List A64Instr) := consume bs []

private theorem bytes_word {i : A64Instr} {w : Nat} (h : encodeWord i = .ok w) :
    decodeWord (decodeBytesNat (encodeBytesNat 4 w)) = some i := by
  rw [decodeBytesNat_encodeBytesNat, Nat.mod_eq_of_lt (show w < 256 ^ 4 from encodeWord_lt h)]
  exact decodeWord_encodeWord h

theorem decodeAArch64_encodeAArch64 {i : A64Instr} {bs : List UInt8}
    (h : A64.encodeInstr i = .ok bs) : decodeBytes bs = some i := by
  unfold A64.encodeInstr at h
  split at h
  · contradiction
  · rename_i w hw
    cases h
    rw [decodeBytes, encodeBytesNat_length, ite_eq_left rfl]
    exact bytes_word hw

private theorem consume_word {i : A64Instr} {w : Nat} (h : encodeWord i = .ok w)
    (tail : List UInt8) (acc : List A64Instr) :
    consume (encodeBytesNat 4 w ++ tail) acc = consume tail (i :: acc) := by
  have hw := bytes_word h
  simp only [encodeBytesNat, List.cons_append, List.nil_append] at hw ⊢
  rw [consume, hw]

/-- The two reverse accumulators represent the same prefix at every step. -/
private theorem consume_emit {is : List A64Instr} {bs rev : List UInt8} {acc : List A64Instr}
    (prefixOK : ∀ tail, consume (rev.reverse ++ tail) [] = consume tail acc)
    (h : emit is rev = .ok bs) : decodeStream bs = some (acc.reverse ++ is) := by
  induction is generalizing rev acc with
  | nil =>
    rw [emit] at h
    cases h
    have e := prefixOK []
    rw [List.append_nil, consume] at e
    rw [List.append_nil]
    exact e
  | cons i rest ih =>
    rw [emit, A64.encodeInstr] at h
    cases hw : encodeWord i with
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

theorem decodeStream_encodeWords {is : List A64Instr} {bs : List UInt8}
    (h : encodeWords is = .ok bs) : decodeStream bs = some is :=
  consume_emit (rev := []) (acc := []) (fun _ => rfl) h

theorem decodeChunkA64_encodeItems {items : List A64Item} {c : A64Chunk}
    (h : encodeItems items = .ok c) :
    decodeStream c.bytes = some (items.map A64Item.placeholder) := by
  unfold encodeItems at h
  split at h
  · contradiction
  · rename_i bs hb
    cases h
    exact decodeStream_encodeWords hb

end LambekBackend
