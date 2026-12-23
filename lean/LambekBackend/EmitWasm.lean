import LambekSpec.ConcMachine

/-! Direct Wasm32 encoding. The value stack realizes the simultaneous substitution
on an edge. Capability and position witnesses have no runtime representation. -/
namespace LambekBackend
open LambekSpec LambekSpec.Verify

namespace Wasm
private abbrev Bytes := ByteArray
private abbrev Result := Except String

private def byte (b : UInt8) := ByteArray.empty.push b

-- The two sign cases use the same seven-bit decomposition. For negative
-- constants n is the magnitude of the one's complement of the bit pattern.
private def leb (neg : Bool) (limit : Nat) (out : Bytes) : Nat → Nat → Bytes
  | 0, _ => out
  | k+1, n =>
    let b := if neg then 127 - n%128 else n%128
    if n < limit then out.push (UInt8.ofNat b)
    else leb neg limit (out.push (UInt8.ofNat (128+b))) k (n/128)

private def putU (out : Bytes) (n : Nat) := leb false 128 out 5 n
private def u (n : Nat) := putU .empty n

private def putRange (out : Bytes) (first : Nat) : Nat → Bytes
  | 0 => out
  | n+1 => putRange (putU out first) (first+1) n

private def signed (out : Bytes) (bits n : Nat) :=
  let v := n % 2^bits
  if v < 2^(bits-1) then leb false 64 out 10 v
  else leb true 64 out 10 (2^bits - 1 - v)

private def sized (out xs : Bytes) := putU out xs.size ++ xs
private def vec (xs : List Bytes) := xs.foldl ByteArray.append (u xs.length)
private def wasmSection (out : Bytes) (id : UInt8) (bs : Bytes) := sized (out.push id) bs
private def name (s : String) := sized .empty s.toUTF8
private def c32 (n : Nat) := signed (byte 0x41) 32 n
private def c64 (n : Nat) := signed (byte 0x42) 64 n
private def getL (i : Nat) := putU (byte 0x20) i
private def setL (i : Nat) := putU (byte 0x21) i
private def tee (i : Nat) := putU (byte 0x22) i
private def call (i : Nat) := putU (byte 0x10) i
private def nonzero : Bytes := ByteArray.mk #[0x50,0x45]
private def choose (test yes no : Bytes) := yes ++ no ++ test ++ byte 0x1b
private def mask (bits : Nat) : Bytes :=
  if bits == 64 then ByteArray.empty else c64 (2^bits-1) ++ byte 0x83
private def sext : IntWidth → Bytes
  | .u8 => byte 0xc2 | .u16 => byte 0xc3 | .u32 => byte 0xc4 | .u64 => ByteArray.empty

-- All accesses declare alignment one, including naturally aligned fields.
private def load (size : Nat) (off := 0) : Bytes :=
  let op : UInt8 := match size with
    | 1 => 0x31 | 2 => 0x33 | 4 => 0x35 | _ => 0x29
  putU ((byte op).push 0) off

private def store (size : Nat) (off := 0) : Bytes :=
  let op : UInt8 := match size with
    | 1 => 0x3c | 2 => 0x3d | 4 => 0x3e | _ => 0x37
  putU ((byte op).push 0) off

private def funcType (ins outs : Bytes) := sized (sized (byte 0x60) ins) outs
private def wordsType (args results : Nat) :=
  funcType ⟨Array.replicate args 0x7e⟩ ⟨Array.replicate results 0x7e⟩

private def body (out : Bytes) (locals : Nat) (code : Bytes) :=
  let decl := if locals == 0 then byte 0 else (putU (byte 1) locals).push 0x7e
  (putU out (decl.size + code.size + 1) ++ decl ++ code).push 0x0b

/-! WASI Preview 1. Offsets 0..15 hold one iovec and its count or clock
result. Offsets 32..63 are the unsigned decimal conversion buffer. -/
private def imports : List (String × Bytes) :=
  [("fd_read",funcType ⟨#[0x7f,0x7f,0x7f,0x7f]⟩ (byte 0x7f)),
   ("fd_write",funcType ⟨#[0x7f,0x7f,0x7f,0x7f]⟩ (byte 0x7f)),
   ("clock_time_get",funcType ⟨#[0x7f,0x7e,0x7f]⟩ (byte 0x7f)),
   ("proc_exit",funcType (byte 0x7f) .empty)]

private def fd (index : Nat) : Bytes :=
  c32 0 ++ getL 1 ++ store 4 ++ c32 4 ++ getL 2 ++ store 4 ++
  getL 0 ++ byte 0xa7 ++ c32 0 ++ c32 1 ++ c32 8 ++ call index ++
  ByteArray.mk #[0x04,0x7e] ++ c64 (2^64-1) ++ byte 0x05 ++ c32 8 ++ load 4 ++ byte 0x0b

private def nanoClock : Bytes :=
  c32 1 ++ c64 1 ++ c32 8 ++ call 2 ++ ByteArray.mk #[0x04,0x7e] ++ c64 0 ++
  byte 0x05 ++ c32 8 ++ load 8 ++ byte 0x0b

-- Helpers follow all function imports, in declaration order.
private inductive Helper where
  | read | write | clock | emit | alloc | mulHi | free | hasFeat
  | sizeClass | insertFree | unlinkFree | findFree

private def helper (base : Nat) (k : Helper) := base + k.ctorIdx

private def decimal (base : Nat) : Bytes :=
  c32 63 ++ c64 10 ++ store 1 ++ c64 63 ++ setL 1 ++
  ByteArray.mk #[0x03,0x40] ++ getL 1 ++ c64 1 ++ byte 0x7d ++ tee 1 ++ byte 0xa7 ++
  getL 0 ++ c64 10 ++ byte 0x82 ++ c64 48 ++ byte 0x7c ++ store 1 ++
  getL 0 ++ c64 10 ++ byte 0x80 ++ tee 0 ++ nonzero ++ ByteArray.mk #[0x0d,0,0x0b] ++
  -- Resume after short writes. A nonpositive count terminates the emission.
  ByteArray.mk #[0x03,0x40] ++ c64 1 ++ getL 1 ++ c64 64 ++ getL 1 ++ byte 0x7d ++ call (helper base .write) ++
  tee 2 ++ c64 0 ++ ByteArray.mk #[0x57,0x0d,1] ++ getL 1 ++ getL 2 ++ byte 0x7c ++ tee 1 ++
  c64 64 ++ ByteArray.mk #[0x54,0x0d,0,0x0b]

private def failAlloc : Bytes := ByteArray.mk #[0x04,0x40] ++ c64 0 ++ ByteArray.mk #[0x0f,0x0b]

/-! Boundary tags. The linear cell owns only the payload. Its base is saved
eight bytes below the aligned pointer. Blocks are multiples of 16, at least
48 bytes, and never adjacent when free. Only free blocks have footers.
Globals 0, 2 and 3 hold hp, the initial hp and the nonempty class mask. -/
private def hpWord : Bytes := ByteArray.mk #[0x23,0]
private def freeMask : Bytes := ByteArray.mk #[0x23,3]
private def blockSize : Bytes := c64 (2^64-16) ++ byte 0x83
private def plus (x y : Bytes) := x ++ y ++ byte 0x7c
private def minus (x y : Bytes) := x ++ y ++ byte 0x7d
private def read64 (addr : Bytes) (off := 0) := addr ++ byte 0xa7 ++ load 8 off
private def write64 (addr val : Bytes) (off := 0) := addr ++ byte 0xa7 ++ val ++ store 8 off
private def headAddr (idx : Bytes) := plus (c64 64) (idx ++ c64 3 ++ byte 0x86)
private def classBit (idx : Bytes) := c64 1 ++ idx ++ byte 0x86

-- Floor classes: exact 16-byte steps from 32 to 112 (32 is unused),
-- four bins per octave for exponents 7..10, then two for 11..31.
-- The leading bit is included in the shifted value, hence the bias.
private def sizeClass : Bytes :=
  let sz := getL 0
  let e := getL 1
  let bins := fun (bits first start : Nat) =>
    minus e (c64 first) ++ c64 bits ++ byte 0x86 ++
    sz ++ minus e (c64 bits) ++ ByteArray.mk #[0x88,0x7c] ++ c64 (start - 2^bits) ++ byte 0x7c
  sz ++ c64 128 ++ ByteArray.mk #[0x54,0x04,0x7e] ++
    minus (sz ++ c64 4 ++ byte 0x88) (c64 2) ++ byte 0x05 ++
    minus (c64 63) (sz ++ byte 0x79) ++ tee 1 ++ c64 11 ++ ByteArray.mk #[0x54,0x04,0x7e] ++
      bins 2 7 6 ++ byte 0x05 ++ bins 1 11 22 ++ ByteArray.mk #[0x0b,0x0b]

-- Both a split tail and a maximal coalesced hole have a live successor.
private def insertFree (rt : Nat) : Bytes :=
  let base := getL 0
  let sz := getL 1
  let idx := getL 2
  let old := getL 3
  let after := plus base sz
  write64 base sz ++ write64 (minus after (c64 8)) sz ++
  write64 after (read64 after ++ c64 2 ++ byte 0x84) ++
  sz ++ call (helper rt .sizeClass) ++ setL 2 ++
  read64 (headAddr idx) ++ setL 3 ++
  write64 base (c64 0) 8 ++ write64 base old 16 ++
  old ++ nonzero ++ ByteArray.mk #[0x04,0x40] ++ write64 old base 8 ++ byte 0x0b ++
  write64 (headAddr idx) base ++ freeMask ++ classBit idx ++ ByteArray.mk #[0x84,0x24,3]

private def unlinkFree (rt : Nat) : Bytes :=
  let base := getL 0
  let prev := getL 1
  let next := getL 2
  let idx := getL 3
  read64 base 8 ++ setL 1 ++ read64 base 16 ++ setL 2 ++
  prev ++ nonzero ++ ByteArray.mk #[0x04,0x40] ++ write64 prev next 16 ++ byte 0x05 ++
    read64 base ++ call (helper rt .sizeClass) ++ setL 3 ++
    write64 (headAddr idx) next ++
    next ++ ByteArray.mk #[0x50,0x04,0x40] ++ freeMask ++ classBit idx ++ ByteArray.mk #[0x85,0x24,3,0x0b,0x0b] ++
  next ++ nonzero ++ ByteArray.mk #[0x04,0x40] ++ write64 next prev 8 ++ byte 0x0b

-- Only the floor head needs a size check. Strictly higher classes fit
-- unconditionally. Shifting ...1110 by 63 yields zero even in Wasm.
private def findFree (rt : Nat) : Bytes :=
  let idx := getL 1
  let head := getL 2
  getL 0 ++ call (helper rt .sizeClass) ++ setL 1 ++
  read64 (headAddr idx) ++ tee 2 ++ nonzero ++ ByteArray.mk #[0x04,0x40] ++
    read64 head ++ getL 0 ++ ByteArray.mk #[0x5a,0x04,0x40] ++ head ++ ByteArray.mk #[0x0f,0x0b,0x0b] ++
  freeMask ++ c64 (2^64-2) ++ idx ++ ByteArray.mk #[0x86,0x83] ++ tee 2 ++ ByteArray.mk #[0x50,0x04,0x7e] ++
    c64 0 ++ byte 0x05 ++ read64 (headAddr (getL 2 ++ byte 0x7a)) ++ byte 0x0b

-- Allocation locals: size, alignment, need, base, end/available, pages/remainder.
-- All interval arithmetic precedes i32.wrap. Failure never advances hp.
private def bumpHeap : Bytes :=
  hpWord ++ tee 3 ++ getL 2 ++ byte 0x7c ++ tee 4 ++ c64 (2^32-1) ++ byte 0x56 ++ failAlloc ++
  plus (getL 4) (c64 65535) ++ c64 16 ++ byte 0x88 ++ tee 5 ++
  ByteArray.mk #[0x3f,0,0xad,0x56,0x04,0x40] ++
    getL 5 ++ ByteArray.mk #[0xa7,0x3f,0,0x6b,0x40,0] ++ c32 (2^32-1) ++ byte 0x46 ++ failAlloc ++
  byte 0x0b ++ getL 4 ++ ByteArray.mk #[0x24,0]

private def reuseBlock (rt : Nat) : Bytes :=
  let need := getL 2
  let base := getL 3
  let after := plus base (getL 4)
  base ++ call (helper rt .unlinkFree) ++
  read64 base ++ tee 4 ++ need ++ byte 0x7d ++ tee 5 ++ c64 48 ++ ByteArray.mk #[0x5a,0x04,0x40] ++
    plus base need ++ getL 5 ++ call (helper rt .insertFree) ++ byte 0x05 ++
    -- Absorb a short tail. No listed hole ever ends at hp.
    write64 after (read64 after ++ c64 (2^64-3) ++ byte 0x83) ++ getL 4 ++ setL 2 ++ byte 0x0b

private def allocate (rt : Nat) : Bytes :=
  let limit := c64 (2^32-1)
  let size := getL 0
  let align := getL 1
  let need := getL 2
  let base := getL 3
  size ++ limit ++ byte 0x56 ++ align ++ limit ++ ByteArray.mk #[0x56,0x72] ++
  align ++ ByteArray.mk #[0x50,0x72] ++ align ++ minus align (c64 1) ++ byte 0x83 ++
  nonzero ++ byte 0x72 ++ failAlloc ++
  choose (align ++ c64 16 ++ byte 0x54) (c64 16) align ++ setL 1 ++
  choose (size ++ c64 32 ++ byte 0x54) (c64 32) size ++ align ++ byte 0x7c ++
  c64 15 ++ byte 0x7c ++ blockSize ++ tee 2 ++ limit ++ byte 0x56 ++ failAlloc ++
  need ++ call (helper rt .findFree) ++ tee 3 ++ ByteArray.mk #[0x50,0x04,0x40] ++
    bumpHeap ++ byte 0x05 ++ reuseBlock rt ++ byte 0x0b ++
  write64 base (need ++ c64 1 ++ byte 0x84) ++
  -- alignUp(base + 16, align) fits in the reserved alignment slack.
  plus (plus base (c64 15)) align ++ minus (c64 0) align ++ byte 0x83 ++ setL 0 ++
  write64 (minus (getL 0) (c64 8)) base ++ getL 0

private def freeCell (rt : Nat) : Bytes :=
  let base := getL 2
  let sz := getL 3
  let neighbor := getL 4
  let hdr := getL 5
  let unlink := call (helper rt .unlinkFree)
  getL 0 ++ ByteArray.mk #[0x50,0x04,0x40,0x0f,0x0b] ++
  read64 (minus (getL 0) (c64 8)) ++ setL 2 ++
  read64 base ++ tee 5 ++ blockSize ++ setL 3 ++
  -- A previous footer is valid exactly when PREV_FREE is set.
  base ++ ByteArray.mk #[0x23,2,0x56] ++ hdr ++ c64 2 ++ byte 0x83 ++ nonzero ++ ByteArray.mk #[0x71,0x04,0x40] ++
    read64 (minus base (c64 8)) ++ setL 4 ++
    minus base neighbor ++ tee 2 ++ unlink ++ plus sz neighbor ++ setL 3 ++ byte 0x0b ++
  plus base sz ++ tee 4 ++ hpWord ++ ByteArray.mk #[0x54,0x04,0x40] ++
    read64 neighbor ++ tee 5 ++ c64 1 ++ ByteArray.mk #[0x83,0x50,0x04,0x40] ++
      neighbor ++ unlink ++ plus sz (hdr ++ blockSize) ++ setL 3 ++ ByteArray.mk #[0x0b,0x0b] ++
  plus base sz ++ hpWord ++ ByteArray.mk #[0x51,0x04,0x40] ++ base ++ ByteArray.mk #[0x24,0,0x0f,0x0b] ++
  base ++ sz ++ call (helper rt .insertFree)

-- Karatsuba in base B = 2^32. With z0 = a₀b₀ and z2 = a₁b₁ the
-- cross term is z0 + z2 + D, where D = (a₁-a₀)(b₀-b₁). The magnitude
-- of D fits in 64 bits. Recover its 65th (sign) bit from the factors.
private def highProduct : Bytes :=
  let lo := fun i => getL i ++ mask 32
  let hi := fun i => getL i ++ c64 32 ++ byte 0x88
  let negative := getL 4 ++ getL 5 ++ byte 0x85 ++ c64 0 ++ byte 0x53 ++ getL 6 ++ nonzero ++ byte 0x71
  lo 0 ++ lo 1 ++ byte 0x7e ++ setL 2 ++ hi 0 ++ hi 1 ++ byte 0x7e ++ setL 3 ++
  hi 0 ++ lo 0 ++ byte 0x7d ++ tee 4 ++ lo 1 ++ hi 1 ++ byte 0x7d ++ tee 5 ++ byte 0x7e ++ setL 6 ++
  -- Carry out of limb one, then the upper limbs of the cross term.
  hi 2 ++ lo 2 ++ byte 0x7c ++ lo 3 ++ byte 0x7c ++ lo 6 ++ byte 0x7c ++ c64 32 ++ byte 0x88 ++
  hi 2 ++ byte 0x7c ++ hi 3 ++ byte 0x7c ++ hi 6 ++ byte 0x7c ++
  negative ++ byte 0xad ++ c64 32 ++ ByteArray.mk #[0x86,0x7d] ++ getL 3 ++ byte 0x7c

private def runtime (base : Nat) : List (Bytes × Bytes) :=
  [(wordsType 3 1, body .empty 0 (fd 0)), (wordsType 3 1, body .empty 0 (fd 1)),
   (wordsType 0 1, body .empty 0 nanoClock), (wordsType 1 0, body .empty 2 (decimal base)),
   (wordsType 2 1, body .empty 4 (allocate base)), (wordsType 2 1, body .empty 5 highProduct),
   (wordsType 2 0, body .empty 4 (freeCell base)), (wordsType 1 1, body .empty 0 (c64 0)),
   (wordsType 1 1, body .empty 1 sizeClass), (wordsType 2 0, body .empty 2 (insertFree base)),
   (wordsType 1 0, body .empty 3 (unlinkFree base)), (wordsType 1 1, body .empty 2 (findFree base))]

private def mulHigh (base : Nat) (sign : Bool) (w : IntWidth) (x y : Bytes) : Bytes :=
  if w != .u64 then
    let ext := if sign then sext w else ByteArray.empty
    x ++ ext ++ y ++ ext ++ byte 0x7e ++ c64 w.bitWidth ++ byte 0x88 ++ mask w.bitWidth
  else
    let high := x ++ y ++ call (helper base .mulHi)
    let correction := fun a b => a ++ c64 63 ++ byte 0x87 ++ b ++ ByteArray.mk #[0x83,0x7d]
    if sign then high ++ correction x y ++ correction y x else high

private def unary (op : UnOp) (x : Bytes) : Bytes :=
  match op with
  | .trunc w => x ++ mask w.bitWidth
  | .sext w => x ++ sext w
  | .bnot w => x ++ c64 (2^w.bitWidth-1) ++ byte 0x85
  | .clz w => x ++ byte 0x79 ++ (if w == .u64 then ByteArray.empty else c64 (64-w.bitWidth) ++ byte 0x7d)
  | .ctz w => x ++ (if w == .u64 then ByteArray.empty else c64 (2^w.bitWidth) ++ byte 0x84) ++ byte 0x7a
  | .popcnt _ => x ++ byte 0x7b
  | .bswap w =>
    (List.range w.byteWidth).foldl (fun acc i =>
      acc ++ c64 8 ++ byte 0x86 ++ x ++ c64 (8*i) ++ byte 0x88 ++ mask 8 ++ byte 0x84) (c64 0)

private def alu (base : Nat) (op : AluOp) (w : IntWidth) (x y : Bytes) : Bytes :=
  let n := w.bitWidth
  let k := if n == 64 then y else y ++ c64 (n-1) ++ byte 0x83
  let bin := fun (b : UInt8) => x ++ y ++ byte b
  match op with
  | .add => bin 0x7c ++ mask n
  | .sub => bin 0x7d ++ mask n
  | .mul => bin 0x7e ++ mask n
  | .umulhi | .smulhi => mulHigh base (op == .smulhi) w x y
  | .and => bin 0x83
  | .or => bin 0x84
  | .xor => bin 0x85
  | .shl => x ++ k ++ byte 0x86 ++ mask n
  | .shr => x ++ k ++ byte 0x88
  | .sar => x ++ sext w ++ k ++ byte 0x87 ++ mask n
  | .rol | .ror =>
    -- Repeating the small ring across the word makes rotation commute
    -- with projection back to its low lane.
    let copies := if n == 64 then ByteArray.empty else c64 ((2^64-1)/(2^n-1)) ++ byte 0x7e
    x ++ copies ++ y ++ byte (if op == .rol then 0x89 else 0x8a) ++ mask n
  | .eq => bin 0x51 ++ byte 0xad
  | .lt => bin 0x54 ++ byte 0xad
  | .le => bin 0x58 ++ byte 0xad
  | .slt | .sle => x ++ sext w ++ y ++ sext w ++ ByteArray.mk #[if op == .slt then 0x53 else 0x57,0xad]

private def divide (rem sign : Bool) (x y : Bytes) : Bytes :=
  if rem then x ++ y ++ byte (if sign then 0x81 else 0x82)
  else if !sign then x ++ y ++ byte 0x80
  else
    -- Negation in the word ring includes MIN / -1 without trapping.
    y ++ c64 (2^64-1) ++ ByteArray.mk #[0x51,0x04,0x7e] ++ c64 0 ++ x ++ ByteArray.mk #[0x7d,0x05] ++
    x ++ y ++ ByteArray.mk #[0x7f,0x0b]

/-! Dense local layout. Every register occupies a consecutive interval of
i64 locals. A sum slot has the maximum width of its alternatives. -/
private def slots (p : Env) : Nat → {P : Type} → ValTy P → Nat
  | _, _, .bits (.vec s) => s.byteSize / 8
  | fuel+1, _, .packSlot k _ _ j .. =>
    match p.packIndex.get k with
    | none => 1
    | some pd => pd.arms.foldl (fun n a =>
      match a.valTypes[j]? with
      | none => n
      | some v => max n (slots p fuel v)) 1
  | _, _, v => if v.isZeroSlot then 0 else 1

private def arity (p : Env) (ts : List V) :=
  ts.foldl (fun n t => n + slots p p.packs.length t) 0

private structure ModuleCtx where
  env : Env
  funcs : Table Nat
  data : Table Nat
  sigs : Table Nat
  stackLimit : Nat
  helpers : Nat
  externs : Table Nat

private structure Ctx extends ModuleCtx where
  funcId : FuncId
  types : FuncTypes
  offsets : Array Nat
  widths : Array Nat
  certLive : List (FuncId × List Nat × Nat) := []

private def Ctx.base (c : Ctx) (r : Nat) := c.offsets[r]?.getD 0
private def Ctx.count (c : Ctx) (r : Nat) := c.widths[r]?.getD 0
private def Ctx.get (c : Ctx) (r : Nat) := getL (c.base r)
private def Ctx.put (c : Ctx) (r : Nat) := setL (c.base r)
private def Ctx.regs (c : Ctx) (rs : List Nat) :=
  rs.flatMap fun r => List.range' (c.base r) (c.count r)

private def concatMap {α : Type} (xs : List α) (f : α → Bytes) : Bytes :=
  xs.foldl (fun out x => out ++ f x) ByteArray.empty

private def Ctx.push (c : Ctx) (rs : List Nat) := concatMap (c.regs rs) getL
private def Ctx.pop (c : Ctx) (ds : List Nat) := concatMap (c.regs ds).reverse setL
private def move (c : Ctx) (d r : Nat) :=
  if c.count d == 0 then ByteArray.empty else c.get r ++ c.put d

private def copySlots (c : Ctx) (ds rs : List Nat) : Bytes :=
  concatMap ds.zipIdx fun (d,i) =>
    concatMap (List.range (c.count d)) fun j =>
      let src := match rs[i]? with
        | some r => if j < c.count r then getL (c.base r+j) else c64 0
        | none => c64 0
      src ++ setL (c.base d+j)

/-! Portable SIMD. Lane zero is in the low bits of the first word.
No vector operations require Wasm SIMD or temporary linear storage. -/
private def lane (base : Nat) (w : IntWidth) (i : Nat) : Bytes :=
  let bit := i*w.bitWidth
  let shift := if bit%64 == 0 then ByteArray.empty else c64 (bit%64) ++ byte 0x88
  getL (base + bit/64) ++ shift ++ mask w.bitWidth

private def combine (op : UInt8) : List Bytes → Bytes
  | [] => c64 0
  | x::xs => x ++ concatMap xs (fun y => y ++ byte op)

private def packLanes (w : IntWidth) (xs : List Bytes) : Bytes :=
  let n := 64 / w.bitWidth
  concatMap (List.range (xs.length / n)) fun j =>
    combine 0x84 (((xs.drop (j*n)).take n).zipIdx.map fun (x,i) =>
      x ++ mask w.bitWidth ++ (if i == 0 then ByteArray.empty else c64 (i*w.bitWidth) ++ byte 0x86))

private def signedSat (sub : Bool) (w : IntWidth) (x y : Bytes) : Bytes :=
  let sign := 2^(w.bitWidth-1)
  let result := x ++ y ++ byte (if sub then 0x7d else 0x7c)
  -- Overflow iff the result changed sign from x and the effective
  -- summands have equal signs. This test also works for 64-bit lanes.
  let signs := x ++ y ++ byte 0x85 ++ (if sub then ByteArray.empty else c64 sign ++ byte 0x85)
  let overflow := signs ++ x ++ result ++ ByteArray.mk #[0x85,0x83] ++ c64 sign ++ byte 0x83 ++ nonzero
  choose overflow (choose (x ++ c64 sign ++ byte 0x54) (c64 (sign-1)) (c64 sign)) result

private def binLaneCode (base : Nat) (op : SimdBinOp) (w : IntWidth) (x y : Bytes) : Bytes :=
  let lt := x ++ y ++ byte 0x54
  let slt := x ++ sext w ++ y ++ sext w ++ byte 0x53
  let ones := c64 (2^w.bitWidth-1)
  match op with
  | .add | .hadd => x ++ y ++ byte 0x7c
  | .sub => x ++ y ++ byte 0x7d
  | .mul => x ++ y ++ byte 0x7e
  | .and => x ++ y ++ byte 0x83
  | .or => x ++ y ++ byte 0x84
  | .xor => x ++ y ++ byte 0x85
  | .andnot => x ++ ones ++ byte 0x85 ++ y ++ byte 0x83
  | .umin => choose lt x y
  | .umax => choose lt y x
  | .smin => choose slt x y
  | .smax => choose slt y x
  | .eq => choose (x ++ y ++ byte 0x51) ones (c64 0)
  | .lt => choose lt ones (c64 0)
  | .slt => choose slt ones (c64 0)
  | .uaddSat => choose (ones ++ x ++ byte 0x7d ++ y ++ byte 0x54) ones (x ++ y ++ byte 0x7c)
  | .usubSat => choose lt (c64 0) (x ++ y ++ byte 0x7d)
  | .saddSat | .ssubSat => signedSat (op == .ssubSat) w x y
  | .umulhi | .smulhi => mulHigh base (op == .smulhi) w x y

private def narrowLaneCode (w : IntWidth) (sat : Option Bool) (x : Bytes) : Bytes :=
  let bits := w.prevWidth.bitWidth
  match sat with
  | none => x
  | some false =>
    let hi := c64 (2^bits-1)
    choose (x ++ hi ++ byte 0x56) hi x
  | some true =>
    let v := x ++ sext w
    let lo := c64 (2^64-2^(bits-1))
    let hi := c64 (2^(bits-1)-1)
    choose (v ++ lo ++ byte 0x53) lo (choose (v ++ hi ++ byte 0x55) hi v)

private def simd (c : Ctx) (op : SimdOp) (rs : List Nat) : Bytes :=
  -- The verifier requires an ISA token for every wider operation and
  -- every polynomial product. No such token is produced by this target.
  if !(simdFeatures op).isEmpty then byte 0x00 else
  let a := c.base (rs[0]?.getD 0)
  let b := c.base (rs[1]?.getD 0)
  let d := c.base (rs[2]?.getD 0)
  let sh := op.inputShape
  let w := sh.lane
  let n := sh.laneCount
  let ids := List.range n
  let both := fun i => if i < n then lane a w i else lane b w (i-n)
  match op with
  | .bin .hadd _ => packLanes w (ids.map fun i => both (2*i) ++ both (2*i+1) ++ byte 0x7c)
  | .bin k _ => packLanes w (ids.map fun i => binLaneCode c.helpers k w (lane a w i) (lane b w i))
  | .shift k _ =>
    let shift : AluOp := match k with | .shl => .shl | .shr => .shr | .sar => .sar
    packLanes w (ids.map fun i => alu c.helpers shift w (lane a w i) (getL b))
  | .splat _ => packLanes w (List.replicate n (getL a))
  | .extract _ i => lane a w i
  | .insert _ j => packLanes w (ids.map fun i => if i == j then getL b else lane a w i)
  | .hsum _ => combine 0x7c (ids.map (lane a w)) ++ mask w.bitWidth
  | .bitcast .. => c.push rs
  | .permute _ => packLanes .u8 (ids.map fun i =>
    let j := lane b .u8 i
    let word := choose (j ++ c64 8 ++ byte 0x54) (getL a) (getL (a+1))
    choose (j ++ c64 16 ++ byte 0x54) (word ++ j ++ c64 3 ++ ByteArray.mk #[0x86,0x88]) (c64 0))
  | .alignr _ off => packLanes w (ids.map fun i => both (off+i))
  | .clmul .. => byte 0x00
  | .bitmask _ => combine 0x84 (ids.map fun i =>
    lane a w i ++ c64 (w.bitWidth-1) ++ byte 0x88 ++ c64 i ++ byte 0x86)
  | .widen _ _ sign hi => packLanes w.nextWidth ((List.range (n/2)).map fun i =>
    lane a w (if hi then i+n/2 else i) ++ (if sign then sext w else ByteArray.empty))
  | .narrow _ _ sat => packLanes w.prevWidth ((List.range (2*n)).map fun i =>
    narrowLaneCode w sat (both i))
  | .dot4 _ sign => packLanes .u32 ((List.range (n/4)).map fun i =>
    combine 0x7c ((List.range' (4*i) 4).map fun j =>
      lane a .u8 j ++ lane b .u8 j ++ (if sign then sext .u8 else ByteArray.empty) ++ byte 0x7e))
  | .select _ => concatMap (List.range 2) fun i =>
    getL (d+i) ++ getL (a+i) ++ getL (b+i) ++ getL (d+i) ++ ByteArray.mk #[0x85,0x83,0x85]

private def compute (c : Ctx) (op : PureOp) (rs : List Nat) : Result Bytes := do
  match op,rs with
  | .const w v,[] => return c64 (w.trunc64 v).toNat
  | .toWord,[r] | .ptrAddr,[r] => return c.get r
  | .ptrEq,[a,b] => return c.get a ++ c.get b ++ ByteArray.mk #[0x51,0xad]
  | .unop k,[r] => return unary k (c.get r)
  | .alu k,[a,b] =>
    let some (.bits (.int w)) := c.types.valTy a | throw "missing ALU width"
    return alu c.helpers k w (c.get a) (c.get b)
  | .select _,[r,a,b] => return choose (c.get r ++ nonzero) (c.get a) (c.get b)
  | .divNz rem sign,[x,y] => return divide rem sign (c.get x) (c.get y)
  | .simd k _,_ => return simd c k rs
  | _,_ => throw "malformed pure operation"

private def need {α : Type} (x : Option α) (msg : String) : Result α :=
  match x with | some y => .ok y | none => .error msg

private def transfer (c : Ctx) (write : Bool) (r : Nat) (rs : List Nat) : Result Bytes := do
  let some (.ptr t ..) := c.types.valTy r | throw "missing memory type"
  let size := match t with | .bits rep _ => min 8 rep.byteSize | _ => 8
  return concatMap (c.regs rs).zipIdx fun (v,i) =>
    c.get r ++ byte 0xa7 ++ (if write then getL v ++ store size (8*i) else load size (8*i) ++ setL v)

private def afterIndex (c : Ctx) (post n i : Nat) :=
  c.get n ++ c.get i ++ byte 0x7d ++ c64 1 ++ byte 0x7d ++ c.put post

-- The previous sp lives immediately below the aligned payload. The frame
-- can be popped through any equivalent pointer, including a join parameter.
private def pushStack (c : Ctx) (n a len r : Nat) : Bytes :=
  if n ≥ 2^32 || a ≥ 2^32 then byte 0 else
  ByteArray.mk #[0x23,1] ++ c64 (a+7) ++ byte 0x7c ++ c64 (2^64-a) ++ byte 0x83 ++ c.put r ++
  c64 n ++ c.put len ++ c.get r ++ c.get len ++ byte 0x7c ++ c64 c.stackLimit ++
  ByteArray.mk #[0x56,0x04,0x40,0,0x0b] ++ c.get r ++ c64 8 ++ ByteArray.mk #[0x7d,0xa7,0x23,1] ++ store 8 ++
  c.get r ++ c.get len ++ ByteArray.mk #[0x7c,0x24,1]

private def memory (c : Ctx) (op : MemOp) : Result Bytes := do
  match op with
  | .load r _ _ _ _ ds _ | .take r _ _ _ _ _ ds _ => transfer c false r ds
  | .store r _ _ _ _ rs | .put r _ _ _ _ _ rs _ => transfer c true r rs
  | .putTag tid i r .. =>
    let layout ← need (c.env.layouts.get tid) "missing tag layout"
    let (off,n) := discRange .w64 layout.disc i
    if n == 0 then return ByteArray.empty
    return c.get r ++ byte 0xa7 ++ c64 i ++ store n off
  | .mkPack _ _ i _ _ tag ds _ rs .. =>
    let init := match tag with | some d => c64 i ++ c.put d | none => ByteArray.empty
    return init ++ copySlots c ds rs
  | .openPack _ _ _ _ rs _ ds .. => return copySlots c ds rs
  | .splitCut a b _ i n =>
    return move c a i ++ c.get n ++ c.get i ++ byte 0x7d ++ c.put b
  | .splitIdxPos a _ b _ _ i n => return move c a i ++ afterIndex c b n i
  | .lenJoin d i j => return c.get i ++ c.get j ++ byte 0x7c ++ c.put d
  | .lenBytes d stride n => return c.get n ++ c64 stride ++ byte 0x7e ++ c.put d
  | .oneLen d _ => return c64 1 ++ c.put d
  | .zeroLen d .. => return c64 0 ++ c.put d
  | .ptrSplit a b stride r n _ =>
    return move c a r ++ c.get r ++ c.get n ++ c64 stride ++ ByteArray.mk #[0x7e,0x7c] ++ c.put b
  | .ptrJoin d r _ | .mkClosure d _ _ r .. => return move c d r
  | .ptrField d _ tid i j r _ =>
    let layout ← need (c.env.layouts.get tid) "missing field layout"
    let arm ← need layout.arms[i]? "missing field arm"
    let field ← need arm.fields[j]? "missing field"
    return c.get r ++ c64 field.off ++ byte 0x7c ++ c.put d
  | .pushStack n a _ _ _ _ len r _ .. => return pushStack c n a len r
  | .popStack r .. => return c.get r ++ c64 8 ++ ByteArray.mk #[0x7d,0xa7] ++ load 8 ++ ByteArray.mk #[0x24,1]
  | .freeCell ptr .. => return c.get ptr ++ c64 0 ++ call (helper c.helpers .free)
  | .staticPtr r len _ _ id =>
    let st ← need (c.env.constants.get id) "missing static"
    let stride ← need (c.env.sizeOfElem st.elemTy) "missing static stride"
    let addr ← need (c.data.get id) "missing static address"
    return c64 addr ++ c.put r ++ c64 (st.bytes.length / stride) ++ c.put len
  | .mkFnPtr d id _ =>
    let idx ← need (c.funcs.get id) "missing function index"
    return c64 idx ++ c.put d

private def instr (c : Ctx) (i : Instr) : Result Bytes := do
  match i with
  | .pure op args d => return (← compute c op args) ++ c.pop [d]
  | .ghost op => match op with
    | .castPosVal d _ r _ | .castMem _ d r .. | .uncastMem d r _ | .deposit d _ r .. =>
      return move c d r
    | _ => return ByteArray.empty
  | .mem op => memory c op
  | .effect (.ioEmit r _) => return c.get r ++ call (helper c.helpers .emit)
  | .effect (.mmioLoad d w r _) => return c.get r ++ byte 0xa7 ++ load w.byteWidth ++ c.put d
  | .effect (.mmioStore w r v _) => return c.get r ++ byte 0xa7 ++ c.get v ++ store w.byteWidth
  | .effect _ => throw "Wasm requires Solo effects"

private def aligned (c : Ctx) (r a : Nat) :=
  c.get r ++ c64 (min a (2^64)-1) ++ ByteArray.mk #[0x83,0x50]

private def divisible (c : Ctx) (n stride d : Nat) : Bytes :=
  if stride ≥ 2^64 then c64 0 ++ c.put d ++ c.get n ++ byte 0x50
  else c.get n ++ c64 stride ++ byte 0x80 ++ c.put d ++ c.get n ++ c64 stride ++ ByteArray.mk #[0x82,0x50]

-- A predicate selects the first of two arms when true. A discriminant
-- instead leaves the zero-based arm index on the operand stack.
private inductive Dispatch where
  | predicate (test : Bytes)
  | index (code : Bytes)

private def narrow (c : Ctx) (cond : NarrowCond) : Result Dispatch := do
  match cond with
  | .brSwitch r n =>
    -- Saturate before wrapping to avoid aliasing high words with low cases.
    return .index (choose (c.get r ++ c64 n ++ byte 0x54) (c.get r) (c64 n) ++ byte 0xa7)
  | .brNz r d => return .predicate (move c d r ++ c.get r ++ nonzero)
  | .brLt r n d | .brLe r n d =>
    let op : UInt8 := match cond with | .brLt .. => 0x54 | _ => 0x58
    return .predicate (move c d r ++ c.get r ++ c.get n ++ byte op)
  | .brUnconsLen n _ _ _ d =>
    return .predicate (c.get n ++ c64 1 ++ byte 0x7d ++ c.put d ++ c.get n ++ byte 0x50)
  | .brTakeBytes n k _ _ d =>
    if k ≥ 2^64 then return .predicate (c32 0)
    return .predicate (c.get n ++ c64 k ++ byte 0x7d ++ c.put d ++ c.get n ++ c64 k ++ byte 0x5a)
  | .brLtIdx i j n _ _ pre _ post rem =>
    let lt := c.get i ++ c.get j ++ byte 0x54
    let eq := c.get i ++ c.get j ++ byte 0x51
    let lo := choose lt (c.get i) (c.get j)
    let hi := choose lt (c.get j) (c.get i)
    return .index (lo ++ c.put pre ++ afterIndex c post n pre ++ hi ++ c.get pre ++
      byte 0x7d ++ c64 1 ++ byte 0x7d ++ c.put rem ++ choose lt (c32 0) (choose eq (c32 1) (c32 2)))
  | .brAdj a n b _ => return .predicate (c.get a ++ c.get n ++ byte 0x7c ++ c.get b ++ byte 0x51)
  | .brAligned r a _ => return .predicate (aligned c r a)
  | .brDivLen n stride d => return .predicate (divisible c n stride d)
  | .brPoolCastPod t r len d n =>
    let stride ← need (c.env.sizeOfElem t) "missing pod stride"
    let a ← need (c.env.alignOfElem t) "missing pod alignment"
    return .predicate (move c d r ++ divisible c len stride n ++ aligned c r a ++ byte 0x71)
  | .brAllocCell size ar minA _ _ _ len r _ .. =>
    if minA ≥ 2^32 then return .predicate (c32 0)
    let arg := choose (c.get ar ++ c64 minA ++ byte 0x5a) (c.get ar) (c64 0)
    return .predicate (move c len size ++ c.get size ++ arg ++ call (helper c.helpers .alloc) ++
      tee (c.base r) ++ nonzero)
  | .brMatch tid r .. =>
    let layout ← need (c.env.layouts.get tid) "missing match layout"
    let (off,n) := discRange .w64 layout.disc 0
    if n == 0 then return .index (c32 0)
    let val := c.get r ++ byte 0xa7 ++ load n off
    if let .nicheZero _ := layout.disc then return .index (val ++ nonzero)
    return .index (val ++ byte 0xa7)
  | .brOpenPack k _ _ tag rs .. =>
    let pd ← need (c.env.packIndex.get k) "missing pack layout"
    match pd.disc with
    | .unit => return .index (c32 0)
    | .tag => return .index (c.get (← need tag "missing pack tag") ++ byte 0xa7)
    | .nicheNull i | .nicheZero i =>
      return .index (c.get (← need rs[i]? "missing niche slot") ++ nonzero)
  | .brHasFeat .. => return .predicate (c32 0)
  | .brSpawn .. => throw "Wasm requires Solo (brSpawn)"

private def bindings (c : Ctx) (cond : NarrowCond) (i : Nat) : Result Bytes := do
  match cond with
  | .brMatch tid r _ _ (.pool arms) =>
    let layout ← need (c.env.layouts.get tid) "missing pool layout"
    let arm ← need layout.arms[i]? "missing pool arm"
    let ds ← need arms[i]? "missing field ports"
    return concatMap (ds.zip arm.fields) fun ((d,_),f) =>
      c.get r ++ c64 f.off ++ byte 0x7c ++ c.put d
  | .brOpenPack _ _ _ _ rs _ arms =>
    let arm ← need arms[i]? "missing pack arm"
    return copySlots c arm.valDsts rs
  | _ => return ByteArray.empty

private def erasedNarrow (c : Ctx) (cond : NarrowCond) (liveArm : Nat) : Result Bytes := do
  match cond, liveArm with
  | .brNz r d, 0 | .brLt r _ d, 0 | .brLe r _ d, 0 => return move c d r
  | .brTakeBytes n k _ _ d, 0 =>
    if k ≥ 2^64 then throw "certified brTakeBytes out of range"
    return c.get n ++ c64 k ++ byte 0x7d ++ c.put d
  | .brAligned _ _ _, 0 | .brAdj .., 0 | .brSwitch .., _ | .brHasFeat .., 0 | .brHasFeat .., 1 =>
    return ByteArray.empty
  | .brDivLen n stride d, 0 =>
    return if stride ≥ 2^64 then c64 0 ++ c.put d else c.get n ++ c64 stride ++ byte 0x80 ++ c.put d
  | .brUnconsLen .., 0 => return ByteArray.empty
  | .brUnconsLen n _ _ _ d, 1 => return c.get n ++ c64 1 ++ byte 0x7d ++ c.put d
  | .brPoolCastPod t r len d n, 0 =>
    let stride ← need (c.env.sizeOfElem t) "missing pod stride"
    let divBytes := if stride ≥ 2^64 then c64 0 ++ c.put n else c.get len ++ c64 stride ++ byte 0x80 ++ c.put n
    return move c d r ++ divBytes
  | .brLtIdx i j n _ _ pre _ post rem, 0 =>
    return c.get i ++ c.put pre ++ afterIndex c post n pre ++
      c.get j ++ c.get pre ++ byte 0x7d ++ c64 1 ++ byte 0x7d ++ c.put rem
  | .brLtIdx i _ n _ _ pre _ post _, 1 =>
    return c.get i ++ c.put pre ++ afterIndex c post n pre
  | .brLtIdx i j n _ _ pre _ post rem, 2 =>
    return c.get j ++ c.put pre ++ afterIndex c post n pre ++
      c.get i ++ c.get pre ++ byte 0x7d ++ c64 1 ++ byte 0x7d ++ c.put rem
  | .brMatch .., i | .brOpenPack .., i => bindings c cond i
  | _, _ => throw "uncertifiable branch erasure"

private def invoke (c : Ctx) (target : CallTarget) (rs : List Nat) (tail : Bool) :
    Result Bytes := do
  let args := c.push rs
  let direct : UInt8 := if tail then 0x12 else 0x10
  let indirect : UInt8 := if tail then 0x13 else 0x11
  match target with
  | .direct k =>
    let idx ← need (c.funcs.get k) "missing callee"
    return putU (args.push direct) idx
  | .extern k => return putU (args.push direct) (← need (c.externs.get k) "missing external")
  | .indirect r =>
    let some (.fnPtr sid) := c.types.valTy r | throw "missing function pointer type"
    let ty ← need (c.sigs.get sid) "missing indirect signature"
    return args ++ c.get r ++ ByteArray.mk #[0xa7,indirect] ++ u ty ++ byte 0
  | .closure r =>
    let some (.closure _ sid ..) := c.types.valTy r | throw "missing closure type"
    let ty ← need (c.sigs.get sid) "missing closure signature"
    -- The environment is the first argument. Its isOne witness erases.
    return c.get r ++ args ++ c.get r ++ byte 0xa7 ++ load 8 ++ ByteArray.mk #[0xa7,indirect] ++ u (ty+1) ++ byte 0

private structure Label where
  level : Nat
  params : List Nat

private structure Control where
  depth : Nat := 0
  joins : List (Nat × Label) := []
  loop : Option Label := none
  revPath : List Nat := []

private def Control.step (ctl : Control) (i : Nat) : Control :=
  { ctl with revPath := i :: ctl.revPath }

private def listNatEq : List Nat → List Nat → Bool
  | [], [] => true
  | x::xs, y::ys => Nat.beq x y && listNatEq xs ys
  | _, _ => false

private def certifiedArm (c : Ctx) (ctl : Control) : Option Nat :=
  if c.certLive.isEmpty then none
  else
    let path := ctl.revPath.reverse
    (c.certLive.find? fun site => Nat.beq site.1 c.funcId && listNatEq site.2.1 path).map fun site => site.2.2

private def jump (c : Ctx) (ctl : Control) (label : Label) (rs : List Nat) : Bytes :=
  c.push rs ++ c.pop label.params ++ byte 0x0c ++ u (ctl.depth - label.level)

private def exitCode : Bytes := byte 0xa7 ++ call 3 ++ byte 0x00

-- Thread one buffer through the whole function in wire order. In particular,
-- neither a join nor a branch copies the code of its nested expressions.
mutual
private def expr (c : Ctx) (ctl : Control) (out : Bytes) (e : Expr) : Result (Bytes × Nat) := do
  match e with
  | .step i next =>
    let code ← instr c i
    expr c (ctl.step 0) (out ++ code) next
  | .call target rs _ ds _ _ _ next =>
    let code ← invoke c target rs false
    expr c (ctl.step 0) (out ++ code ++ c.pop ds) next
  | .threadJoin .. => throw "Wasm requires Solo (threadJoin)"
  | .tailCall target rs .. => return (out ++ (← invoke c target rs true), 0)
  | .ret rs .. => return ((out ++ c.push rs).push 0x0f, 0)
  | .exit r _ => return (out ++ c.get r ++ exitCode, 0)
  | .trap _ => return (out.push 0x00, 0)
  | .jmp j rs .. => return (out ++ jump c ctl (← need (ctl.joins.lookup j) "missing join") rs, 0)
  | .contLoop rs .. => return (out ++ jump c ctl (← need ctl.loop "missing loop") rs, 0)
  | .jp j ps _ _ joinBody cont =>
    let label : Label := ⟨ctl.depth+1,ps.map Prod.fst⟩
    let inner := {ctl.step 1 with depth := label.level, joins := (j,label)::ctl.joins}
    let (out, n1) ← expr c inner ((out.push 0x02).push 0x40) cont
    let (out, n2) ← expr c (ctl.step 0) (out.push 0x0b) joinBody
    return (out, n1 + n2)
  | .loop init _ _ ps _ _ inner =>
    let label : Label := ⟨ctl.depth+1,ps.map Prod.fst⟩
    let out := out ++ c.push init ++ c.pop label.params ++ ByteArray.mk #[0x03,0x40]
    let (out, n) ← expr c {ctl.step 0 with depth := label.level, loop := some label} out inner
    return ((out.push 0x0b).push 0x00, n)
  | .branch cond es =>
    match certifiedArm c ctl with
    | some liveArm =>
      let bind ← erasedNarrow c cond liveArm
      let (out, n) ← liveArmExpr c ctl liveArm 0 (out ++ bind) es
      return (out, n + 1)
    | none =>
      match ← narrow c cond with
      | .predicate test =>
        let out := out ++ test ++ ByteArray.mk #[0x04,0x40]
        let (out, n) ← arms c {ctl with depth := ctl.depth+1} cond true 0 out es
        return ((out.push 0x0b).push 0x00, n)
      | .index indexCode =>
        let n := es.length
        if n == 1 then return ← arms c ctl cond false 0 out es
        let out := es.foldl (fun b _ => (b.push 0x02).push 0x40) out
        let out := putU ((out ++ indexCode).push 0x0e) (n-1)
        let out := putRange out 0 (n-1)
        arms c {ctl with depth := ctl.depth+n} cond false 0 (putU out (n-1)) es

private def liveArmExpr (c : Ctx) (ctl : Control) (live i : Nat) (out : Bytes) :
    List Expr → Result (Bytes × Nat)
  | [] => throw "certified arm out of range"
  | e::es =>
    if Nat.beq i live then expr c (ctl.step live) out e
    else liveArmExpr c ctl live (i+1) out es

private def arms (c : Ctx) (ctl : Control) (cond : NarrowCond) (binary : Bool) (i : Nat)
    (out : Bytes) : List Expr → Result (Bytes × Nat)
  | [] => .ok (out, 0)
  | e::es => do
    -- Each br_table label exits one more enclosing block. Both if arms
    -- instead share the same control depth.
    let single := i == 0 && es.isEmpty
    let ctl := if binary || single then ctl else {ctl with depth := ctl.depth-1}
    let out := if binary then (if i == 0 then out else out.push 0x05)
      else if single then out else out.push 0x0b
    let bind ← bindings c cond i
    let (out, n1) ← expr c (ctl.step i) (out ++ bind) e
    let (out, n2) ← arms c ctl cond binary (i+1) out es
    return (out, n1 + n2)
end

private def instrDefs : Instr → List Nat
  | .pure _ _ d => [d]
  | .ghost (.castPosVal d ..) | .ghost (.castMem _ d ..)
  | .ghost (.uncastMem d ..) | .ghost (.deposit d ..) => [d]
  | .ghost _ => []
  | .mem (.load _ _ _ _ _ ds _) | .mem (.take _ _ _ _ _ _ ds _) => ds
  | .mem (.mkPack _ _ _ _ _ tag ds ..) => tag.toList ++ ds
  | .mem (.openPack _ _ _ _ _ _ ds ..) => ds
  | .mem (.splitCut a b ..) | .mem (.splitIdxPos a _ b ..) | .mem (.ptrSplit a b ..) => [a, b]
  | .mem (.lenJoin d ..) | .mem (.lenBytes d ..) | .mem (.oneLen d ..) | .mem (.zeroLen d ..)
  | .mem (.ptrJoin d ..) | .mem (.mkClosure d ..) | .mem (.ptrField d ..) | .mem (.mkFnPtr d ..) => [d]
  | .mem (.pushStack _ _ _ _ _ _ len r ..) => [len, r]
  | .mem (.staticPtr r len ..) => [r, len]
  | .mem _ => []
  | .effect (.mmioLoad d ..) => [d]
  | .effect _ => []

private def narrowDefs : NarrowCond → List Nat
  | .brNz _ d | .brLt _ _ d | .brLe _ _ d | .brUnconsLen _ _ _ _ d |
    .brTakeBytes _ _ _ _ d | .brDivLen _ _ d => [d]
  | .brLtIdx _ _ _ _ _ pre _ post rem => [pre, post, rem]
  | .brPoolCastPod _ _ _ d n => [d, n]
  | .brAllocCell _ _ _ _ _ _ len r .. => [len, r]
  | _ => []

private def armDefs (cond : NarrowCond) (i : Nat) : List Nat :=
  match cond with
  | .brMatch _ _ _ _ (.pool arms) => (arms[i]?.getD []).map Prod.fst
  | .brOpenPack _ _ _ _ _ _ arms => (arms[i]?.map (·.valDsts)).getD []
  | _ => []

private def placeRegs (widths : Array Nat) (st : Array Nat × Nat × Nat) (rs : List Nat) :
    Array Nat × Nat × Nat :=
  rs.foldl (fun (offs, cur, peak) r =>
    let w := widths[r]?.getD 0
    let next := cur + w
    (offs.setIfInBounds r cur, next, max peak next)) st

mutual
/-- Lexical-scope Wasm local allocation over ANF trees. Sibling branch arms
and join-point continuations vs bodies occupy strictly disjoint lexical scopes,
so resetting the local watermark reuses i64 locals across arms in O(|e|) time. -/
private def allocExpr (widths : Array Nat) (st : Array Nat × Nat × Nat) : Expr →
    Array Nat × Nat × Nat
  | .step i next => allocExpr widths (placeRegs widths st (instrDefs i)) next
  | .call _ _ _ ds _ _ _ next => allocExpr widths (placeRegs widths st ds) next
  | .jp _ ps _ _ joinBody cont =>
    let (offs, cur, peak) := placeRegs widths st (ps.map Prod.fst)
    let (offs, _, peak) := allocExpr widths (offs, cur, peak) cont
    allocExpr widths (offs, cur, peak) joinBody
  | .loop _ _ _ ps _ _ inner =>
    allocExpr widths (placeRegs widths st (ps.map Prod.fst)) inner
  | .branch cond es =>
    let (offs, cur, peak) := placeRegs widths st (narrowDefs cond)
    allocArms widths cond 0 cur (offs, cur, peak) es
  | _ => st

private def allocArms (widths : Array Nat) (cond : NarrowCond) (i base : Nat)
    (st : Array Nat × Nat × Nat) : List Expr → Array Nat × Nat × Nat
  | [] => st
  | e::es =>
    let (offs, _, peak) := st
    let st1 := placeRegs widths (offs, base, peak) (armDefs cond i)
    let (offs, _, peak) := allocExpr widths st1 e
    allocArms widths cond (i+1) base (offs, base, peak) es
end

private def compileFunc (m : ModuleCtx) (types : ProgTypes)
    (certLive : List (FuncId × List Nat × Nat)) (out : Bytes) (f : Func) : Result Bytes := do
  let t ← need (types.get f.id) "missing function types"
  let widths := t.vs.map (slots m.env m.env.packs.length)
  let params := arity m.env (signature f).paramVals
  let init := placeRegs widths (Array.replicate t.vs.size 0, 0, 0) (List.range f.paramVals.length)
  let (offsets, _, total) := allocExpr widths init f.body
  let funcCert := certLive.filter fun site => Nat.beq site.1 f.id
  let c : Ctx := ⟨m,f.id,t,offsets,widths,funcCert⟩
  let (code, used) ← expr c {} .empty f.body
  if !Nat.beq used funcCert.length then
    throw s!"certified plan mismatch in function {f.id}: applied {used} of {funcCert.length}"
  return body out (total-params) code

private def alignUp (x a : Nat) := (x+a-1)/a*a

private def place (ss : List StaticDecl) : Table Nat × Nat :=
  ss.foldl (fun (t,n) s =>
    let base := alignUp n s.align
    (t.put s.id base,base + max 1 s.bytes.length)) (Table.nil,576) -- 64 zero-initialized list heads at 64..575

private def segment (m : ModuleCtx) (out : Bytes) (s : StaticDecl) : Result Bytes := do
  let addr ← need (m.data.get s.id) "missing data address"
  let mut bs := s.bytes.toByteArray
  for reloc in s.relocs do
    let (atByte,value) ← match reloc with
      | .fnPtr pos id => do pure (pos,← need (m.funcs.get id) "missing code relocation")
      | .staticPtr pos id off => do
        let base ← need (m.data.get id) "missing data relocation"
        pure (pos,base+off)
    for (b,i) in (encodeBytesNat 8 value).zipIdx do
      if h : atByte+i < bs.size then bs := bs.set (atByte+i) b h
  return sized ((out.push 0 ++ c32 addr).push 0x0b) bs

private def sigType (p : Env) (s : FuncSig) (extra := 0) :=
  wordsType (extra + arity p s.paramVals) (arity p s.retVals)

private def globalVar (v : Nat) : Bytes := ByteArray.mk #[0x7e,1] ++ c64 v ++ byte 0x0b

private def builtin (p : Env) (e : ExternDecl) : Option Helper :=
  let args := arity p e.sig.paramVals
  let results := arity p e.sig.retVals
  match e.name, args, results with
  | "rt_read_fd", 3, 1 | "readFd", 3, 1 => some .read
  | "rt_write_fd", 3, 1 | "writeFd", 3, 1 => some .write
  | "rt_mono_nanos", 0, 1 | "monoNanos", 0, 1 => some .clock
  | "rt_io_emit", 1, 0 => some .emit
  | "rt_alloc_cell", 2, 1 | "rt_alloc_aligned", 2, 1 => some .alloc
  | "rt_free_cell", 2, 0 => some .free
  | "rt_has_feat", 1, 1 => some .hasFeat
  | _, _, _ => none

-- Non-WASI externs remain typed host imports. For an open main the host
-- also supplies its Cartesian arguments as one multi-value result. This
-- avoids manufacturing witnesses, pointers or nonzero values at startup.
private def hostName (p : Env) (e : ExternDecl) : String :=
  if e.name ≠ "" then e.name else
  match p.iface.bind (fun m => m.imports.find? fun i => i.2.1 == e.id) with
  | some (s,_) => s
  | none => "extern_" ++ toString e.id

private def entry (p : Env) (main : Func) (idx args : Nat) : Bytes :=
  let results := arity p main.retVals
  let first := if results == 0 then c64 0 else ByteArray.mk (Array.replicate (results-1) 0x1a)
  let inputs := if args == 0 then ByteArray.empty else call imports.length
  body .empty 0 (inputs ++ call idx ++ first ++ exitCode)

-- Reserve one activation of every explicit frame for an acyclic program.
-- Recursive programs also get a shadow stack budget. The push checks the
-- boundary before writing the saved pointer, independently of heap growth.
private def stackBytes (p : Env) (types : ProgTypes) : Nat :=
  let n := p.funcs.foldl (fun sum f =>
    let t := (types.get f.id).getD {}
    t.cs.foldl (fun acc cap => match cap with
      | .stackFrame _ _ _ _ bytes a .. => acc + bytes + a + 7
      | _ => acc) sum) 0
  if p.hasRec && n > 0 then max n (8*1024*1024) else n

private def assemble (p : Prog) (certLive : List (FuncId × List Nat × Nat) := []) : Result Bytes := do
  if p.usesThreads then throw "Wasm requires Solo (brSpawn/threadJoin unsupported)"
  if p.usesAtomics then throw "Wasm requires Solo (atomic and synchronization operations unsupported)"
  let env ← need (index p) "missing declaration index"
  if !certLive.all (fun site => (env.functions.get site.1).isSome) then
    throw "unknown certified function"
  let types ← need (collectProgTypes p) "missing SSA types"
  let (data,sp) := place p.statics
  let hp := alignUp (sp + stackBytes env types) 16
  if hp ≥ 2^32 then throw "static data and shadow stack exceed Wasm32 memory"
  -- Function indices coincide with type indices. Use the same nonzero
  -- indices in the table so code relocations require no further translation.
  let main ← need (env.functions.get p.main) "missing main"
  let args := arity env (signature main).paramVals
  let inputs := if args == 0 then [] else [("lambek_main_args",wordsType 0 args)]
  let hosts := inputs ++ p.externs.filterMap fun e =>
    if (builtin env e).isSome then none else some (hostName env e,sigType env e.sig)
  let base := imports.length + hosts.length
  let (externs,_) := p.externs.foldl (fun (t,i) e =>
    match builtin env e with
    | some k => (t.put e.id (helper base k),i)
    | none => (t.put e.id i,i+1)) (Table.nil,imports.length + inputs.length)
  let rt := runtime base
  let first := base + rt.length
  let numFuncs := p.funcs.length
  let start := first + numFuncs
  let funcs := p.funcs.zipIdx.foldl (fun t (f,i) => t.put f.id (first+i)) Table.nil
  let sigs := p.sigs.zipIdx.foldl (fun t (s,i) => t.put s.1 (start+1+2*i)) Table.nil
  let m : ModuleCtx := ⟨env,funcs,data,sigs,hp,base,externs⟩
  let startup := entry env main (← need (funcs.get p.main) "missing main index") args
  let signatures := imports.map Prod.snd ++ hosts.map Prod.snd ++ rt.map Prod.fst ++
    p.funcs.map (fun f => sigType env (signature f)) ++ [wordsType 0 0] ++
    p.sigs.flatMap (fun (_,s) => [sigType env s,sigType env s 1])
  let wasi := imports.zipIdx.map fun ((s,_),i) =>
    putU ((name "wasi_snapshot_preview1" ++ name s).push 0) i
  let extra := hosts.zipIdx.map fun ((s,_),i) =>
    putU ((name "env" ++ name s).push 0) (imports.length+i)
  let count := start+1-base
  let indices := putRange (u count) base count
  let elems := putU ((byte 0 ++ c32 first).push 0x0b) numFuncs
  let elems := putRange elems first numFuncs
  let exports := [name "memory" ++ ByteArray.mk #[2,0],putU ((name "_start").push 0) start]
  let out := wasmSection .empty 1 (vec signatures)
  let out := wasmSection out 2 (vec (wasi ++ extra))
  let out := wasmSection out 3 indices
  let out := wasmSection out 4 (vec [putU (ByteArray.mk #[0x70,0]) start])
  let out := wasmSection out 5 (vec [putU (byte 0) ((hp+65535)/65536)])
  let out := wasmSection out 6 (vec [globalVar hp,globalVar sp,globalVar hp,globalVar 0])
  let out := wasmSection out 7 (vec exports)
  let out := wasmSection out 9 (vec [elems])
  -- Each function contributes its size and body directly to the code section.
  let code := rt.foldl (fun bs f => bs ++ f.2) (u count)
  let code ← p.funcs.foldlM (compileFunc m types certLive) code
  let out := wasmSection out 10 (code ++ startup)
  let segments ← p.statics.foldlM (segment m) (u p.statics.length)
  return wasmSection out 11 segments

private def magic := ByteArray.mk #[0x00,0x61,0x73,0x6d,0x01,0x00,0x00,0x00]
def header : List UInt8 := magic.data.toList

private def emit {α : Type} (finish : Bytes → α) (p : Prog)
    (certLive : List (FuncId × List Nat × Nat)) : Result α :=
  if p.wordWidth != .w64 then .error "emitWasm requires 64-bit words" else
  match verifyProg p with
  | .error msg => .error msg
  | .ok () => match assemble p certLive with
    | .error msg => .error msg
    | .ok sections => .ok (finish sections)
end Wasm

def emitWasmBytes (p : Prog) (certLive : List (FuncId × List Nat × Nat) := []) : Except String ByteArray :=
  Wasm.emit (Wasm.magic ++ ·) p certLive

def emitWasm (p : Prog) (certLive : List (FuncId × List Nat × Nat) := []) : Except String (List UInt8) :=
  Wasm.emit (fun sections => Wasm.header ++ sections.data.toList) p certLive

/-- `emitWasm` only emits bytes after checking `verifyProg p = .ok ()`, and prefixes
the Wasm binary magic header. It does NOT prove semantic preservation of the emitted
Wasm bytecode. -/
theorem emitWasm_checked_input {p : Prog} {certLive : List (FuncId × List Nat × Nat)} {bytes : List UInt8}
    (h : emitWasm p certLive = .ok bytes) :
    verifyProg p = .ok () ∧ ListPrefix Wasm.header bytes := by
  unfold emitWasm Wasm.emit at h
  split at h
  · cases h
  split at h
  · contradiction
  · rename_i ok
    split at h
    · contradiction
    · rename_i rest _
      exact ⟨ok,rest.data.toList,(Except.ok.inj h).symm⟩

/-- Compatibility alias for `emitWasm_checked_input`. -/
theorem emitWasm_verified {p : Prog} {certLive : List (FuncId × List Nat × Nat)} {bytes : List UInt8}
    (h : emitWasm p certLive = .ok bytes) :
    verifyProg p = .ok () ∧ ListPrefix Wasm.header bytes :=
  emitWasm_checked_input h

end LambekBackend
