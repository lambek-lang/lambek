import LambekSpec.ConcMachine

/-! Direct Wasm32 encoding. The value stack realizes the simultaneous substitution
on an edge. Capability and position witnesses have no runtime representation. -/
namespace LambekBackend
open LambekSpec LambekSpec.Verify

namespace Wasm
private abbrev Bytes := List UInt8
private abbrev Result := Except String

-- The two sign cases use the same seven-bit decomposition. For negative
-- constants n is the magnitude of the one's complement of the bit pattern.
private def leb (neg : Bool) (limit : Nat) : Nat → Nat → Bytes
  | 0, _ => []
  | k+1, n =>
    let b := if neg then 127 - n%128 else n%128
    if n < limit then [UInt8.ofNat b]
    else UInt8.ofNat (128+b) :: leb neg limit k (n/128)

private def u (n : Nat) := leb false 128 5 n
private def signed (bits n : Nat) :=
  let v := n % 2^bits
  if v < 2^(bits-1) then leb false 64 10 v
  else leb true 64 10 (2^bits - 1 - v)

private def sized (xs : Bytes) := u xs.length ++ xs
private def vec (xs : List Bytes) := u xs.length ++ xs.flatten
private def wasmSection (id : UInt8) (bs : Bytes) := id :: sized bs
private def name (s : String) := sized s.toUTF8.data.toList
private def c32 (n : Nat) : Bytes := 0x41 :: signed 32 n
private def c64 (n : Nat) : Bytes := 0x42 :: signed 64 n
private def getL (i : Nat) : Bytes := 0x20 :: u i
private def setL (i : Nat) : Bytes := 0x21 :: u i
private def tee (i : Nat) : Bytes := 0x22 :: u i
private def call (i : Nat) : Bytes := 0x10 :: u i
private def nonzero : Bytes := [0x50,0x45]
private def choose (test yes no : Bytes) := yes ++ no ++ test ++ [0x1b]
private def mask (bits : Nat) : Bytes :=
  if bits == 64 then [] else c64 (2^bits-1) ++ [0x83]
private def sext : IntWidth → Bytes
  | .u8 => [0xc2] | .u16 => [0xc3] | .u32 => [0xc4] | .u64 => []

-- All accesses declare alignment one, including naturally aligned fields.
private def load (size : Nat) (off := 0) : Bytes :=
  let op : UInt8 := match size with
    | 1 => 0x31 | 2 => 0x33 | 4 => 0x35 | _ => 0x29
  op :: 0 :: u off

private def store (size : Nat) (off := 0) : Bytes :=
  let op : UInt8 := match size with
    | 1 => 0x3c | 2 => 0x3d | 4 => 0x3e | _ => 0x37
  op :: 0 :: u off

private def funcType (ins outs : Bytes) : Bytes := 0x60 :: sized ins ++ sized outs
private def wordsType (args results : Nat) :=
  funcType (List.replicate args 0x7e) (List.replicate results 0x7e)
private def body (locals : Nat) (code : Bytes) :=
  let decl := if locals == 0 then [0] else [1] ++ u locals ++ [0x7e]
  sized (decl ++ code ++ [0x0b])

/-! WASI Preview 1. Offsets 0..15 hold one iovec and its count or clock
result. Offsets 32..63 are the unsigned decimal conversion buffer. -/
private def imports : List (String × Bytes) :=
  [("fd_read",funcType [0x7f,0x7f,0x7f,0x7f] [0x7f]),
   ("fd_write",funcType [0x7f,0x7f,0x7f,0x7f] [0x7f]),
   ("clock_time_get",funcType [0x7f,0x7e,0x7f] [0x7f]),
   ("proc_exit",funcType [0x7f] [])]

private def fd (index : Nat) : Bytes :=
  c32 0 ++ getL 1 ++ store 4 ++ c32 4 ++ getL 2 ++ store 4 ++
  getL 0 ++ [0xa7] ++ c32 0 ++ c32 1 ++ c32 8 ++ call index ++
  [0x04,0x7e] ++ c64 (2^64-1) ++ [0x05] ++ c32 8 ++ load 4 ++ [0x0b]

private def nanoClock : Bytes :=
  c32 1 ++ c64 1 ++ c32 8 ++ call 2 ++ [0x04,0x7e] ++ c64 0 ++
  [0x05] ++ c32 8 ++ load 8 ++ [0x0b]

-- Helpers follow all function imports, in declaration order.
private inductive Helper where
  | read | write | clock | emit | alloc | mulHi | free | hasFeat
  | sizeClass | insertFree | unlinkFree | findFree

private def helper (base : Nat) (k : Helper) := base + k.ctorIdx

private def decimal (base : Nat) : Bytes :=
  c32 63 ++ c64 10 ++ store 1 ++ c64 63 ++ setL 1 ++
  [0x03,0x40] ++ getL 1 ++ c64 1 ++ [0x7d] ++ tee 1 ++ [0xa7] ++
  getL 0 ++ c64 10 ++ [0x82] ++ c64 48 ++ [0x7c] ++ store 1 ++
  getL 0 ++ c64 10 ++ [0x80] ++ tee 0 ++ nonzero ++ [0x0d,0,0x0b] ++
  -- Resume after short writes. A nonpositive count terminates the emission.
  [0x03,0x40] ++ c64 1 ++ getL 1 ++ c64 64 ++ getL 1 ++ [0x7d] ++ call (helper base .write) ++
  tee 2 ++ c64 0 ++ [0x57,0x0d,1] ++ getL 1 ++ getL 2 ++ [0x7c] ++ tee 1 ++
  c64 64 ++ [0x54,0x0d,0,0x0b]

private def failAlloc : Bytes := [0x04,0x40] ++ c64 0 ++ [0x0f,0x0b]

/-! Boundary tags. The linear cell owns only the payload. Its base is saved
eight bytes below the aligned pointer. Blocks are multiples of 16, at least
48 bytes, and never adjacent when free. Only free blocks have footers.
Globals 0, 2 and 3 hold hp, the initial hp and the nonempty class mask. -/
private def hpWord : Bytes := [0x23,0]
private def freeMask : Bytes := [0x23,3]
private def blockSize : Bytes := c64 (2^64-16) ++ [0x83]
private def plus (x y : Bytes) := x ++ y ++ [0x7c]
private def minus (x y : Bytes) := x ++ y ++ [0x7d]
private def read64 (addr : Bytes) (off := 0) := addr ++ [0xa7] ++ load 8 off
private def write64 (addr val : Bytes) (off := 0) := addr ++ [0xa7] ++ val ++ store 8 off
private def headAddr (idx : Bytes) := plus (c64 64) (idx ++ c64 3 ++ [0x86])
private def classBit (idx : Bytes) := c64 1 ++ idx ++ [0x86]

-- Floor classes: exact 16-byte steps from 32 to 112 (32 is unused),
-- four bins per octave for exponents 7..10, then two for 11..31.
-- The leading bit is included in the shifted value, hence the bias.
private def sizeClass : Bytes :=
  let sz := getL 0
  let e := getL 1
  let bins := fun (bits first start : Nat) =>
    minus e (c64 first) ++ c64 bits ++ [0x86] ++
    sz ++ minus e (c64 bits) ++ [0x88,0x7c] ++ c64 (start - 2^bits) ++ [0x7c]
  sz ++ c64 128 ++ [0x54,0x04,0x7e] ++
    minus (sz ++ c64 4 ++ [0x88]) (c64 2) ++ [0x05] ++
    minus (c64 63) (sz ++ [0x79]) ++ tee 1 ++ c64 11 ++ [0x54,0x04,0x7e] ++
      bins 2 7 6 ++ [0x05] ++ bins 1 11 22 ++ [0x0b,0x0b]

-- Both a split tail and a maximal coalesced hole have a live successor.
private def insertFree (rt : Nat) : Bytes :=
  let base := getL 0
  let sz := getL 1
  let idx := getL 2
  let old := getL 3
  let after := plus base sz
  write64 base sz ++ write64 (minus after (c64 8)) sz ++
  write64 after (read64 after ++ c64 2 ++ [0x84]) ++
  sz ++ call (helper rt .sizeClass) ++ setL 2 ++
  read64 (headAddr idx) ++ setL 3 ++
  write64 base (c64 0) 8 ++ write64 base old 16 ++
  old ++ nonzero ++ [0x04,0x40] ++ write64 old base 8 ++ [0x0b] ++
  write64 (headAddr idx) base ++ freeMask ++ classBit idx ++ [0x84,0x24,3]

private def unlinkFree (rt : Nat) : Bytes :=
  let base := getL 0
  let prev := getL 1
  let next := getL 2
  let idx := getL 3
  read64 base 8 ++ setL 1 ++ read64 base 16 ++ setL 2 ++
  prev ++ nonzero ++ [0x04,0x40] ++ write64 prev next 16 ++ [0x05] ++
    read64 base ++ call (helper rt .sizeClass) ++ setL 3 ++
    write64 (headAddr idx) next ++
    next ++ [0x50,0x04,0x40] ++ freeMask ++ classBit idx ++ [0x85,0x24,3,0x0b,0x0b] ++
  next ++ nonzero ++ [0x04,0x40] ++ write64 next prev 8 ++ [0x0b]

-- Only the floor head needs a size check. Strictly higher classes fit
-- unconditionally. Shifting ...1110 by 63 yields zero even in Wasm.
private def findFree (rt : Nat) : Bytes :=
  let idx := getL 1
  let head := getL 2
  getL 0 ++ call (helper rt .sizeClass) ++ setL 1 ++
  read64 (headAddr idx) ++ tee 2 ++ nonzero ++ [0x04,0x40] ++
    read64 head ++ getL 0 ++ [0x5a,0x04,0x40] ++ head ++ [0x0f,0x0b,0x0b] ++
  freeMask ++ c64 (2^64-2) ++ idx ++ [0x86,0x83] ++ tee 2 ++ [0x50,0x04,0x7e] ++
    c64 0 ++ [0x05] ++ read64 (headAddr (getL 2 ++ [0x7a])) ++ [0x0b]

-- Allocation locals: size, alignment, need, base, end/available, pages/remainder.
-- All interval arithmetic precedes i32.wrap. Failure never advances hp.
private def bumpHeap : Bytes :=
  hpWord ++ tee 3 ++ getL 2 ++ [0x7c] ++ tee 4 ++ c64 (2^32-1) ++ [0x56] ++ failAlloc ++
  plus (getL 4) (c64 65535) ++ c64 16 ++ [0x88] ++ tee 5 ++
  [0x3f,0,0xad,0x56,0x04,0x40] ++
    getL 5 ++ [0xa7,0x3f,0,0x6b,0x40,0] ++ c32 (2^32-1) ++ [0x46] ++ failAlloc ++
  [0x0b] ++ getL 4 ++ [0x24,0]

private def reuseBlock (rt : Nat) : Bytes :=
  let need := getL 2
  let base := getL 3
  let after := plus base (getL 4)
  base ++ call (helper rt .unlinkFree) ++
  read64 base ++ tee 4 ++ need ++ [0x7d] ++ tee 5 ++ c64 48 ++ [0x5a,0x04,0x40] ++
    plus base need ++ getL 5 ++ call (helper rt .insertFree) ++ [0x05] ++
    -- Absorb a short tail. No listed hole ever ends at hp.
    write64 after (read64 after ++ c64 (2^64-3) ++ [0x83]) ++ getL 4 ++ setL 2 ++ [0x0b]

private def allocate (rt : Nat) : Bytes :=
  let limit := c64 (2^32-1)
  let size := getL 0
  let align := getL 1
  let need := getL 2
  let base := getL 3
  size ++ limit ++ [0x56] ++ align ++ limit ++ [0x56,0x72] ++
  align ++ [0x50,0x72] ++ align ++ minus align (c64 1) ++ [0x83] ++
  nonzero ++ [0x72] ++ failAlloc ++
  choose (align ++ c64 16 ++ [0x54]) (c64 16) align ++ setL 1 ++
  choose (size ++ c64 32 ++ [0x54]) (c64 32) size ++ align ++ [0x7c] ++
  c64 15 ++ [0x7c] ++ blockSize ++ tee 2 ++ limit ++ [0x56] ++ failAlloc ++
  need ++ call (helper rt .findFree) ++ tee 3 ++ [0x50,0x04,0x40] ++
    bumpHeap ++ [0x05] ++ reuseBlock rt ++ [0x0b] ++
  write64 base (need ++ c64 1 ++ [0x84]) ++
  -- alignUp(base + 16, align) fits in the reserved alignment slack.
  plus (plus base (c64 15)) align ++ minus (c64 0) align ++ [0x83] ++ setL 0 ++
  write64 (minus (getL 0) (c64 8)) base ++ getL 0

private def freeCell (rt : Nat) : Bytes :=
  let base := getL 2
  let sz := getL 3
  let neighbor := getL 4
  let hdr := getL 5
  let unlink := call (helper rt .unlinkFree)
  getL 0 ++ [0x50,0x04,0x40,0x0f,0x0b] ++
  read64 (minus (getL 0) (c64 8)) ++ setL 2 ++
  read64 base ++ tee 5 ++ blockSize ++ setL 3 ++
  -- A previous footer is valid exactly when PREV_FREE is set.
  base ++ [0x23,2,0x56] ++ hdr ++ c64 2 ++ [0x83] ++ nonzero ++ [0x71,0x04,0x40] ++
    read64 (minus base (c64 8)) ++ setL 4 ++
    minus base neighbor ++ tee 2 ++ unlink ++ plus sz neighbor ++ setL 3 ++ [0x0b] ++
  plus base sz ++ tee 4 ++ hpWord ++ [0x54,0x04,0x40] ++
    read64 neighbor ++ tee 5 ++ c64 1 ++ [0x83,0x50,0x04,0x40] ++
      neighbor ++ unlink ++ plus sz (hdr ++ blockSize) ++ setL 3 ++ [0x0b,0x0b] ++
  plus base sz ++ hpWord ++ [0x51,0x04,0x40] ++ base ++ [0x24,0,0x0f,0x0b] ++
  base ++ sz ++ call (helper rt .insertFree)

-- Karatsuba in base B = 2^32. With z0 = a₀b₀ and z2 = a₁b₁ the
-- cross term is z0 + z2 + D, where D = (a₁-a₀)(b₀-b₁). The magnitude
-- of D fits in 64 bits. Recover its 65th (sign) bit from the factors.
private def highProduct : Bytes :=
  let lo := fun i => getL i ++ mask 32
  let hi := fun i => getL i ++ c64 32 ++ [0x88]
  let negative := getL 4 ++ getL 5 ++ [0x85] ++ c64 0 ++ [0x53] ++ getL 6 ++ nonzero ++ [0x71]
  lo 0 ++ lo 1 ++ [0x7e] ++ setL 2 ++ hi 0 ++ hi 1 ++ [0x7e] ++ setL 3 ++
  hi 0 ++ lo 0 ++ [0x7d] ++ tee 4 ++ lo 1 ++ hi 1 ++ [0x7d] ++ tee 5 ++ [0x7e] ++ setL 6 ++
  -- Carry out of limb one, then the upper limbs of the cross term.
  hi 2 ++ lo 2 ++ [0x7c] ++ lo 3 ++ [0x7c] ++ lo 6 ++ [0x7c] ++ c64 32 ++ [0x88] ++
  hi 2 ++ [0x7c] ++ hi 3 ++ [0x7c] ++ hi 6 ++ [0x7c] ++
  negative ++ [0xad] ++ c64 32 ++ [0x86,0x7d] ++ getL 3 ++ [0x7c]

private def runtime (base : Nat) : List (Bytes × Bytes) :=
  [(wordsType 3 1, body 0 (fd 0)), (wordsType 3 1, body 0 (fd 1)),
   (wordsType 0 1, body 0 nanoClock), (wordsType 1 0, body 2 (decimal base)),
   (wordsType 2 1, body 4 (allocate base)), (wordsType 2 1, body 5 highProduct),
   (wordsType 2 0, body 4 (freeCell base)), (wordsType 1 1, body 0 (c64 0)),
   (wordsType 1 1, body 1 sizeClass), (wordsType 2 0, body 2 (insertFree base)),
   (wordsType 1 0, body 3 (unlinkFree base)), (wordsType 1 1, body 2 (findFree base))]

private def mulHigh (base : Nat) (sign : Bool) (w : IntWidth) (x y : Bytes) : Bytes :=
  if w != .u64 then
    let ext := if sign then sext w else []
    x ++ ext ++ y ++ ext ++ [0x7e] ++ c64 w.bitWidth ++ [0x88] ++ mask w.bitWidth
  else
    let high := x ++ y ++ call (helper base .mulHi)
    let correction := fun a b => a ++ c64 63 ++ [0x87] ++ b ++ [0x83,0x7d]
    if sign then high ++ correction x y ++ correction y x else high

private def unary (op : UnOp) (x : Bytes) : Bytes :=
  match op with
  | .trunc w => x ++ mask w.bitWidth
  | .sext w => x ++ sext w
  | .bnot w => x ++ c64 (2^w.bitWidth-1) ++ [0x85]
  | .clz w => x ++ [0x79] ++ (if w == .u64 then [] else c64 (64-w.bitWidth) ++ [0x7d])
  | .ctz w => x ++ (if w == .u64 then [] else c64 (2^w.bitWidth) ++ [0x84]) ++ [0x7a]
  | .popcnt _ => x ++ [0x7b]
  | .bswap w =>
    (List.range w.byteWidth).foldl (fun acc i =>
      acc ++ c64 8 ++ [0x86] ++ x ++ c64 (8*i) ++ [0x88] ++ mask 8 ++ [0x84]) (c64 0)

private def alu (base : Nat) (op : AluOp) (w : IntWidth) (x y : Bytes) : Bytes :=
  let n := w.bitWidth
  let k := if n == 64 then y else y ++ c64 (n-1) ++ [0x83]
  let bin := fun (b : UInt8) => x ++ y ++ [b]
  match op with
  | .add => bin 0x7c ++ mask n
  | .sub => bin 0x7d ++ mask n
  | .mul => bin 0x7e ++ mask n
  | .umulhi | .smulhi => mulHigh base (op == .smulhi) w x y
  | .and => bin 0x83
  | .or => bin 0x84
  | .xor => bin 0x85
  | .shl => x ++ k ++ [0x86] ++ mask n
  | .shr => x ++ k ++ [0x88]
  | .sar => x ++ sext w ++ k ++ [0x87] ++ mask n
  | .rol | .ror =>
    -- Repeating the small ring across the word makes rotation commute
    -- with projection back to its low lane.
    let copies := if n == 64 then [] else c64 ((2^64-1)/(2^n-1)) ++ [0x7e]
    x ++ copies ++ y ++ [if op == .rol then 0x89 else 0x8a] ++ mask n
  | .eq => bin 0x51 ++ [0xad]
  | .lt => bin 0x54 ++ [0xad]
  | .le => bin 0x58 ++ [0xad]
  | .slt | .sle => x ++ sext w ++ y ++ sext w ++ [if op == .slt then 0x53 else 0x57,0xad]

private def divide (rem sign : Bool) (x y : Bytes) : Bytes :=
  if rem then x ++ y ++ [if sign then 0x81 else 0x82]
  else if !sign then x ++ y ++ [0x80]
  else
    -- Negation in the word ring includes MIN / -1 without trapping.
    y ++ c64 (2^64-1) ++ [0x51,0x04,0x7e] ++ c64 0 ++ x ++ [0x7d,0x05] ++
    x ++ y ++ [0x7f,0x0b]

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
private def Ctx.push (c : Ctx) (rs : List Nat) := (c.regs rs).flatMap getL
private def Ctx.pop (c : Ctx) (ds : List Nat) := (c.regs ds).reverse.flatMap setL
private def move (c : Ctx) (d r : Nat) :=
  if c.count d == 0 then [] else c.get r ++ c.put d

private def copySlots (c : Ctx) (ds rs : List Nat) : Bytes :=
  ds.zipIdx.flatMap fun (d,i) =>
    (List.range (c.count d)).flatMap fun j =>
      let src := match rs[i]? with
        | some r => if j < c.count r then getL (c.base r+j) else c64 0
        | none => c64 0
      src ++ setL (c.base d+j)

/-! Portable SIMD. Lane zero is in the low bits of the first word.
No vector operations require Wasm SIMD or temporary linear storage. -/
private def lane (base : Nat) (w : IntWidth) (i : Nat) : Bytes :=
  let bit := i*w.bitWidth
  let shift := if bit%64 == 0 then [] else c64 (bit%64) ++ [0x88]
  getL (base + bit/64) ++ shift ++ mask w.bitWidth

private def combine (op : UInt8) : List Bytes → Bytes
  | [] => c64 0
  | x::xs => x ++ xs.flatMap (fun y => y ++ [op])

private def packLanes (w : IntWidth) (xs : List Bytes) : Bytes :=
  let n := 64 / w.bitWidth
  (List.range (xs.length / n)).flatMap fun j =>
    combine 0x84 (((xs.drop (j*n)).take n).zipIdx.map fun (x,i) =>
      x ++ mask w.bitWidth ++ (if i == 0 then [] else c64 (i*w.bitWidth) ++ [0x86]))

private def signedSat (sub : Bool) (w : IntWidth) (x y : Bytes) : Bytes :=
  let sign := 2^(w.bitWidth-1)
  let result := x ++ y ++ [if sub then 0x7d else 0x7c]
  -- Overflow iff the result changed sign from x and the effective
  -- summands have equal signs. This test also works for 64-bit lanes.
  let signs := x ++ y ++ [0x85] ++ (if sub then [] else c64 sign ++ [0x85])
  let overflow := signs ++ x ++ result ++ [0x85,0x83] ++ c64 sign ++ [0x83] ++ nonzero
  choose overflow (choose (x ++ c64 sign ++ [0x54]) (c64 (sign-1)) (c64 sign)) result

private def binLaneCode (base : Nat) (op : SimdBinOp) (w : IntWidth) (x y : Bytes) : Bytes :=
  let lt := x ++ y ++ [0x54]
  let slt := x ++ sext w ++ y ++ sext w ++ [0x53]
  let ones := c64 (2^w.bitWidth-1)
  match op with
  | .add | .hadd => x ++ y ++ [0x7c]
  | .sub => x ++ y ++ [0x7d]
  | .mul => x ++ y ++ [0x7e]
  | .and => x ++ y ++ [0x83]
  | .or => x ++ y ++ [0x84]
  | .xor => x ++ y ++ [0x85]
  | .andnot => x ++ ones ++ [0x85] ++ y ++ [0x83]
  | .umin => choose lt x y
  | .umax => choose lt y x
  | .smin => choose slt x y
  | .smax => choose slt y x
  | .eq => choose (x ++ y ++ [0x51]) ones (c64 0)
  | .lt => choose lt ones (c64 0)
  | .slt => choose slt ones (c64 0)
  | .uaddSat => choose (ones ++ x ++ [0x7d] ++ y ++ [0x54]) ones (x ++ y ++ [0x7c])
  | .usubSat => choose lt (c64 0) (x ++ y ++ [0x7d])
  | .saddSat | .ssubSat => signedSat (op == .ssubSat) w x y
  | .umulhi | .smulhi => mulHigh base (op == .smulhi) w x y

private def narrowLaneCode (w : IntWidth) (sat : Option Bool) (x : Bytes) : Bytes :=
  let bits := w.prevWidth.bitWidth
  match sat with
  | none => x
  | some false =>
    let hi := c64 (2^bits-1)
    choose (x ++ hi ++ [0x56]) hi x
  | some true =>
    let v := x ++ sext w
    let lo := c64 (2^64-2^(bits-1))
    let hi := c64 (2^(bits-1)-1)
    choose (v ++ lo ++ [0x53]) lo (choose (v ++ hi ++ [0x55]) hi v)

private def simd (c : Ctx) (op : SimdOp) (rs : List Nat) : Bytes :=
  -- The verifier requires an ISA token for every wider operation and
  -- every polynomial product. No such token is produced by this target.
  if !(simdFeatures op).isEmpty then [0x00] else
  let a := c.base (rs[0]?.getD 0)
  let b := c.base (rs[1]?.getD 0)
  let d := c.base (rs[2]?.getD 0)
  let sh := op.inputShape
  let w := sh.lane
  let n := sh.laneCount
  let ids := List.range n
  let both := fun i => if i < n then lane a w i else lane b w (i-n)
  match op with
  | .bin .hadd _ => packLanes w (ids.map fun i => both (2*i) ++ both (2*i+1) ++ [0x7c])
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
    let word := choose (j ++ c64 8 ++ [0x54]) (getL a) (getL (a+1))
    choose (j ++ c64 16 ++ [0x54]) (word ++ j ++ c64 3 ++ [0x86,0x88]) (c64 0))
  | .alignr _ off => packLanes w (ids.map fun i => both (off+i))
  | .clmul .. => [0x00]
  | .bitmask _ => combine 0x84 (ids.map fun i =>
    lane a w i ++ c64 (w.bitWidth-1) ++ [0x88] ++ c64 i ++ [0x86])
  | .widen _ _ sign hi => packLanes w.nextWidth ((List.range (n/2)).map fun i =>
    lane a w (if hi then i+n/2 else i) ++ (if sign then sext w else []))
  | .narrow _ _ sat => packLanes w.prevWidth ((List.range (2*n)).map fun i =>
    narrowLaneCode w sat (both i))
  | .dot4 _ sign => packLanes .u32 ((List.range (n/4)).map fun i =>
    combine 0x7c ((List.range' (4*i) 4).map fun j =>
      lane a .u8 j ++ lane b .u8 j ++ (if sign then sext .u8 else []) ++ [0x7e]))
  | .select _ => (List.range 2).flatMap fun i =>
    getL (d+i) ++ getL (a+i) ++ getL (b+i) ++ getL (d+i) ++ [0x85,0x83,0x85]

private def compute (c : Ctx) (op : PureOp) (rs : List Nat) : Result Bytes := do
  match op,rs with
  | .const w v,[] => return c64 (w.trunc64 v).toNat
  | .toWord,[r] | .ptrAddr,[r] => return c.get r
  | .ptrEq,[a,b] => return c.get a ++ c.get b ++ [0x51,0xad]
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
  return (c.regs rs).zipIdx.flatMap fun (v,i) =>
    c.get r ++ [0xa7] ++ (if write then getL v ++ store size (8*i) else load size (8*i) ++ setL v)

private def afterIndex (c : Ctx) (post n i : Nat) :=
  c.get n ++ c.get i ++ [0x7d] ++ c64 1 ++ [0x7d] ++ c.put post

-- The previous sp lives immediately below the aligned payload. The frame
-- can be popped through any equivalent pointer, including a join parameter.
private def pushStack (c : Ctx) (n a len r : Nat) : Bytes :=
  if n ≥ 2^32 || a ≥ 2^32 then [0] else
  [0x23,1] ++ c64 (a+7) ++ [0x7c] ++ c64 (2^64-a) ++ [0x83] ++ c.put r ++
  c64 n ++ c.put len ++ c.get r ++ c.get len ++ [0x7c] ++ c64 c.stackLimit ++
  [0x56,0x04,0x40,0,0x0b] ++ c.get r ++ c64 8 ++ [0x7d,0xa7,0x23,1] ++ store 8 ++
  c.get r ++ c.get len ++ [0x7c,0x24,1]

private def memory (c : Ctx) (op : MemOp) : Result Bytes := do
  match op with
  | .load r _ _ _ _ ds _ | .take r _ _ _ _ _ ds _ => transfer c false r ds
  | .store r _ _ _ _ rs | .put r _ _ _ _ _ rs _ => transfer c true r rs
  | .putTag tid i r .. =>
    let layout ← need (c.env.layouts.get tid) "missing tag layout"
    let (off,n) := discRange .w64 layout.disc i
    if n == 0 then return []
    return c.get r ++ [0xa7] ++ c64 i ++ store n off
  | .mkPack _ _ i _ _ tag ds _ rs .. =>
    let init := match tag with | some d => c64 i ++ c.put d | none => []
    return init ++ copySlots c ds rs
  | .openPack _ _ _ _ rs _ ds .. => return copySlots c ds rs
  | .splitCut a b _ i n =>
    return move c a i ++ c.get n ++ c.get i ++ [0x7d] ++ c.put b
  | .splitIdxPos a _ b _ _ i n => return move c a i ++ afterIndex c b n i
  | .lenJoin d i j => return c.get i ++ c.get j ++ [0x7c] ++ c.put d
  | .lenBytes d stride n => return c.get n ++ c64 stride ++ [0x7e] ++ c.put d
  | .oneLen d _ => return c64 1 ++ c.put d
  | .zeroLen d .. => return c64 0 ++ c.put d
  | .ptrSplit a b stride r n _ =>
    return move c a r ++ c.get r ++ c.get n ++ c64 stride ++ [0x7e,0x7c] ++ c.put b
  | .ptrJoin d r _ | .mkClosure d _ _ r .. => return move c d r
  | .ptrField d _ tid i j r _ =>
    let layout ← need (c.env.layouts.get tid) "missing field layout"
    let arm ← need layout.arms[i]? "missing field arm"
    let field ← need arm.fields[j]? "missing field"
    return c.get r ++ c64 field.off ++ [0x7c] ++ c.put d
  | .pushStack n a _ _ _ _ len r _ .. => return pushStack c n a len r
  | .popStack r .. => return c.get r ++ c64 8 ++ [0x7d,0xa7] ++ load 8 ++ [0x24,1]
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
    | _ => return []
  | .mem op => memory c op
  | .effect (.ioEmit r _) => return c.get r ++ call (helper c.helpers .emit)
  | .effect (.mmioLoad d w r _) => return c.get r ++ [0xa7] ++ load w.byteWidth ++ c.put d
  | .effect (.mmioStore w r v _) => return c.get r ++ [0xa7] ++ c.get v ++ store w.byteWidth
  | .effect _ => throw "Wasm requires Solo effects"

private def aligned (c : Ctx) (r a : Nat) :=
  c.get r ++ c64 (min a (2^64)-1) ++ [0x83,0x50]

private def divisible (c : Ctx) (n stride d : Nat) : Bytes :=
  if stride ≥ 2^64 then c64 0 ++ c.put d ++ c.get n ++ [0x50]
  else c.get n ++ c64 stride ++ [0x80] ++ c.put d ++ c.get n ++ c64 stride ++ [0x82,0x50]

-- A predicate selects the first of two arms when true. A discriminant
-- instead leaves the zero-based arm index on the operand stack.
private inductive Dispatch where
  | predicate (test : Bytes)
  | index (code : Bytes)

private def narrow (c : Ctx) (cond : NarrowCond) : Result Dispatch := do
  match cond with
  | .brSwitch r n =>
    -- Saturate before wrapping to avoid aliasing high words with low cases.
    return .index (choose (c.get r ++ c64 n ++ [0x54]) (c.get r) (c64 n) ++ [0xa7])
  | .brNz r d => return .predicate (move c d r ++ c.get r ++ nonzero)
  | .brLt r n d | .brLe r n d =>
    let op : UInt8 := match cond with | .brLt .. => 0x54 | _ => 0x58
    return .predicate (move c d r ++ c.get r ++ c.get n ++ [op])
  | .brUnconsLen n _ _ _ d =>
    return .predicate (c.get n ++ c64 1 ++ [0x7d] ++ c.put d ++ c.get n ++ [0x50])
  | .brTakeBytes n k _ _ d =>
    if k ≥ 2^64 then return .predicate (c32 0)
    return .predicate (c.get n ++ c64 k ++ [0x7d] ++ c.put d ++ c.get n ++ c64 k ++ [0x5a])
  | .brLtIdx i j n _ _ pre _ post rem =>
    let lt := c.get i ++ c.get j ++ [0x54]
    let eq := c.get i ++ c.get j ++ [0x51]
    let lo := choose lt (c.get i) (c.get j)
    let hi := choose lt (c.get j) (c.get i)
    return .index (lo ++ c.put pre ++ afterIndex c post n pre ++ hi ++ c.get pre ++
      [0x7d] ++ c64 1 ++ [0x7d] ++ c.put rem ++ choose lt (c32 0) (choose eq (c32 1) (c32 2)))
  | .brAdj a n b _ => return .predicate (c.get a ++ c.get n ++ [0x7c] ++ c.get b ++ [0x51])
  | .brAligned r a _ => return .predicate (aligned c r a)
  | .brDivLen n stride d => return .predicate (divisible c n stride d)
  | .brPoolCastPod t r len d n =>
    let stride ← need (c.env.sizeOfElem t) "missing pod stride"
    let a ← need (c.env.alignOfElem t) "missing pod alignment"
    return .predicate (move c d r ++ divisible c len stride n ++ aligned c r a ++ [0x71])
  | .brAllocCell size ar minA _ _ _ len r _ .. =>
    if minA ≥ 2^32 then return .predicate (c32 0)
    let arg := choose (c.get ar ++ c64 minA ++ [0x5a]) (c.get ar) (c64 0)
    return .predicate (move c len size ++ c.get size ++ arg ++ call (helper c.helpers .alloc) ++
      tee (c.base r) ++ nonzero)
  | .brMatch tid r .. =>
    let layout ← need (c.env.layouts.get tid) "missing match layout"
    let (off,n) := discRange .w64 layout.disc 0
    if n == 0 then return .index (c32 0)
    let val := c.get r ++ [0xa7] ++ load n off
    if let .nicheZero _ := layout.disc then return .index (val ++ nonzero)
    return .index (val ++ [0xa7])
  | .brOpenPack k _ _ tag rs .. =>
    let pd ← need (c.env.packIndex.get k) "missing pack layout"
    match pd.disc with
    | .unit => return .index (c32 0)
    | .tag => return .index (c.get (← need tag "missing pack tag") ++ [0xa7])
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
    return (ds.zip arm.fields).flatMap fun ((d,_),f) =>
      c.get r ++ c64 f.off ++ [0x7c] ++ c.put d
  | .brOpenPack _ _ _ _ rs _ arms =>
    let arm ← need arms[i]? "missing pack arm"
    return copySlots c arm.valDsts rs
  | _ => return []

private def erasedNarrow (c : Ctx) (cond : NarrowCond) (liveArm : Nat) : Result Bytes := do
  match cond, liveArm with
  | .brNz r d, 0 | .brLt r _ d, 0 | .brLe r _ d, 0 => return move c d r
  | .brTakeBytes n k _ _ d, 0 =>
    if k ≥ 2^64 then throw "certified brTakeBytes out of range"
    return c.get n ++ c64 k ++ [0x7d] ++ c.put d
  | .brAligned _ _ _, 0 | .brAdj .., 0 | .brSwitch .., _ | .brHasFeat .., 0 | .brHasFeat .., 1 =>
    return []
  | .brDivLen n stride d, 0 =>
    return if stride ≥ 2^64 then c64 0 ++ c.put d else c.get n ++ c64 stride ++ [0x80] ++ c.put d
  | .brUnconsLen .., 0 => return []
  | .brUnconsLen n _ _ _ d, 1 => return c.get n ++ c64 1 ++ [0x7d] ++ c.put d
  | .brPoolCastPod t r len d n, 0 =>
    let stride ← need (c.env.sizeOfElem t) "missing pod stride"
    let divBytes := if stride ≥ 2^64 then c64 0 ++ c.put n else c.get len ++ c64 stride ++ [0x80] ++ c.put n
    return move c d r ++ divBytes
  | .brLtIdx i j n _ _ pre _ post rem, 0 =>
    return c.get i ++ c.put pre ++ afterIndex c post n pre ++
      c.get j ++ c.get pre ++ [0x7d] ++ c64 1 ++ [0x7d] ++ c.put rem
  | .brLtIdx i _ n _ _ pre _ post _, 1 =>
    return c.get i ++ c.put pre ++ afterIndex c post n pre
  | .brLtIdx i j n _ _ pre _ post rem, 2 =>
    return c.get j ++ c.put pre ++ afterIndex c post n pre ++
      c.get i ++ c.get pre ++ [0x7d] ++ c64 1 ++ [0x7d] ++ c.put rem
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
    return args ++ [direct] ++ u idx
  | .extern k => return args ++ [direct] ++ u (← need (c.externs.get k) "missing external")
  | .indirect r =>
    let some (.fnPtr sid) := c.types.valTy r | throw "missing function pointer type"
    let ty ← need (c.sigs.get sid) "missing indirect signature"
    return args ++ c.get r ++ [0xa7,indirect] ++ u ty ++ [0]
  | .closure r =>
    let some (.closure _ sid ..) := c.types.valTy r | throw "missing closure type"
    let ty ← need (c.sigs.get sid) "missing closure signature"
    -- The environment is the first argument. Its isOne witness erases.
    return c.get r ++ args ++ c.get r ++ [0xa7] ++ load 8 ++ [0xa7,indirect] ++ u (ty+1) ++ [0]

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
  c.push rs ++ c.pop label.params ++ [0x0c] ++ u (ctl.depth - label.level)

private def exitCode : Bytes := [0xa7] ++ call 3 ++ [0x00]

mutual
private def expr (c : Ctx) (ctl : Control) (e : Expr) : Result (Bytes × Nat) := do
  match e with
  | .step i next =>
    let code ← instr c i
    let (rest, n) ← expr c (ctl.step 0) next
    return (code ++ rest, n)
  | .call target rs _ ds _ _ _ next =>
    let code ← invoke c target rs false
    let (rest, n) ← expr c (ctl.step 0) next
    return (code ++ c.pop ds ++ rest, n)
  | .threadJoin .. => throw "Wasm requires Solo (threadJoin)"
  | .tailCall target rs .. => return (← invoke c target rs true, 0)
  | .ret rs .. => return (c.push rs ++ [0x0f], 0)
  | .exit r _ => return (c.get r ++ exitCode, 0)
  | .trap _ => return ([0x00], 0)
  | .jmp j rs .. => return (jump c ctl (← need (ctl.joins.lookup j) "missing join") rs, 0)
  | .contLoop rs .. => return (jump c ctl (← need ctl.loop "missing loop") rs, 0)
  | .jp j ps _ _ joinBody cont =>
    let label : Label := ⟨ctl.depth+1,ps.map Prod.fst⟩
    let (before, n1) ← expr c {ctl.step 1 with depth := label.level, joins := (j,label)::ctl.joins} cont
    let (after, n2) ← expr c (ctl.step 0) joinBody
    return ([0x02,0x40] ++ before ++ [0x0b] ++ after, n1 + n2)
  | .loop init _ _ ps _ _ inner =>
    let label : Label := ⟨ctl.depth+1,ps.map Prod.fst⟩
    let (code, n) ← expr c {ctl.step 0 with depth := label.level, loop := some label} inner
    return (c.push init ++ c.pop label.params ++ [0x03,0x40] ++ code ++ [0x0b,0x00], n)
  | .branch cond es =>
    match certifiedArm c ctl with
    | some liveArm =>
      let bind ← erasedNarrow c cond liveArm
      let (bodyCode, n) ← liveArmExpr c ctl liveArm 0 es
      return (bind ++ bodyCode, n + 1)
    | none =>
      match ← narrow c cond with
      | .predicate test =>
        let (code, n) ← arms c {ctl with depth := ctl.depth+1} cond true 0 es
        return (test ++ [0x04,0x40] ++ code ++ [0x0b,0x00], n)
      | .index indexCode =>
        let n := es.length
        if n == 1 then return ← arms c ctl cond false 0 es
        let blocks := (List.replicate n [0x02,0x40]).flatten
        let table := vec ((List.range (n-1)).map u) ++ u (n-1)
        let (code, used) ← arms c {ctl with depth := ctl.depth+n} cond false 0 es
        return (blocks ++ indexCode ++ [0x0e] ++ table ++ code, used)

private def liveArmExpr (c : Ctx) (ctl : Control) (live i : Nat) : List Expr → Result (Bytes × Nat)
  | [] => throw "certified arm out of range"
  | e::es =>
    if Nat.beq i live then expr c (ctl.step live) e
    else liveArmExpr c ctl live (i+1) es

private def arms (c : Ctx) (ctl : Control) (cond : NarrowCond) (binary : Bool) (i : Nat) :
    List Expr → Result (Bytes × Nat)
  | [] => .ok ([], 0)
  | e::es => do
    -- Each br_table label exits one more enclosing block. Both if arms
    -- instead share the same control depth.
    let single := i == 0 && es.isEmpty
    let ctl := if binary || single then ctl else {ctl with depth := ctl.depth-1}
    let boundary : Bytes := if binary then (if i == 0 then [] else [0x05])
      else if single then [] else [0x0b]
    let bind ← bindings c cond i
    let (code, n1) ← expr c (ctl.step i) e
    let (rest, n2) ← arms c ctl cond binary (i+1) es
    return (boundary ++ bind ++ code ++ rest, n1 + n2)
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
    (certLive : List (FuncId × List Nat × Nat)) (f : Func) : Result Bytes := do
  let t ← need (types.get f.id) "missing function types"
  let widths := t.vs.map (slots m.env m.env.packs.length)
  let params := arity m.env (signature f).paramVals
  let init := placeRegs widths (Array.replicate t.vs.size 0, 0, 0) (List.range f.paramVals.length)
  let (offsets, _, total) := allocExpr widths init f.body
  let funcCert := certLive.filter fun site => Nat.beq site.1 f.id
  let c : Ctx := ⟨m,f.id,t,offsets,widths,funcCert⟩
  let (code, used) ← expr c {} f.body
  if !Nat.beq used funcCert.length then
    throw s!"certified plan mismatch in function {f.id}: applied {used} of {funcCert.length}"
  return body (total-params) code

private def alignUp (x a : Nat) := (x+a-1)/a*a

private def place (ss : List StaticDecl) : Table Nat × Nat :=
  ss.foldl (fun (t,n) s =>
    let base := alignUp n s.align
    (t.put s.id base,base + max 1 s.bytes.length)) (Table.nil,576) -- 64 zero-initialized list heads at 64..575

private def segment (m : ModuleCtx) (s : StaticDecl) : Result Bytes := do
  let addr ← need (m.data.get s.id) "missing data address"
  let mut bs := s.bytes.toArray
  for reloc in s.relocs do
    let (atByte,value) ← match reloc with
      | .fnPtr pos id => do pure (pos,← need (m.funcs.get id) "missing code relocation")
      | .staticPtr pos id off => do
        let base ← need (m.data.get id) "missing data relocation"
        pure (pos,base+off)
    for (b,i) in (encodeBytesNat 8 value).zipIdx do
      bs := bs.setIfInBounds (atByte+i) b
  return [0] ++ c32 addr ++ [0x0b] ++ sized bs.toList

private def sigType (p : Env) (s : FuncSig) (extra := 0) :=
  wordsType (extra + arity p s.paramVals) (arity p s.retVals)

private def globalVar (v : Nat) : Bytes := [0x7e,1] ++ c64 v ++ [0x0b]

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
  let first := if results == 0 then c64 0 else List.replicate (results-1) 0x1a
  let inputs := if args == 0 then [] else call imports.length
  body 0 (inputs ++ call idx ++ first ++ exitCode)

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
  let start := first + p.funcs.length
  let funcs := p.funcs.zipIdx.foldl (fun t (f,i) => t.put f.id (first+i)) Table.nil
  let sigs := p.sigs.zipIdx.foldl (fun t (s,i) => t.put s.1 (start+1+2*i)) Table.nil
  let m : ModuleCtx := ⟨env,funcs,data,sigs,hp,base,externs⟩
  let startup := entry env main (← need (funcs.get p.main) "missing main index") args
  let signatures := imports.map Prod.snd ++ hosts.map Prod.snd ++ rt.map Prod.fst ++
    p.funcs.map (fun f => sigType env (signature f)) ++ [wordsType 0 0] ++
    p.sigs.flatMap (fun (_,s) => [sigType env s,sigType env s 1])
  let wasi := imports.zipIdx.map fun ((s,_),i) =>
    name "wasi_snapshot_preview1" ++ name s ++ [0] ++ u i
  let extra := hosts.zipIdx.map fun ((s,_),i) =>
    name "env" ++ name s ++ [0] ++ u (imports.length+i)
  let indices := (List.range' base (start+1-base)).map u
  let elems := [0] ++ c32 first ++ [0x0b] ++ vec ((List.range' first p.funcs.length).map u)
  let exports := [name "memory" ++ [2,0],name "_start" ++ [0] ++ u start]
  let code ← p.funcs.mapM (compileFunc m types certLive)
  let segments ← p.statics.mapM (segment m)
  return (wasmSection 1 (vec signatures) ++ wasmSection 2 (vec (wasi ++ extra)) ++
    wasmSection 3 (vec indices) ++ wasmSection 4 (vec [[0x70,0] ++ u start]) ++
    wasmSection 5 (vec [[0] ++ u ((hp+65535)/65536)]) ++
    wasmSection 6 (vec [globalVar hp,globalVar sp,globalVar hp,globalVar 0]) ++ wasmSection 7 (vec exports) ++
    wasmSection 9 (vec [elems]) ++ wasmSection 10 (vec (rt.map Prod.snd ++ code ++ [startup])) ++
    wasmSection 11 (vec segments))

def header : List UInt8 := [0x00,0x61,0x73,0x6d,0x01,0x00,0x00,0x00]
end Wasm

def emitWasm (p : Prog) (certLive : List (FuncId × List Nat × Nat) := []) : Except String (List UInt8) :=
  if p.wordWidth != .w64 then .error "emitWasm requires 64-bit words" else
  match verifyProg p with
  | .error msg => .error msg
  | .ok () => match Wasm.assemble p certLive with
    | .error msg => .error msg
    | .ok sections => .ok (Wasm.header ++ sections)

/-- `emitWasm` only emits bytes after checking `verifyProg p = .ok ()`, and prefixes
the Wasm binary magic header. It does NOT prove semantic preservation of the emitted
Wasm bytecode. -/
theorem emitWasm_checked_input {p : Prog} {certLive : List (FuncId × List Nat × Nat)} {bytes : List UInt8}
    (h : emitWasm p certLive = .ok bytes) :
    verifyProg p = .ok () ∧ ListPrefix Wasm.header bytes := by
  unfold emitWasm at h
  split at h
  · cases h
  split at h
  · contradiction
  · rename_i ok
    split at h
    · contradiction
    · rename_i rest _
      exact ⟨ok,rest,(Except.ok.inj h).symm⟩

/-- Compatibility alias for `emitWasm_checked_input`. -/
theorem emitWasm_verified {p : Prog} {certLive : List (FuncId × List Nat × Nat)} {bytes : List UInt8}
    (h : emitWasm p certLive = .ok bytes) :
    verifyProg p = .ok () ∧ ListPrefix Wasm.header bytes :=
  emitWasm_checked_input h

end LambekBackend
