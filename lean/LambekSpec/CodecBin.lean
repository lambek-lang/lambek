import LambekSpec.Syntax

/-!
LIRB v1. A sum starts with its zero-based constructor index, a single byte.
Products (including structures) concatenate their fields in declaration order.
Lists count elements, UTF-8 strings count bytes. Proof fields occupy no bytes.
Expressions use preorder, with the usual length prefix on branch arms.

Every writer takes the unmodified suffix. Every successful reader returns it.
The program boundary alone requires an empty suffix.
-/

namespace LambekSpec.CodecBin

abbrev Bytes := List UInt8
def raw (s : String) : Bytes := s.toByteArray.data.toList

/-- Require the shortest UTF-8 encoding of each Unicode scalar. -/
def scalar (n : Nat) (bs : Bytes) : Except String Char :=
  let c := Char.ofNat n
  if String.utf8EncodeChar c = bs then .ok c else .error "invalid UTF-8"

def utf8 : Bytes → List Char → Except String String
  | [], acc => .ok (String.ofList acc.reverse)
  | a :: bs, acc => do
    let x := a.toNat
    if x < 128 then utf8 bs (Char.ofUInt8 a :: acc)
    else
      match bs with
      | b :: cs =>
        let y := b.toNat % 64
        if x < 224 then
          let c ← scalar ((x % 32)*64 + y) [a,b]
          utf8 cs (c :: acc)
        else
          match cs with
          | c :: ds =>
            let z := c.toNat % 64
            if x < 240 then
              let ch ← scalar ((x % 16)*4096 + y*64 + z) [a,b,c]
              utf8 ds (ch :: acc)
            else
              match ds with
              | d :: es =>
                let ch ← scalar ((x % 8)*262144 + y*4096 + z*64 + d.toNat%64) [a,b,c,d]
                utf8 es (ch :: acc)
              | [] => throw "short UTF-8"
          | [] => throw "short UTF-8"
      | [] => throw "short UTF-8"

/-! Dyadics encode the odd numerator and the exponent of two, never
a denominator supplied by the file. Do not materialize an arbitrarily
large power of two to compare it to a small numerator. -/

def lePow (n : Nat) : (e : Nat) → Decidable (n ≤ 2 ^ e)
  | 0 => inferInstanceAs (Decidable (n ≤ 1))
  | e+1 =>
    if h : n ≤ 1 then isTrue (Nat.le_trans h (Nat.pow_pos (by decide)))
    else
      match lePow ((n+1)/2) e with
      | isTrue h => isTrue (by
        have h' := Nat.div_add_mod (n+1) 2
        have m := Nat.mod_lt (n+1) (by decide : 0 < 2)
        rw [Nat.pow_succ, Nat.mul_comm]
        apply Nat.le_of_lt_succ
        apply Nat.lt_of_succ_lt_succ
        have r := Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_left 2 h) m
        rw [h'] at r
        exact r)
      | isFalse h => isFalse (fun he => h (by
        rw [Nat.pow_succ] at he
        apply Nat.le_of_lt_succ
        apply (Nat.div_lt_iff_lt_mul (by decide : 0 < 2)).mpr
        rw [Nat.succ_mul]
        exact Nat.succ_lt_succ (Nat.lt_succ_of_le he)))

abbrev Reader (α : Type) := Bytes → Option (α × Bytes)

structure Wire (α : Type) where
  put : α → Bytes → Bytes
  get : Reader α

variable {α β : Type}

/-! Unsigned LEB128. Adding 128 sets the high bit of a seven-bit remainder.
The structural budget bounds the number of divisions, without a width limit. -/

def putDigits : Nat → Nat → Bytes → Bytes
  | 0, n, ts => UInt8.ofNat n :: ts
  | k+1, n, ts =>
    if n < 128 then UInt8.ofNat n :: ts
    else UInt8.ofNat (n % 128 + 128) :: putDigits k (n / 128) ts

@[inline] def putVarNat (n : Nat) (ts : Bytes) :=
  if n < 128 then UInt8.ofNat n :: ts
  else UInt8.ofNat (n % 128 + 128) :: putDigits n (n / 128) ts

def getVarNat : Reader Nat
  | [] => none
  | b :: bs =>
    if b.toNat < 128 then some (b.toNat, bs)
    else do
      let (hi, ts) ← getVarNat bs
      if hi == 0 then none else some (b.toNat - 128 + 128 * hi, ts)

@[inline] def nat : Wire Nat := ⟨putVarNat, getVarNat⟩

@[inline] def byte : Wire UInt8 := ⟨List.cons, fun
  | [] => none
  | b :: bs => some (b, bs)⟩

@[inline] def unit : Wire Unit := ⟨fun _ ts => ts, fun ts => some ((), ts)⟩

@[inline] def pair (a : Wire α) (b : Wire β) : Wire (α × β) where
  put x ts := a.put x.1 (b.put x.2 ts)
  get bs := do
    let (x, bs) ← a.get bs
    let (y, ts) ← b.get bs
    return ((x, y), ts)

@[inline] def putItems (a : Wire α) (xs : List α) (ts : Bytes) : Bytes := xs.foldr a.put ts

@[specialize] def getItems (read : Reader α) : Nat → Bytes → List α → Option (List α × Bytes)
  | 0, ts, acc => some (acc.reverse, ts)
  | n+1, bs, acc => do
    let (x, bs) ← read bs
    getItems read n bs (x :: acc)

@[inline] def list (a : Wire α) : Wire (List α) where
  put xs ts := putVarNat xs.length (putItems a xs ts)
  get bs := do
    let (n, bs) ← getVarNat bs
    getItems a.get n bs []

@[inline] def readAs (a : Wire α) (f : α → β) (bs : Bytes) : Option (β × Bytes) := do
  let (x, ts) ← a.get bs
  return (f x, ts)

@[inline] def record (a : Wire α) (pack : β → α) (make : α → β) : Wire β :=
  ⟨fun v => a.put (pack v), readAs a make⟩

def refineWire (a : Wire α) (pack : β → α) (make : α → Option β) : Wire β where
  put v := a.put (pack v)
  get bs := do
    let (x, ts) ← a.get bs
    return (← make x, ts)

@[inline] def dispatch (cases : Nat → Reader α) : Reader α
  | [] => none
  | b :: bs => cases b.toNat bs

def uint64 : Wire UInt64 :=
  refineWire nat UInt64.toNat fun n =>
    if n < 2 ^ 64 then some (UInt64.ofNat n) else none

/-- Use the constructive scalar decoder shared with text LIR. -/
def nameFromBytes (xs : Bytes) : Option String :=
  match utf8 xs [] with
  | .error _ => none
  | .ok s => if raw s = xs then some s else none

def string : Wire String := refineWire (list byte) raw nameFromBytes

def dyadic : Wire PosDyadic :=
  refineWire (pair nat nat) (fun d => (d.num, d.exp)) fun (n, e) =>
    if odd : n % 2 = 1 then
      match lePow n e with
      | isTrue le => some ⟨n, e, odd, le⟩
      | isFalse _ => none
    else none

-- Tensor of field codecs, associated as in Lean's product notation.
local infixr:60 " ⊗ " => pair

@[inline] def bool : Wire Bool where
  put v ts := match v with
    | .false => 0 :: ts
    | .true => 1 :: ts
  get := dispatch fun
    | 0 => readAs unit (fun _ => .false)
    | 1 => readAs unit (fun _ => .true)
    | _ => fun _ => none

def int : Wire Int where
  put v ts := match v with
    | .ofNat n => 0 :: nat.put n ts
    | .negSucc n => 1 :: nat.put n ts
  get := dispatch fun
    | 0 => readAs nat (fun n => .ofNat n)
    | 1 => readAs nat (fun n => .negSucc n)
    | _ => fun _ => none

@[inline] def option {α : Type} (elem : Wire α) : Wire (Option α) where
  put v ts := match v with
    | .none => 0 :: ts
    | .some x => 1 :: elem.put x ts
  get := dispatch fun
    | 0 => readAs unit (fun _ => .none)
    | 1 => readAs elem (fun x => .some x)
    | _ => fun _ => none

def coeff : Wire PosDyadicCoeff :=
  refineWire (pair nat int) (fun d => (d.num, d.exp)) fun (n, e) =>
    if h : n % 2 = 1 then some ⟨n, e, h⟩ else none

def share : Wire ShareExpr :=
  refineWire (pair (option dyadic) (list (pair nat coeff)))
    (fun s => (s.const, s.terms)) fun (c, xs) =>
      if h : xs.Pairwise (fun a b => a.1 < b.1) then
        if ok : c.isSome ∨ xs ≠ [] then some ⟨c, xs, h, ok⟩ else none
      else none

/-! Scalar, SIMD, pool and nominal indices. -/

@[inline] def intWidth : Wire IntWidth where
  put v ts := match v with
    | .u8 => 0 :: ts
    | .u16 => 1 :: ts
    | .u32 => 2 :: ts
    | .u64 => 3 :: ts
  get := dispatch fun
    | 0 => readAs unit (fun _ => .u8)
    | 1 => readAs unit (fun _ => .u16)
    | 2 => readAs unit (fun _ => .u32)
    | 3 => readAs unit (fun _ => .u64)
    | _ => fun _ => none

def floatWidth : Wire FloatWidth where
  put v ts := match v with
    | .f32 => 0 :: ts
    | .f64 => 1 :: ts
  get := dispatch fun
    | 0 => readAs unit (fun _ => .f32)
    | 1 => readAs unit (fun _ => .f64)
    | _ => fun _ => none

def simdWidth : Wire SimdWidth where
  put v ts := match v with
    | .v128 => 0 :: ts
    | .v256 => 1 :: ts
    | .v512 => 2 :: ts
  get := dispatch fun
    | 0 => readAs unit (fun _ => .v128)
    | 1 => readAs unit (fun _ => .v256)
    | 2 => readAs unit (fun _ => .v512)
    | _ => fun _ => none

def simdShape : Wire SimdShape :=
  record (simdWidth ⊗ intWidth)
    (fun v => (v.width, v.lane))
    (fun (width, lane) => .mk width lane)

def bitsRep : Wire BitsRep where
  put v ts := match v with
    | .int w => 0 :: intWidth.put w ts
    | .vec sh => 1 :: simdShape.put sh ts
    | .float w => 2 :: floatWidth.put w ts
  get := dispatch fun
    | 0 => readAs intWidth (fun w => .int w)
    | 1 => readAs simdShape (fun sh => .vec sh)
    | 2 => readAs floatWidth (fun w => .float w)
    | _ => fun _ => none

def unOp : Wire UnOp where
  put v ts := match v with
    | .bnot w => 0 :: intWidth.put w ts
    | .trunc w => 1 :: intWidth.put w ts
    | .sext w => 2 :: intWidth.put w ts
    | .clz w => 3 :: intWidth.put w ts
    | .ctz w => 4 :: intWidth.put w ts
    | .bswap w => 5 :: intWidth.put w ts
    | .popcnt w => 6 :: intWidth.put w ts
  get := dispatch fun
    | 0 => readAs intWidth (fun w => .bnot w)
    | 1 => readAs intWidth (fun w => .trunc w)
    | 2 => readAs intWidth (fun w => .sext w)
    | 3 => readAs intWidth (fun w => .clz w)
    | 4 => readAs intWidth (fun w => .ctz w)
    | 5 => readAs intWidth (fun w => .bswap w)
    | 6 => readAs intWidth (fun w => .popcnt w)
    | _ => fun _ => none

def aluOp : Wire AluOp where
  put v ts := match v with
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
  get := dispatch fun
    | 0 => readAs unit (fun _ => .add)
    | 1 => readAs unit (fun _ => .sub)
    | 2 => readAs unit (fun _ => .mul)
    | 3 => readAs unit (fun _ => .umulhi)
    | 4 => readAs unit (fun _ => .smulhi)
    | 5 => readAs unit (fun _ => .and)
    | 6 => readAs unit (fun _ => .or)
    | 7 => readAs unit (fun _ => .xor)
    | 8 => readAs unit (fun _ => .shl)
    | 9 => readAs unit (fun _ => .shr)
    | 10 => readAs unit (fun _ => .sar)
    | 11 => readAs unit (fun _ => .rol)
    | 12 => readAs unit (fun _ => .ror)
    | 13 => readAs unit (fun _ => .eq)
    | 14 => readAs unit (fun _ => .lt)
    | 15 => readAs unit (fun _ => .le)
    | 16 => readAs unit (fun _ => .slt)
    | 17 => readAs unit (fun _ => .sle)
    | _ => fun _ => none

def effectKind : Wire EffectKind where
  put v ts := match v with
    | .io => 0 :: ts
    | .exit => 1 :: ts
    | .mmio => 2 :: ts
    | .tau => 3 :: ts
    | .sync => 4 :: ts
  get := dispatch fun
    | 0 => readAs unit (fun _ => .io)
    | 1 => readAs unit (fun _ => .exit)
    | 2 => readAs unit (fun _ => .mmio)
    | 3 => readAs unit (fun _ => .tau)
    | 4 => readAs unit (fun _ => .sync)
    | _ => fun _ => none

@[inline] def isaFeat : Wire IsaFeat where
  put v ts := match v with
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
  get := dispatch fun
    | 0 => readAs unit (fun _ => .cx16)
    | 1 => readAs unit (fun _ => .avx2)
    | 2 => readAs unit (fun _ => .fma3)
    | 3 => readAs unit (fun _ => .avx512)
    | 4 => readAs unit (fun _ => .neon)
    | 5 => readAs unit (fun _ => .ssse3)
    | 6 => readAs unit (fun _ => .pclmul)
    | 7 => readAs unit (fun _ => .vpclmul)
    | 8 => readAs unit (fun _ => .vnni)
    | 9 => readAs unit (fun _ => .popcnt)
    | _ => fun _ => none

def syncOrder : Wire SyncOrder where
  put v ts := match v with
    | .relaxed => 0 :: ts
    | .acquire => 1 :: ts
    | .release => 2 :: ts
    | .acqRel => 3 :: ts
    | .seqCst => 4 :: ts
  get := dispatch fun
    | 0 => readAs unit (fun _ => .relaxed)
    | 1 => readAs unit (fun _ => .acquire)
    | 2 => readAs unit (fun _ => .release)
    | 3 => readAs unit (fun _ => .acqRel)
    | 4 => readAs unit (fun _ => .seqCst)
    | _ => fun _ => none

def syncScope : Wire SyncScope where
  put v ts := match v with
    | .system => 0 :: ts
    | .dma => 1 :: ts
  get := dispatch fun
    | 0 => readAs unit (fun _ => .system)
    | 1 => readAs unit (fun _ => .dma)
    | _ => fun _ => none

def syncFenceKind : Wire SyncFenceKind where
  put v ts := match v with
    | .acquire => 0 :: ts
    | .release => 1 :: ts
    | .acqRel => 2 :: ts
    | .seqCst => 3 :: ts
    | .storeStore => 4 :: ts
  get := dispatch fun
    | 0 => readAs unit (fun _ => .acquire)
    | 1 => readAs unit (fun _ => .release)
    | 2 => readAs unit (fun _ => .acqRel)
    | 3 => readAs unit (fun _ => .seqCst)
    | 4 => readAs unit (fun _ => .storeStore)
    | _ => fun _ => none

def atomicRmwOp : Wire AtomicRmwOp where
  put v ts := match v with
    | .xchg => 0 :: ts
    | .add => 1 :: ts
    | .sub => 2 :: ts
    | .and => 3 :: ts
    | .or => 4 :: ts
    | .xor => 5 :: ts
  get := dispatch fun
    | 0 => readAs unit (fun _ => .xchg)
    | 1 => readAs unit (fun _ => .add)
    | 2 => readAs unit (fun _ => .sub)
    | 3 => readAs unit (fun _ => .and)
    | 4 => readAs unit (fun _ => .or)
    | 5 => readAs unit (fun _ => .xor)
    | _ => fun _ => none

@[inline] def callConv : Wire CallConv where
  put v ts := match v with
    | .fast => 0 :: ts
    | .sysv => 1 :: ts
    | .bare => 2 :: ts
  get := dispatch fun
    | 0 => readAs unit (fun _ => .fast)
    | 1 => readAs unit (fun _ => .sysv)
    | 2 => readAs unit (fun _ => .bare)
    | _ => fun _ => none

def staticReloc : Wire StaticReloc where
  put v ts := match v with
    | .fnPtr off fid => 0 :: (nat ⊗ nat).put (off, fid) ts
    | .staticPtr off sid byteOff => 1 :: (nat ⊗ nat ⊗ nat).put (off, sid, byteOff) ts
  get := dispatch fun
    | 0 => readAs (nat ⊗ nat) (fun (off, fid) => .fnPtr off fid)
    | 1 => readAs (nat ⊗ nat ⊗ nat) (fun (off, sid, byteOff) => .staticPtr off sid byteOff)
    | _ => fun _ => none

def simdBinOp : Wire SimdBinOp where
  put v ts := match v with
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
  get := dispatch fun
    | 0 => readAs unit (fun _ => .add)
    | 1 => readAs unit (fun _ => .sub)
    | 2 => readAs unit (fun _ => .and)
    | 3 => readAs unit (fun _ => .or)
    | 4 => readAs unit (fun _ => .xor)
    | 5 => readAs unit (fun _ => .umin)
    | 6 => readAs unit (fun _ => .umax)
    | 7 => readAs unit (fun _ => .smin)
    | 8 => readAs unit (fun _ => .smax)
    | 9 => readAs unit (fun _ => .eq)
    | 10 => readAs unit (fun _ => .lt)
    | 11 => readAs unit (fun _ => .slt)
    | 12 => readAs unit (fun _ => .hadd)
    | 13 => readAs unit (fun _ => .mul)
    | 14 => readAs unit (fun _ => .andnot)
    | 15 => readAs unit (fun _ => .uaddSat)
    | 16 => readAs unit (fun _ => .usubSat)
    | 17 => readAs unit (fun _ => .saddSat)
    | 18 => readAs unit (fun _ => .ssubSat)
    | 19 => readAs unit (fun _ => .umulhi)
    | 20 => readAs unit (fun _ => .smulhi)
    | _ => fun _ => none

def simdShiftOp : Wire SimdShiftOp where
  put v ts := match v with
    | .shl => 0 :: ts
    | .shr => 1 :: ts
    | .sar => 2 :: ts
  get := dispatch fun
    | 0 => readAs unit (fun _ => .shl)
    | 1 => readAs unit (fun _ => .shr)
    | 2 => readAs unit (fun _ => .sar)
    | _ => fun _ => none

def simdOp : Wire SimdOp where
  put v ts := match v with
    | .bin op sh => 0 :: (simdBinOp ⊗ simdShape).put (op, sh) ts
    | .shift op sh => 1 :: (simdShiftOp ⊗ simdShape).put (op, sh) ts
    | .splat sh => 2 :: simdShape.put sh ts
    | .extract sh idx => 3 :: (simdShape ⊗ nat).put (sh, idx) ts
    | .insert sh idx => 4 :: (simdShape ⊗ nat).put (sh, idx) ts
    | .hsum sh => 5 :: simdShape.put sh ts
    | .bitcast fromSh toSh => 6 :: (simdShape ⊗ simdShape).put (fromSh, toSh) ts
    | .permute w => 7 :: simdWidth.put w ts
    | .alignr w imm => 8 :: (simdWidth ⊗ nat).put (w, imm) ts
    | .clmul w imm => 9 :: (simdWidth ⊗ nat).put (w, imm) ts
    | .bitmask sh => 10 :: simdShape.put sh ts
    | .widen w lane signed hi => 11 :: (simdWidth ⊗ intWidth ⊗ bool ⊗ bool).put (w, lane, signed, hi) ts
    | .narrow w lane satSigned => 12 :: (simdWidth ⊗ intWidth ⊗ option bool).put (w, lane, satSigned) ts
    | .dot4 w signedB => 13 :: (simdWidth ⊗ bool).put (w, signedB) ts
    | .select w => 14 :: simdWidth.put w ts
  get := dispatch fun
    | 0 => readAs (simdBinOp ⊗ simdShape) (fun (op, sh) => .bin op sh)
    | 1 => readAs (simdShiftOp ⊗ simdShape) (fun (op, sh) => .shift op sh)
    | 2 => readAs simdShape (fun sh => .splat sh)
    | 3 => readAs (simdShape ⊗ nat) (fun (sh, idx) => .extract sh idx)
    | 4 => readAs (simdShape ⊗ nat) (fun (sh, idx) => .insert sh idx)
    | 5 => readAs simdShape (fun sh => .hsum sh)
    | 6 => readAs (simdShape ⊗ simdShape) (fun (fromSh, toSh) => .bitcast fromSh toSh)
    | 7 => readAs simdWidth (fun w => .permute w)
    | 8 => readAs (simdWidth ⊗ nat) (fun (w, imm) => .alignr w imm)
    | 9 => readAs (simdWidth ⊗ nat) (fun (w, imm) => .clmul w imm)
    | 10 => readAs simdShape (fun sh => .bitmask sh)
    | 11 => readAs (simdWidth ⊗ intWidth ⊗ bool ⊗ bool)
        (fun (w, lane, signed, hi) => .widen w lane signed hi)
    | 12 => readAs (simdWidth ⊗ intWidth ⊗ option bool)
        (fun (w, lane, satSigned) => .narrow w lane satSigned)
    | 13 => readAs (simdWidth ⊗ bool) (fun (w, signedB) => .dot4 w signedB)
    | 14 => readAs simdWidth (fun w => .select w)
    | _ => fun _ => none

def declPool : Wire DeclPool where
  put v ts := match v with
    | .static => 0 :: ts
    | .param idx => 1 :: nat.put idx ts
  get := dispatch fun
    | 0 => readAs unit (fun _ => .static)
    | 1 => readAs nat (fun idx => .param idx)
    | _ => fun _ => none

def packPool : Wire PackPool where
  put v ts := match v with
    | .static => 0 :: ts
    | .param idx => 1 :: nat.put idx ts
    | .local r => 2 :: nat.put r ts
  get := dispatch fun
    | 0 => readAs unit (fun _ => .static)
    | 1 => readAs nat (fun idx => .param idx)
    | 2 => readAs nat (fun r => .local r)
    | _ => fun _ => none

@[inline] def poolRef : Wire PoolRef where
  put v ts := match v with
    | .static => 0 :: ts
    | .var r => 1 :: nat.put r ts
  get := dispatch fun
    | 0 => readAs unit (fun _ => .static)
    | 1 => readAs nat (fun r => .var r)
    | _ => fun _ => none

@[inline] def posExpr : Wire PosExpr where
  put v ts := match v with
    | .var p => 0 :: nat.put p ts
    | .offset p k => 1 :: (nat ⊗ nat).put (p, k) ts
  get := dispatch fun
    | 0 => readAs nat (fun p => .var p)
    | 1 => readAs (nat ⊗ nat) (fun (p, k) => .offset p k)
    | _ => fun _ => none

def readPerm : Wire ReadPerm where
  put v ts := match v with
    | .share s => 0 :: share.put s ts
    | .imm => 1 :: ts
  get := dispatch fun
    | 0 => readAs share (fun s => .share s)
    | 1 => readAs unit (fun _ => .imm)
    | _ => fun _ => none

def memPerm : Wire MemPerm where
  put v ts := match v with
    | .uninit => 0 :: ts
    | .read p => 1 :: readPerm.put p ts
  get := dispatch fun
    | 0 => readAs unit (fun _ => .uninit)
    | 1 => readAs readPerm (fun p => .read p)
    | _ => fun _ => none

def poolMode : Wire PoolMode where
  put v ts := match v with
    | .rw => 0 :: ts
    | .ro sync => 1 :: bool.put sync ts
  get := dispatch fun
    | 0 => readAs unit (fun _ => .rw)
    | 1 => readAs bool (fun sync => .ro sync)
    | _ => fun _ => none

def packOwner {P : Type} (pool : Wire P) : Wire (PackOwner P) where
  put v ts := match v with
    | .own => 0 :: ts
    | .ro r => 1 :: pool.put r ts
  get := dispatch fun
    | 0 => readAs unit (fun _ => .own)
    | 1 => readAs pool (fun r => .ro r)
    | _ => fun _ => none

def nomMap {P : Type} (pool : Wire P) : Wire (NomMap P) :=
  record (pool ⊗ pool ⊗ pool ⊗ pool ⊗ pool ⊗ pool)
    (fun v => (v.cell, v.pool, v.brand, v.pack, v.handle, v.stack))
    (fun (cell, pool, brand, pack, handle, stack) => .mk cell pool brand pack handle stack)

def nomQuant : Wire NomQuant :=
  record (list nat ⊗ list nat ⊗ list nat ⊗ list nat ⊗ list nat)
    (fun v => (v.cells, v.pools, v.packs, v.handles, v.pos))
    (fun (cells, pools, packs, handles, pos) => .mk cells pools packs handles pos)

def existsWits : Wire ExistsWits :=
  record ((list (nat ⊗ nat)) ⊗ (list (nat ⊗ poolRef)) ⊗ (list (nat ⊗ nat)) ⊗ (list (nat ⊗ nat)) ⊗
      (list (nat ⊗ posExpr)))
    (fun v => (v.cells, v.pools, v.packs, v.handles, v.pos))
    (fun (cells, pools, packs, handles, pos) => .mk cells pools packs handles pos)

def funcQuant : Wire FuncQuant :=
  record ((nomMap (list nat)) ⊗ list nat ⊗ list nat ⊗ nomQuant)
    (fun v => (v.forallNoms, v.forallPos, v.forallShares, v.existsQuant))
    (fun (forallNoms, forallPos, forallShares, existsQuant) =>
      .mk forallNoms forallPos forallShares existsQuant)

def callSubst : Wire CallSubst :=
  record ((list (nat ⊗ nat)) ⊗ (list (nat ⊗ poolRef)) ⊗ (list (nat ⊗ nat)) ⊗ (list (nat ⊗ nat)) ⊗
      (list (nat ⊗ nat)) ⊗ (list (nat ⊗ posExpr)) ⊗ (list (nat ⊗ share)))
    (fun v => (v.cells, v.pools, v.brands, v.packs, v.handles, v.pos, v.shares))
    (fun (cells, pools, brands, packs, handles, pos, shares) =>
      .mk cells pools brands packs handles pos shares)

/-! Value and capability types, layouts and declarations. -/

def owner {P : Type} (pool : Wire P) : Wire (Owner P) where
  put v ts := match v with
    | .cell c => 0 :: nat.put c ts
    | .pool r dep => 1 :: (pool ⊗ bool).put (r, dep) ts
  get := dispatch fun
    | 0 => readAs nat (fun c => .cell c)
    | 1 => readAs (pool ⊗ bool) (fun (r, dep) => .pool r dep)
    | _ => fun _ => none

def slotRep : Wire SlotRep where
  put v ts := match v with
    | .word isNz => 0 :: bool.put isNz ts
    | .ptr => 1 :: ts
    | .optPtr => 2 :: ts
  get := dispatch fun
    | 0 => readAs bool (fun isNz => .word isNz)
    | 1 => readAs unit (fun _ => .ptr)
    | 2 => readAs unit (fun _ => .optPtr)
    | _ => fun _ => none

def discSpec : Wire DiscSpec where
  put v ts := match v with
    | .unit => 0 :: ts
    | .tag off w => 1 :: (nat ⊗ intWidth).put (off, w) ts
    | .nicheZero off => 2 :: nat.put off ts
  get := dispatch fun
    | 0 => readAs unit (fun _ => .unit)
    | 1 => readAs (nat ⊗ intWidth) (fun (off, w) => .tag off w)
    | 2 => readAs nat (fun off => .nicheZero off)
    | _ => fun _ => none

def packDisc : Wire PackDisc where
  put v ts := match v with
    | .unit => 0 :: ts
    | .tag => 1 :: ts
    | .nicheNull idx => 2 :: nat.put idx ts
    | .nicheZero idx => 3 :: nat.put idx ts
  get := dispatch fun
    | 0 => readAs unit (fun _ => .unit)
    | 1 => readAs unit (fun _ => .tag)
    | 2 => readAs nat (fun idx => .nicheNull idx)
    | 3 => readAs nat (fun idx => .nicheZero idx)
    | _ => fun _ => none

def elemTy {P : Type} (pool : Wire P) : Wire (ElemTy P) where
  put v ts := match v with
    | .bits rep align1 => 0 :: (bitsRep ⊗ bool).put (rep, align1) ts
    | .data tid pools => 1 :: (nat ⊗ list pool).put (tid, pools) ts
    | .pack pid pools reps => 2 :: (nat ⊗ list pool ⊗ list slotRep).put (pid, pools, reps) ts
  get := dispatch fun
    | 0 => readAs (bitsRep ⊗ bool) (fun (rep, align1) => .bits rep align1)
    | 1 => readAs (nat ⊗ list pool) (fun (tid, pools) => .data tid pools)
    | 2 => readAs (nat ⊗ list pool ⊗ list slotRep) (fun (pid, pools, reps) => .pack pid pools reps)
    | _ => fun _ => none

def fieldLayout : Wire FieldLayout :=
  record (nat ⊗ elemTy declPool)
    (fun v => (v.off, v.ty))
    (fun (off, ty) => .mk off ty)

def armLayout : Wire ArmLayout :=
  record (list fieldLayout ⊗ (list (nat ⊗ nat)))
    (fun v => (v.fields, v.pads))
    (fun (fields, pads) => .mk fields pads)

def containerLayout : Wire ContainerLayout :=
  record (nat ⊗ nat ⊗ discSpec ⊗ list armLayout ⊗ nat)
    (fun v => (v.byteSize, v.align, v.disc, v.arms, v.poolArity))
    (fun (byteSize, align, disc, arms, poolArity) => .mk byteSize align disc arms poolArity)

def atomicTy {P : Type} (pool : Wire P) : Wire (AtomicTy P) where
  put v ts := match v with
    | .scalar w => 0 :: intWidth.put w ts
    | .pair128 tid => 1 :: nat.put tid ts
    | .ptr pid pools => 2 :: (nat ⊗ list pool).put (pid, pools) ts
  get := dispatch fun
    | 0 => readAs intWidth (fun w => .scalar w)
    | 1 => readAs nat (fun tid => .pair128 tid)
    | 2 => readAs (nat ⊗ list pool) (fun (pid, pools) => .ptr pid pools)
    | _ => fun _ => none

def valTy {P : Type} (pool : Wire P) : Wire (ValTy P) where
  put v ts := match v with
    | .bits rep => 0 :: bitsRep.put rep ts
    | .nz => 1 :: ts
    | .fnPtr sid => 2 :: nat.put sid ts
    | .closure r sid envPoolIdx extraPools =>
      3 :: (pool ⊗ nat ⊗ nat ⊗ (list (pool ⊗ nat))).put (r, sid, envPoolIdx, extraPools) ts
    | .mmioPtr w => 4 :: intWidth.put w ts
    | .ptr ty o lo hi => 5 :: (elemTy pool ⊗ owner pool ⊗ posExpr ⊗ posExpr).put (ty, o, lo, hi) ts
    | .len stride lo hi => 6 :: (nat ⊗ posExpr ⊗ posExpr).put (stride, lo, hi) ts
    | .idx stride lo hi => 7 :: (nat ⊗ posExpr ⊗ posExpr).put (stride, lo, hi) ts
    | .cut stride lo hi => 8 :: (nat ⊗ posExpr ⊗ posExpr).put (stride, lo, hi) ts
    | .isOne stride lo hi => 9 :: (nat ⊗ posExpr ⊗ posExpr).put (stride, lo, hi) ts
    | .eqPos p1 p2 => 10 :: (posExpr ⊗ posExpr).put (p1, p2) ts
    | .ltPos lo hi => 11 :: (posExpr ⊗ posExpr).put (lo, hi) ts
    | .align c p a => 12 :: (nat ⊗ posExpr ⊗ nat).put (c, p, a) ts
    | .packTag pid pools pv owner =>
      13 :: (nat ⊗ list pool ⊗ nat ⊗ packOwner pool).put (pid, pools, pv, owner) ts
    | .packSlot pid pools pv idx dep owner =>
      14 :: (nat ⊗ list pool ⊗ nat ⊗ nat ⊗ bool ⊗ packOwner pool).put (pid, pools, pv, idx, dep, owner) ts
    | .threadId hVar => 15 :: nat.put hVar ts
  get := dispatch fun
    | 0 => readAs bitsRep (fun rep => .bits rep)
    | 1 => readAs unit (fun _ => .nz)
    | 2 => readAs nat (fun sid => .fnPtr sid)
    | 3 => readAs (pool ⊗ nat ⊗ nat ⊗ (list (pool ⊗ nat)))
        (fun (r, sid, envPoolIdx, extraPools) => .closure r sid envPoolIdx extraPools)
    | 4 => readAs intWidth (fun w => .mmioPtr w)
    | 5 => readAs (elemTy pool ⊗ owner pool ⊗ posExpr ⊗ posExpr) (fun (ty, o, lo, hi) => .ptr ty o lo hi)
    | 6 => readAs (nat ⊗ posExpr ⊗ posExpr) (fun (stride, lo, hi) => .len stride lo hi)
    | 7 => readAs (nat ⊗ posExpr ⊗ posExpr) (fun (stride, lo, hi) => .idx stride lo hi)
    | 8 => readAs (nat ⊗ posExpr ⊗ posExpr) (fun (stride, lo, hi) => .cut stride lo hi)
    | 9 => readAs (nat ⊗ posExpr ⊗ posExpr) (fun (stride, lo, hi) => .isOne stride lo hi)
    | 10 => readAs (posExpr ⊗ posExpr) (fun (p1, p2) => .eqPos p1 p2)
    | 11 => readAs (posExpr ⊗ posExpr) (fun (lo, hi) => .ltPos lo hi)
    | 12 => readAs (nat ⊗ posExpr ⊗ nat) (fun (c, p, a) => .align c p a)
    | 13 => readAs (nat ⊗ list pool ⊗ nat ⊗ packOwner pool)
        (fun (pid, pools, pv, owner) => .packTag pid pools pv owner)
    | 14 => readAs (nat ⊗ list pool ⊗ nat ⊗ nat ⊗ bool ⊗ packOwner pool)
        (fun (pid, pools, pv, idx, dep, owner) => .packSlot pid pools pv idx dep owner)
    | 15 => readAs nat (fun hVar => .threadId hVar)
    | _ => fun _ => none

def capTy {P : Type} (pool : Wire P) : Wire (CapTy P) where
  put v ts := match v with
    | .mem ty c lo hi m =>
      0 :: (elemTy pool ⊗ nat ⊗ posExpr ⊗ posExpr ⊗ memPerm).put (ty, c, lo, hi, m) ts
    | .pad c lo hi m => 1 :: (nat ⊗ posExpr ⊗ posExpr ⊗ memPerm).put (c, lo, hi, m) ts
    | .tagTok tid armIdx c lo hi discOff discLen m =>
      2 :: (nat ⊗ nat ⊗ nat ⊗ posExpr ⊗ posExpr ⊗ nat ⊗ nat ⊗ memPerm).put
        (tid, armIdx, c, lo, hi, discOff, discLen, m) ts
    | .base c lo hi => 3 :: (nat ⊗ posExpr ⊗ posExpr).put (c, lo, hi) ts
    | .poolCap r p mode => 4 :: (pool ⊗ readPerm ⊗ poolMode).put (r, p, mode) ts
    | .poolDead r => 5 :: pool.put r ts
    | .reclaim r ty c lo hi m =>
      6 :: (pool ⊗ elemTy pool ⊗ nat ⊗ posExpr ⊗ posExpr ⊗ memPerm).put (r, ty, c, lo, hi, m) ts
    | .brand r => 7 :: nat.put r ts
    | .packCap pid pools pv => 8 :: (nat ⊗ list pool ⊗ nat).put (pid, pools, pv) ts
    | .stackTop depth s => 9 :: (nat ⊗ nat).put (depth, s) ts
    | .stackFrame c lo hi prevDepth paddedBytes align prev next =>
      10 :: (nat ⊗ posExpr ⊗ posExpr ⊗ nat ⊗ nat ⊗ nat ⊗ nat ⊗ nat).put
        (c, lo, hi, prevDepth, paddedBytes, align, prev, next) ts
    | .effect e => 11 :: effectKind.put e ts
    | .feat f => 12 :: isaFeat.put f ts
    | .opaque oid tag p send => 13 :: (nat ⊗ nat ⊗ share ⊗ bool).put (oid, tag, p, send) ts
    | .atomic ty c lo hi p =>
      14 :: (atomicTy pool ⊗ nat ⊗ posExpr ⊗ posExpr ⊗ share).put (ty, c, lo, hi, p) ts
    | .threadHandle hVar fn subst => 15 :: (nat ⊗ nat ⊗ callSubst).put (hVar, fn, subst) ts
  get := dispatch fun
    | 0 => readAs (elemTy pool ⊗ nat ⊗ posExpr ⊗ posExpr ⊗ memPerm)
        (fun (ty, c, lo, hi, m) => .mem ty c lo hi m)
    | 1 => readAs (nat ⊗ posExpr ⊗ posExpr ⊗ memPerm) (fun (c, lo, hi, m) => .pad c lo hi m)
    | 2 => readAs (nat ⊗ nat ⊗ nat ⊗ posExpr ⊗ posExpr ⊗ nat ⊗ nat ⊗ memPerm)
        (fun (tid, armIdx, c, lo, hi, discOff, discLen, m) =>
          .tagTok tid armIdx c lo hi discOff discLen m)
    | 3 => readAs (nat ⊗ posExpr ⊗ posExpr) (fun (c, lo, hi) => .base c lo hi)
    | 4 => readAs (pool ⊗ readPerm ⊗ poolMode) (fun (r, p, mode) => .poolCap r p mode)
    | 5 => readAs pool (fun r => .poolDead r)
    | 6 => readAs (pool ⊗ elemTy pool ⊗ nat ⊗ posExpr ⊗ posExpr ⊗ memPerm)
        (fun (r, ty, c, lo, hi, m) => .reclaim r ty c lo hi m)
    | 7 => readAs nat (fun r => .brand r)
    | 8 => readAs (nat ⊗ list pool ⊗ nat) (fun (pid, pools, pv) => .packCap pid pools pv)
    | 9 => readAs (nat ⊗ nat) (fun (depth, s) => .stackTop depth s)
    | 10 => readAs (nat ⊗ posExpr ⊗ posExpr ⊗ nat ⊗ nat ⊗ nat ⊗ nat ⊗ nat)
        (fun (c, lo, hi, prevDepth, paddedBytes, align, prev, next) =>
          .stackFrame c lo hi prevDepth paddedBytes align prev next)
    | 11 => readAs effectKind (fun e => .effect e)
    | 12 => readAs isaFeat (fun f => .feat f)
    | 13 => readAs (nat ⊗ nat ⊗ share ⊗ bool) (fun (oid, tag, p, send) => .opaque oid tag p send)
    | 14 => readAs (atomicTy pool ⊗ nat ⊗ posExpr ⊗ posExpr ⊗ share)
        (fun (ty, c, lo, hi, p) => .atomic ty c lo hi p)
    | 15 => readAs (nat ⊗ nat ⊗ callSubst) (fun (hVar, fn, subst) => .threadHandle hVar fn subst)
    | _ => fun _ => none

def packArm : Wire PackArm :=
  record (nomQuant ⊗ (list (valTy packPool)) ⊗ (list (valTy packPool)) ⊗ (list (capTy packPool)))
    (fun v => (v.existsQuant, v.valTypes, v.zeroValWits, v.hiddenCaps))
    (fun (existsQuant, valTypes, zeroValWits, hiddenCaps) =>
      .mk existsQuant valTypes zeroValWits hiddenCaps)

def packDecl : Wire PackDecl :=
  record (nat ⊗ packDisc ⊗ nat ⊗ list packArm ⊗ bool ⊗ bool)
    (fun v => (v.poolArity, v.disc, v.slotCount, v.arms, v.isSend, v.isSync))
    (fun (poolArity, disc, slotCount, arms, isSend, isSync) =>
      .mk poolArity disc slotCount arms isSend isSync)

def funcSig : Wire FuncSig :=
  record (funcQuant ⊗ (list (valTy poolRef)) ⊗ (list (capTy poolRef)) ⊗ (list (valTy poolRef)) ⊗
      (list (capTy poolRef)))
    (fun v => (v.quant, v.paramVals, v.paramCaps, v.retVals, v.retCaps))
    (fun (quant, paramVals, paramCaps, retVals, retCaps) => .mk quant paramVals paramCaps retVals retCaps)

def staticDecl : Wire StaticDecl :=
  record (nat ⊗ nat ⊗ elemTy declPool ⊗ list byte ⊗ list staticReloc)
    (fun v => (v.id, v.align, v.elemTy, v.bytes, v.relocs))
    (fun (id, align, elemTy, bytes, relocs) => .mk id align elemTy bytes relocs)

def externDecl : Wire ExternDecl :=
  record (nat ⊗ callConv ⊗ string ⊗ funcSig ⊗ nat)
    (fun v => (v.id, v.cc, v.name, v.sig, v.stackBytes))
    (fun (id, cc, name, sig, stackBytes) => .mk id cc name sig stackBytes)

/-! Operations and narrowing. -/

def pureOp : Wire PureOp where
  put v ts := match v with
    | .const w val => 0 :: (intWidth ⊗ uint64).put (w, val) ts
    | .toWord => 1 :: ts
    | .unop op => 2 :: unOp.put op ts
    | .alu op => 3 :: aluOp.put op ts
    | .divNz isRem isSigned => 4 :: (bool ⊗ bool).put (isRem, isSigned) ts
    | .ptrAddr => 5 :: ts
    | .ptrEq => 6 :: ts
    | .simd op featCaps => 7 :: (simdOp ⊗ list nat).put (op, featCaps) ts
    | .select w => 8 :: intWidth.put w ts
  get := dispatch fun
    | 0 => readAs (intWidth ⊗ uint64) (fun (w, val) => .const w val)
    | 1 => readAs unit (fun _ => .toWord)
    | 2 => readAs unOp (fun op => .unop op)
    | 3 => readAs aluOp (fun op => .alu op)
    | 4 => readAs (bool ⊗ bool) (fun (isRem, isSigned) => .divNz isRem isSigned)
    | 5 => readAs unit (fun _ => .ptrAddr)
    | 6 => readAs unit (fun _ => .ptrEq)
    | 7 => readAs (simdOp ⊗ list nat) (fun (op, featCaps) => .simd op featCaps)
    | 8 => readAs intWidth (fun w => .select w)
    | _ => fun _ => none

def ghostOp : Wire GhostOp where
  put v ts := match v with
    | .castPosVal dst eqReg src sym => 0 :: (nat ⊗ nat ⊗ nat ⊗ bool).put (dst, eqReg, src, sym) ts
    | .castPosCap eqReg sym inCap outCap =>
      1 :: (nat ⊗ bool ⊗ nat ⊗ nat).put (eqReg, sym, inCap, outCap) ts
    | .alignWeaken dst src a => 2 :: (nat ⊗ nat ⊗ nat).put (dst, src, a) ts
    | .alignStep dst alignReg lenReg => 3 :: (nat ⊗ nat ⊗ nat).put (dst, alignReg, lenReg) ts
    | .memSplit inCap outLo outHi lenLo lenHi =>
      4 :: (nat ⊗ nat ⊗ nat ⊗ nat ⊗ nat).put (inCap, outLo, outHi, lenLo, lenHi) ts
    | .joinMem capLo capHi outCap => 5 :: (nat ⊗ nat ⊗ nat).put (capLo, capHi, outCap) ts
    | .splitCap inCap out1 out2 s1 s2 =>
      6 :: (nat ⊗ nat ⊗ nat ⊗ share ⊗ share).put (inCap, out1, out2, s1, s2) ts
    | .joinCap cap1 cap2 outCap => 7 :: (nat ⊗ nat ⊗ nat).put (cap1, cap2, outCap) ts
    | .dupImm inCap out1 out2 => 8 :: (nat ⊗ nat ⊗ nat).put (inCap, out1, out2) ts
    | .dropImm inCap => 9 :: nat.put inCap ts
    | .splitFields inCap one outFields outPads =>
      10 :: (nat ⊗ nat ⊗ list nat ⊗ list nat).put (inCap, one, outFields, outPads) ts
    | .joinFields tid c m inFields inPads one outCap pools =>
      11 :: (nat ⊗ nat ⊗ memPerm ⊗ list nat ⊗ list nat ⊗ nat ⊗ nat ⊗ list poolRef).put
        (tid, c, m, inFields, inPads, one, outCap, pools) ts
    | .splitUninitVariant tid armIdx inCap one outTag outFields outPads =>
      12 :: (nat ⊗ nat ⊗ nat ⊗ nat ⊗ nat ⊗ list nat ⊗ list nat).put
        (tid, armIdx, inCap, one, outTag, outFields, outPads) ts
    | .dropTag inTag outTag => 13 :: (nat ⊗ nat).put (inTag, outTag) ts
    | .joinVariant tid armIdx c m inTag inFields inPads one outCap pools =>
      14 :: (nat ⊗ nat ⊗ nat ⊗ memPerm ⊗ nat ⊗ list nat ⊗ list nat ⊗ nat ⊗ nat ⊗ list poolRef).put
        (tid, armIdx, c, m, inTag, inFields, inPads, one, outCap, pools) ts
    | .padUninit inCap outCap => 15 :: (nat ⊗ nat).put (inCap, outCap) ts
    | .uninitPad inCap outCap m => 16 :: (nat ⊗ nat ⊗ memPerm).put (inCap, outCap, m) ts
    | .dropMem inCap outCap => 17 :: (nat ⊗ nat).put (inCap, outCap) ts
    | .emptyMem toShare inCap outCap => 18 :: (bool ⊗ nat ⊗ nat).put (toShare, inCap, outCap) ts
    | .castMem targetTy dstPtr ptr alignR lenR inCap outCap =>
      19 :: (elemTy poolRef ⊗ nat ⊗ nat ⊗ nat ⊗ nat ⊗ nat ⊗ nat).put
        (targetTy, dstPtr, ptr, alignR, lenR, inCap, outCap) ts
    | .uncastMem dstPtr ptr caps => 20 :: (nat ⊗ nat ⊗ (option (nat ⊗ nat))).put (dstPtr, ptr, caps) ts
    | .brandNew r outCap => 21 :: (nat ⊗ nat).put (r, outCap) ts
    | .dropBrand cv => 22 :: nat.put cv ts
    | .poolNew r outCap mode => 23 :: (nat ⊗ nat ⊗ poolMode).put (r, outCap, mode) ts
    | .staticCap outCap => 24 :: nat.put outCap ts
    | .deposit dstPtr poolCap ptr memCap outReclaim =>
      25 :: (nat ⊗ nat ⊗ nat ⊗ nat ⊗ nat).put (dstPtr, poolCap, ptr, memCap, outReclaim) ts
    | .reclaimUninit poolCap memCap outReclaim =>
      26 :: (nat ⊗ nat ⊗ nat).put (poolCap, memCap, outReclaim) ts
    | .joinReclaim capLo capHi outCap => 27 :: (nat ⊗ nat ⊗ nat).put (capLo, capHi, outCap) ts
    | .reclaimSplit inCap outLo outHi lenLo lenHi =>
      28 :: (nat ⊗ nat ⊗ nat ⊗ nat ⊗ nat).put (inCap, outLo, outHi, lenLo, lenHi) ts
    | .poolDestroy poolCap outDead => 29 :: (nat ⊗ nat).put (poolCap, outDead) ts
    | .redeem deadCap reclaimCap outMem => 30 :: (nat ⊗ nat ⊗ nat).put (deadCap, reclaimCap, outMem) ts
    | .promoteAtomic ptr one src tgtPool dst =>
      31 :: (nat ⊗ nat ⊗ nat ⊗ option nat ⊗ nat).put (ptr, one, src, tgtPool, dst) ts
    | .demoteAtomic ptr one src tgtPool dst =>
      32 :: (nat ⊗ nat ⊗ nat ⊗ option nat ⊗ nat).put (ptr, one, src, tgtPool, dst) ts
  get := dispatch fun
    | 0 => readAs (nat ⊗ nat ⊗ nat ⊗ bool) (fun (dst, eqReg, src, sym) => .castPosVal dst eqReg src sym)
    | 1 => readAs (nat ⊗ bool ⊗ nat ⊗ nat)
        (fun (eqReg, sym, inCap, outCap) => .castPosCap eqReg sym inCap outCap)
    | 2 => readAs (nat ⊗ nat ⊗ nat) (fun (dst, src, a) => .alignWeaken dst src a)
    | 3 => readAs (nat ⊗ nat ⊗ nat) (fun (dst, alignReg, lenReg) => .alignStep dst alignReg lenReg)
    | 4 => readAs (nat ⊗ nat ⊗ nat ⊗ nat ⊗ nat)
        (fun (inCap, outLo, outHi, lenLo, lenHi) => .memSplit inCap outLo outHi lenLo lenHi)
    | 5 => readAs (nat ⊗ nat ⊗ nat) (fun (capLo, capHi, outCap) => .joinMem capLo capHi outCap)
    | 6 => readAs (nat ⊗ nat ⊗ nat ⊗ share ⊗ share)
        (fun (inCap, out1, out2, s1, s2) => .splitCap inCap out1 out2 s1 s2)
    | 7 => readAs (nat ⊗ nat ⊗ nat) (fun (cap1, cap2, outCap) => .joinCap cap1 cap2 outCap)
    | 8 => readAs (nat ⊗ nat ⊗ nat) (fun (inCap, out1, out2) => .dupImm inCap out1 out2)
    | 9 => readAs nat (fun inCap => .dropImm inCap)
    | 10 => readAs (nat ⊗ nat ⊗ list nat ⊗ list nat)
        (fun (inCap, one, outFields, outPads) => .splitFields inCap one outFields outPads)
    | 11 => readAs (nat ⊗ nat ⊗ memPerm ⊗ list nat ⊗ list nat ⊗ nat ⊗ nat ⊗ list poolRef)
        (fun (tid, c, m, inFields, inPads, one, outCap, pools) =>
          .joinFields tid c m inFields inPads one outCap pools)
    | 12 => readAs (nat ⊗ nat ⊗ nat ⊗ nat ⊗ nat ⊗ list nat ⊗ list nat)
        (fun (tid, armIdx, inCap, one, outTag, outFields, outPads) =>
          .splitUninitVariant tid armIdx inCap one outTag outFields outPads)
    | 13 => readAs (nat ⊗ nat) (fun (inTag, outTag) => .dropTag inTag outTag)
    | 14 => readAs (nat ⊗ nat ⊗ nat ⊗ memPerm ⊗ nat ⊗ list nat ⊗ list nat ⊗ nat ⊗ nat ⊗ list poolRef)
        (fun (tid, armIdx, c, m, inTag, inFields, inPads, one, outCap, pools) =>
          .joinVariant tid armIdx c m inTag inFields inPads one outCap pools)
    | 15 => readAs (nat ⊗ nat) (fun (inCap, outCap) => .padUninit inCap outCap)
    | 16 => readAs (nat ⊗ nat ⊗ memPerm) (fun (inCap, outCap, m) => .uninitPad inCap outCap m)
    | 17 => readAs (nat ⊗ nat) (fun (inCap, outCap) => .dropMem inCap outCap)
    | 18 => readAs (bool ⊗ nat ⊗ nat) (fun (toShare, inCap, outCap) => .emptyMem toShare inCap outCap)
    | 19 => readAs (elemTy poolRef ⊗ nat ⊗ nat ⊗ nat ⊗ nat ⊗ nat ⊗ nat)
        (fun (targetTy, dstPtr, ptr, alignR, lenR, inCap, outCap) =>
          .castMem targetTy dstPtr ptr alignR lenR inCap outCap)
    | 20 => readAs (nat ⊗ nat ⊗ (option (nat ⊗ nat)))
        (fun (dstPtr, ptr, caps) => .uncastMem dstPtr ptr caps)
    | 21 => readAs (nat ⊗ nat) (fun (r, outCap) => .brandNew r outCap)
    | 22 => readAs nat (fun cv => .dropBrand cv)
    | 23 => readAs (nat ⊗ nat ⊗ poolMode) (fun (r, outCap, mode) => .poolNew r outCap mode)
    | 24 => readAs nat (fun outCap => .staticCap outCap)
    | 25 => readAs (nat ⊗ nat ⊗ nat ⊗ nat ⊗ nat)
        (fun (dstPtr, poolCap, ptr, memCap, outReclaim) => .deposit dstPtr poolCap ptr memCap outReclaim)
    | 26 => readAs (nat ⊗ nat ⊗ nat)
        (fun (poolCap, memCap, outReclaim) => .reclaimUninit poolCap memCap outReclaim)
    | 27 => readAs (nat ⊗ nat ⊗ nat) (fun (capLo, capHi, outCap) => .joinReclaim capLo capHi outCap)
    | 28 => readAs (nat ⊗ nat ⊗ nat ⊗ nat ⊗ nat)
        (fun (inCap, outLo, outHi, lenLo, lenHi) => .reclaimSplit inCap outLo outHi lenLo lenHi)
    | 29 => readAs (nat ⊗ nat) (fun (poolCap, outDead) => .poolDestroy poolCap outDead)
    | 30 => readAs (nat ⊗ nat ⊗ nat)
        (fun (deadCap, reclaimCap, outMem) => .redeem deadCap reclaimCap outMem)
    | 31 => readAs (nat ⊗ nat ⊗ nat ⊗ option nat ⊗ nat)
        (fun (ptr, one, src, tgtPool, dst) => .promoteAtomic ptr one src tgtPool dst)
    | 32 => readAs (nat ⊗ nat ⊗ nat ⊗ option nat ⊗ nat)
        (fun (ptr, one, src, tgtPool, dst) => .demoteAtomic ptr one src tgtPool dst)
    | _ => fun _ => none

def memOp : Wire MemOp where
  put v ts := match v with
    | .load ptr one cap tgtPools featCap dsts outPack =>
      0 :: (nat ⊗ nat ⊗ nat ⊗ list nat ⊗ option nat ⊗ list nat ⊗ (option (nat ⊗ option nat))).put
        (ptr, one, cap, tgtPools, featCap, dsts, outPack) ts
    | .store ptr one cap tgtPools featCap vals =>
      1 :: (nat ⊗ nat ⊗ nat ⊗ list nat ⊗ option nat ⊗ list nat).put
        (ptr, one, cap, tgtPools, featCap, vals) ts
    | .put ptr one inCap outCap tgtPools featCap vals inPackCap =>
      2 :: (nat ⊗ nat ⊗ nat ⊗ nat ⊗ list nat ⊗ option nat ⊗ list nat ⊗ option nat).put
        (ptr, one, inCap, outCap, tgtPools, featCap, vals, inPackCap) ts
    | .take ptr one inCap outCap tgtPools featCap dsts outPack =>
      3 :: (nat ⊗ nat ⊗ nat ⊗ nat ⊗ list nat ⊗ option nat ⊗ list nat ⊗ (option (nat ⊗ option nat))).put
        (ptr, one, inCap, outCap, tgtPools, featCap, dsts, outPack) ts
    | .putTag tid armIdx ptr one inTag outTag =>
      4 :: (nat ⊗ nat ⊗ nat ⊗ nat ⊗ nat ⊗ nat).put (tid, armIdx, ptr, one, inTag, outTag) ts
    | .mkPack pid pools armIdx pv wits tagDst slotDsts capDst valArgs zeroWitArgs capArgs =>
      5 :: (nat ⊗ list poolRef ⊗ nat ⊗ nat ⊗ existsWits ⊗ option nat ⊗ list nat ⊗ option nat ⊗ list nat ⊗
          list nat ⊗ list nat).put
        (pid, pools, armIdx, pv, wits, tagDst, slotDsts, capDst, valArgs, zeroWitArgs, capArgs) ts
    | .openPack pid pools pv binders slotSrcs capSrc valDsts zeroWitDsts capDsts =>
      6 :: (nat ⊗ list poolRef ⊗ nat ⊗ nomQuant ⊗ list nat ⊗ option nat ⊗ list nat ⊗ list nat ⊗
          list nat).put
        (pid, pools, pv, binders, slotSrcs, capSrc, valDsts, zeroWitDsts, capDsts) ts
    | .splitCut dstLoLen dstHiLen mid cutR lenR =>
      7 :: (nat ⊗ nat ⊗ nat ⊗ nat ⊗ nat).put (dstLoLen, dstHiLen, mid, cutR, lenR) ts
    | .splitIdxPos dstPre dstOne dstPost i0 i1 idxR lenR =>
      8 :: (nat ⊗ nat ⊗ nat ⊗ nat ⊗ nat ⊗ nat ⊗ nat).put (dstPre, dstOne, dstPost, i0, i1, idxR, lenR) ts
    | .lenJoin dst len1 len2 => 9 :: (nat ⊗ nat ⊗ nat).put (dst, len1, len2) ts
    | .lenBytes dst stride lenR => 10 :: (nat ⊗ nat ⊗ nat).put (dst, stride, lenR) ts
    | .oneLen dst oneR => 11 :: (nat ⊗ nat).put (dst, oneR) ts
    | .zeroLen dst stride anchorR useHi =>
      12 :: (nat ⊗ nat ⊗ nat ⊗ bool).put (dst, stride, anchorR, useHi) ts
    | .ptrSplit dstLo dstHi stride ptr lenLo lenHi =>
      13 :: (nat ⊗ nat ⊗ nat ⊗ nat ⊗ nat ⊗ nat).put (dstLo, dstHi, stride, ptr, lenLo, lenHi) ts
    | .ptrJoin dst ptrLo ptrHi => 14 :: (nat ⊗ nat ⊗ nat).put (dst, ptrLo, ptrHi) ts
    | .ptrField dstPtr dstOne tid armIdx fieldIdx ptr one =>
      15 :: (nat ⊗ nat ⊗ nat ⊗ nat ⊗ nat ⊗ nat ⊗ nat).put
        (dstPtr, dstOne, tid, armIdx, fieldIdx, ptr, one) ts
    | .pushStack bytes align c lo hi sNext dstLen dstPtr dstAlign inTop outTop outFrame outMem =>
      16 :: (nat ⊗ nat ⊗ nat ⊗ nat ⊗ nat ⊗ nat ⊗ nat ⊗ nat ⊗ nat ⊗ nat ⊗ nat ⊗ nat ⊗ nat).put
        (bytes, align, c, lo, hi, sNext, dstLen, dstPtr, dstAlign, inTop, outTop, outFrame, outMem) ts
    | .popStack ptr inTop inFrame inMem outTop =>
      17 :: (nat ⊗ nat ⊗ nat ⊗ nat ⊗ nat).put (ptr, inTop, inFrame, inMem, outTop) ts
    | .freeCell ptr baseCap memCap => 18 :: (nat ⊗ nat ⊗ nat).put (ptr, baseCap, memCap) ts
    | .staticPtr dstPtr dstLen lo hi staticId =>
      19 :: (nat ⊗ nat ⊗ nat ⊗ nat ⊗ nat).put (dstPtr, dstLen, lo, hi, staticId) ts
    | .mkFnPtr dst fid sid => 20 :: (nat ⊗ nat ⊗ nat).put (dst, fid, sid) ts
    | .mkClosure dst sid envPoolIdx cellPtr cellOne poolCap extraPools =>
      21 :: (nat ⊗ nat ⊗ nat ⊗ nat ⊗ nat ⊗ nat ⊗ (list (poolRef ⊗ nat))).put
        (dst, sid, envPoolIdx, cellPtr, cellOne, poolCap, extraPools) ts
  get := dispatch fun
    | 0 => readAs (nat ⊗ nat ⊗ nat ⊗ list nat ⊗ option nat ⊗ list nat ⊗ (option (nat ⊗ option nat)))
        (fun (ptr, one, cap, tgtPools, featCap, dsts, outPack) =>
          .load ptr one cap tgtPools featCap dsts outPack)
    | 1 => readAs (nat ⊗ nat ⊗ nat ⊗ list nat ⊗ option nat ⊗ list nat)
        (fun (ptr, one, cap, tgtPools, featCap, vals) => .store ptr one cap tgtPools featCap vals)
    | 2 => readAs (nat ⊗ nat ⊗ nat ⊗ nat ⊗ list nat ⊗ option nat ⊗ list nat ⊗ option nat)
        (fun (ptr, one, inCap, outCap, tgtPools, featCap, vals, inPackCap) =>
          .put ptr one inCap outCap tgtPools featCap vals inPackCap)
    | 3 => readAs (nat ⊗ nat ⊗ nat ⊗ nat ⊗ list nat ⊗ option nat ⊗ list nat ⊗ (option (nat ⊗ option nat)))
        (fun (ptr, one, inCap, outCap, tgtPools, featCap, dsts, outPack) =>
          .take ptr one inCap outCap tgtPools featCap dsts outPack)
    | 4 => readAs (nat ⊗ nat ⊗ nat ⊗ nat ⊗ nat ⊗ nat)
        (fun (tid, armIdx, ptr, one, inTag, outTag) => .putTag tid armIdx ptr one inTag outTag)
    | 5 => readAs (nat ⊗ list poolRef ⊗ nat ⊗ nat ⊗ existsWits ⊗ option nat ⊗ list nat ⊗ option nat ⊗
          list nat ⊗ list nat ⊗ list nat)
        (fun (pid, pools, armIdx, pv, wits, tagDst, slotDsts, capDst, valArgs, zeroWitArgs, capArgs) =>
          .mkPack pid pools armIdx pv wits tagDst slotDsts capDst valArgs zeroWitArgs capArgs)
    | 6 => readAs (nat ⊗ list poolRef ⊗ nat ⊗ nomQuant ⊗ list nat ⊗ option nat ⊗ list nat ⊗ list nat ⊗
          list nat)
        (fun (pid, pools, pv, binders, slotSrcs, capSrc, valDsts, zeroWitDsts, capDsts) =>
          .openPack pid pools pv binders slotSrcs capSrc valDsts zeroWitDsts capDsts)
    | 7 => readAs (nat ⊗ nat ⊗ nat ⊗ nat ⊗ nat)
        (fun (dstLoLen, dstHiLen, mid, cutR, lenR) => .splitCut dstLoLen dstHiLen mid cutR lenR)
    | 8 => readAs (nat ⊗ nat ⊗ nat ⊗ nat ⊗ nat ⊗ nat ⊗ nat)
        (fun (dstPre, dstOne, dstPost, i0, i1, idxR, lenR) =>
          .splitIdxPos dstPre dstOne dstPost i0 i1 idxR lenR)
    | 9 => readAs (nat ⊗ nat ⊗ nat) (fun (dst, len1, len2) => .lenJoin dst len1 len2)
    | 10 => readAs (nat ⊗ nat ⊗ nat) (fun (dst, stride, lenR) => .lenBytes dst stride lenR)
    | 11 => readAs (nat ⊗ nat) (fun (dst, oneR) => .oneLen dst oneR)
    | 12 => readAs (nat ⊗ nat ⊗ nat ⊗ bool)
        (fun (dst, stride, anchorR, useHi) => .zeroLen dst stride anchorR useHi)
    | 13 => readAs (nat ⊗ nat ⊗ nat ⊗ nat ⊗ nat ⊗ nat)
        (fun (dstLo, dstHi, stride, ptr, lenLo, lenHi) => .ptrSplit dstLo dstHi stride ptr lenLo lenHi)
    | 14 => readAs (nat ⊗ nat ⊗ nat) (fun (dst, ptrLo, ptrHi) => .ptrJoin dst ptrLo ptrHi)
    | 15 => readAs (nat ⊗ nat ⊗ nat ⊗ nat ⊗ nat ⊗ nat ⊗ nat)
        (fun (dstPtr, dstOne, tid, armIdx, fieldIdx, ptr, one) =>
          .ptrField dstPtr dstOne tid armIdx fieldIdx ptr one)
    | 16 => readAs (nat ⊗ nat ⊗ nat ⊗ nat ⊗ nat ⊗ nat ⊗ nat ⊗ nat ⊗ nat ⊗ nat ⊗ nat ⊗ nat ⊗ nat)
        (fun (bytes, align, c, lo, hi, sNext, dstLen, dstPtr, dstAlign, inTop, outTop, outFrame,
            outMem) =>
          .pushStack bytes align c lo hi sNext dstLen dstPtr dstAlign inTop outTop outFrame outMem)
    | 17 => readAs (nat ⊗ nat ⊗ nat ⊗ nat ⊗ nat)
        (fun (ptr, inTop, inFrame, inMem, outTop) => .popStack ptr inTop inFrame inMem outTop)
    | 18 => readAs (nat ⊗ nat ⊗ nat) (fun (ptr, baseCap, memCap) => .freeCell ptr baseCap memCap)
    | 19 => readAs (nat ⊗ nat ⊗ nat ⊗ nat ⊗ nat)
        (fun (dstPtr, dstLen, lo, hi, staticId) => .staticPtr dstPtr dstLen lo hi staticId)
    | 20 => readAs (nat ⊗ nat ⊗ nat) (fun (dst, fid, sid) => .mkFnPtr dst fid sid)
    | 21 => readAs (nat ⊗ nat ⊗ nat ⊗ nat ⊗ nat ⊗ nat ⊗ (list (poolRef ⊗ nat)))
        (fun (dst, sid, envPoolIdx, cellPtr, cellOne, poolCap, extraPools) =>
          .mkClosure dst sid envPoolIdx cellPtr cellOne poolCap extraPools)
    | _ => fun _ => none

def fenceKind : Wire FenceKind where
  put v ts := match v with
    | .compiler => 0 :: ts
    | .mem kind scope => 1 :: (syncFenceKind ⊗ syncScope).put (kind, scope) ts
    | .globalExpedited => 2 :: ts
  get := dispatch fun
    | 0 => readAs unit (fun _ => .compiler)
    | 1 => readAs (syncFenceKind ⊗ syncScope) (fun (kind, scope) => .mem kind scope)
    | 2 => readAs unit (fun _ => .globalExpedited)
    | _ => fun _ => none

def effectOp : Wire EffectOp where
  put v ts := match v with
    | .ioEmit val ioCap => 0 :: (nat ⊗ nat).put (val, ioCap) ts
    | .mmioLoad dst w addr mmioCap => 1 :: (nat ⊗ intWidth ⊗ nat ⊗ nat).put (dst, w, addr, mmioCap) ts
    | .mmioStore w addr val mmioCap => 2 :: (intWidth ⊗ nat ⊗ nat ⊗ nat).put (w, addr, val, mmioCap) ts
    | .atomicLoad ty ord scope ptr one cap syncCap tgtPool featCap dsts outPack =>
      3 :: (atomicTy poolRef ⊗ syncOrder ⊗ syncScope ⊗ nat ⊗ nat ⊗ nat ⊗ nat ⊗ option nat ⊗ option nat ⊗
          list nat ⊗ option nat).put
        (ty, ord, scope, ptr, one, cap, syncCap, tgtPool, featCap, dsts, outPack) ts
    | .atomicStore ty ord scope ptr one vals cap syncCap tgtPool featCap =>
      4 :: (atomicTy poolRef ⊗ syncOrder ⊗ syncScope ⊗ nat ⊗ nat ⊗ list nat ⊗ nat ⊗ nat ⊗ option nat ⊗
          option nat).put
        (ty, ord, scope, ptr, one, vals, cap, syncCap, tgtPool, featCap) ts
    | .atomicRmw op w ord scope ptr one val dstOld cap syncCap =>
      5 :: (atomicRmwOp ⊗ intWidth ⊗ syncOrder ⊗ syncScope ⊗ nat ⊗ nat ⊗ nat ⊗ option nat ⊗ nat ⊗ nat).put
        (op, w, ord, scope, ptr, one, val, dstOld, cap, syncCap) ts
    | .atomicCas ty isWeak succOrd failOrd scope ptr one exp des dstOld dstOk cap syncCap tgtPool featCap
        outPack =>
      6 :: (atomicTy poolRef ⊗ bool ⊗ syncOrder ⊗ syncOrder ⊗ syncScope ⊗ nat ⊗ nat ⊗ list nat ⊗
          list nat ⊗ list nat ⊗ nat ⊗ nat ⊗ nat ⊗ option nat ⊗ option nat ⊗ option nat).put
        (ty, isWeak, succOrd, failOrd, scope, ptr, one, exp, des, dstOld, dstOk, cap, syncCap, tgtPool,
          featCap, outPack) ts
    | .fence kind syncCap upgradeSrcs upgradeDsts =>
      7 :: (fenceKind ⊗ nat ⊗ list nat ⊗ list nat).put (kind, syncCap, upgradeSrcs, upgradeDsts) ts
    | .atomicWaitEq w ptr one exp cap syncCap =>
      8 :: (intWidth ⊗ nat ⊗ nat ⊗ nat ⊗ nat ⊗ nat).put (w, ptr, one, exp, cap, syncCap) ts
    | .cpuRelax syncCap => 9 :: nat.put syncCap ts
  get := dispatch fun
    | 0 => readAs (nat ⊗ nat) (fun (val, ioCap) => .ioEmit val ioCap)
    | 1 => readAs (nat ⊗ intWidth ⊗ nat ⊗ nat)
        (fun (dst, w, addr, mmioCap) => .mmioLoad dst w addr mmioCap)
    | 2 => readAs (intWidth ⊗ nat ⊗ nat ⊗ nat)
        (fun (w, addr, val, mmioCap) => .mmioStore w addr val mmioCap)
    | 3 => readAs (atomicTy poolRef ⊗ syncOrder ⊗ syncScope ⊗ nat ⊗ nat ⊗ nat ⊗ nat ⊗ option nat ⊗
          option nat ⊗ list nat ⊗ option nat)
        (fun (ty, ord, scope, ptr, one, cap, syncCap, tgtPool, featCap, dsts, outPack) =>
          .atomicLoad ty ord scope ptr one cap syncCap tgtPool featCap dsts outPack)
    | 4 => readAs (atomicTy poolRef ⊗ syncOrder ⊗ syncScope ⊗ nat ⊗ nat ⊗ list nat ⊗ nat ⊗ nat ⊗
          option nat ⊗ option nat)
        (fun (ty, ord, scope, ptr, one, vals, cap, syncCap, tgtPool, featCap) =>
          .atomicStore ty ord scope ptr one vals cap syncCap tgtPool featCap)
    | 5 => readAs (atomicRmwOp ⊗ intWidth ⊗ syncOrder ⊗ syncScope ⊗ nat ⊗ nat ⊗ nat ⊗ option nat ⊗ nat ⊗
          nat)
        (fun (op, w, ord, scope, ptr, one, val, dstOld, cap, syncCap) =>
          .atomicRmw op w ord scope ptr one val dstOld cap syncCap)
    | 6 => readAs (atomicTy poolRef ⊗ bool ⊗ syncOrder ⊗ syncOrder ⊗ syncScope ⊗ nat ⊗ nat ⊗ list nat ⊗
          list nat ⊗ list nat ⊗ nat ⊗ nat ⊗ nat ⊗ option nat ⊗ option nat ⊗ option nat)
        (fun (ty, isWeak, succOrd, failOrd, scope, ptr, one, exp, des, dstOld, dstOk, cap, syncCap,
            tgtPool, featCap, outPack) =>
          .atomicCas ty isWeak succOrd failOrd scope ptr one exp des dstOld dstOk cap syncCap tgtPool
            featCap outPack)
    | 7 => readAs (fenceKind ⊗ nat ⊗ list nat ⊗ list nat)
        (fun (kind, syncCap, upgradeSrcs, upgradeDsts) => .fence kind syncCap upgradeSrcs upgradeDsts)
    | 8 => readAs (intWidth ⊗ nat ⊗ nat ⊗ nat ⊗ nat ⊗ nat)
        (fun (w, ptr, one, exp, cap, syncCap) => .atomicWaitEq w ptr one exp cap syncCap)
    | 9 => readAs nat (fun syncCap => .cpuRelax syncCap)
    | _ => fun _ => none

def instr : Wire Instr where
  put v ts := match v with
    | .pure op args dst => 0 :: (pureOp ⊗ list nat ⊗ nat).put (op, args, dst) ts
    | .ghost op => 1 :: ghostOp.put op ts
    | .mem op => 2 :: memOp.put op ts
    | .effect op => 3 :: effectOp.put op ts
  get := dispatch fun
    | 0 => readAs (pureOp ⊗ list nat ⊗ nat) (fun (op, args, dst) => .pure op args dst)
    | 1 => readAs ghostOp (fun op => .ghost op)
    | 2 => readAs memOp (fun op => .mem op)
    | 3 => readAs effectOp (fun op => .effect op)
    | _ => fun _ => none

def matchArmSpec : Wire MatchArmSpec :=
  record (nat ⊗ list nat ⊗ list nat)
    (fun v => (v.outTag, v.outFields, v.outPads))
    (fun (outTag, outFields, outPads) => .mk outTag outFields outPads)

def matchArmSpecs : Wire MatchArmSpecs where
  put v ts := match v with
    | .cell arms => 0 :: (list matchArmSpec).put arms ts
    | .pool arms => 1 :: (list (list (nat ⊗ nat))).put arms ts
  get := dispatch fun
    | 0 => readAs (list matchArmSpec) (fun arms => .cell arms)
    | 1 => readAs (list (list (nat ⊗ nat))) (fun arms => .pool arms)
    | _ => fun _ => none

def openPackArmSpec : Wire OpenPackArmSpec :=
  record (nomQuant ⊗ list nat ⊗ list nat ⊗ list nat)
    (fun v => (v.binders, v.valDsts, v.zeroWitDsts, v.capDsts))
    (fun (binders, valDsts, zeroWitDsts, capDsts) => .mk binders valDsts zeroWitDsts capDsts)

def narrowCond : Wire NarrowCond where
  put v ts := match v with
    | .brSwitch scrut numArms => 0 :: (nat ⊗ nat).put (scrut, numArms) ts
    | .brNz src dstNz => 1 :: (nat ⊗ nat).put (src, dstNz) ts
    | .brLt val len dstIdx => 2 :: (nat ⊗ nat ⊗ nat).put (val, len, dstIdx) ts
    | .brLe val len dstCut => 3 :: (nat ⊗ nat ⊗ nat).put (val, len, dstCut) ts
    | .brUnconsLen len mid dstEq dstOne dstTail =>
      4 :: (nat ⊗ nat ⊗ nat ⊗ nat ⊗ nat).put (len, mid, dstEq, dstOne, dstTail) ts
    | .brTakeBytes len k mid dstOne dstTail =>
      5 :: (nat ⊗ nat ⊗ nat ⊗ nat ⊗ nat).put (len, k, mid, dstOne, dstTail) ts
    | .brLtIdx i j len p0 p1 dstPre dstOne dstPost dstRemIdx =>
      6 :: (nat ⊗ nat ⊗ nat ⊗ nat ⊗ nat ⊗ nat ⊗ nat ⊗ nat ⊗ nat).put
        (i, j, len, p0, p1, dstPre, dstOne, dstPost, dstRemIdx) ts
    | .brAdj ptr1 len1 ptr2 dstEq => 7 :: (nat ⊗ nat ⊗ nat ⊗ nat).put (ptr1, len1, ptr2, dstEq) ts
    | .brAligned ptr a dstAlign => 8 :: (nat ⊗ nat ⊗ nat).put (ptr, a, dstAlign) ts
    | .brDivLen len stride dstLen => 9 :: (nat ⊗ nat ⊗ nat).put (len, stride, dstLen) ts
    | .brPoolCastPod targetTy ptr len dstPtr dstLen =>
      10 :: (elemTy poolRef ⊗ nat ⊗ nat ⊗ nat ⊗ nat).put (targetTy, ptr, len, dstPtr, dstLen) ts
    | .brAllocCell bytes alignReg minAlign c lo hi dstLen dstPtr dstAlign memCap baseCap =>
      11 :: (nat ⊗ nat ⊗ nat ⊗ nat ⊗ nat ⊗ nat ⊗ nat ⊗ nat ⊗ nat ⊗ nat ⊗ nat).put
        (bytes, alignReg, minAlign, c, lo, hi, dstLen, dstPtr, dstAlign, memCap, baseCap) ts
    | .brMatch tid ptr one cap armSpecs =>
      12 :: (nat ⊗ nat ⊗ nat ⊗ nat ⊗ matchArmSpecs).put (tid, ptr, one, cap, armSpecs) ts
    | .brOpenPack pid pools pv tagSrc slotSrcs capSrc armSpecs =>
      13 :: (nat ⊗ list poolRef ⊗ nat ⊗ option nat ⊗ list nat ⊗ option nat ⊗ list openPackArmSpec).put
        (pid, pools, pv, tagSrc, slotSrcs, capSrc, armSpecs) ts
    | .brSpawn fn argVals argCaps syncCap hVar dstId handle subst =>
      14 :: (nat ⊗ list nat ⊗ list nat ⊗ nat ⊗ nat ⊗ nat ⊗ nat ⊗ callSubst).put
        (fn, argVals, argCaps, syncCap, hVar, dstId, handle, subst) ts
    | .brHasFeat f dstCap => 15 :: (isaFeat ⊗ nat).put (f, dstCap) ts
  get := dispatch fun
    | 0 => readAs (nat ⊗ nat) (fun (scrut, numArms) => .brSwitch scrut numArms)
    | 1 => readAs (nat ⊗ nat) (fun (src, dstNz) => .brNz src dstNz)
    | 2 => readAs (nat ⊗ nat ⊗ nat) (fun (val, len, dstIdx) => .brLt val len dstIdx)
    | 3 => readAs (nat ⊗ nat ⊗ nat) (fun (val, len, dstCut) => .brLe val len dstCut)
    | 4 => readAs (nat ⊗ nat ⊗ nat ⊗ nat ⊗ nat)
        (fun (len, mid, dstEq, dstOne, dstTail) => .brUnconsLen len mid dstEq dstOne dstTail)
    | 5 => readAs (nat ⊗ nat ⊗ nat ⊗ nat ⊗ nat)
        (fun (len, k, mid, dstOne, dstTail) => .brTakeBytes len k mid dstOne dstTail)
    | 6 => readAs (nat ⊗ nat ⊗ nat ⊗ nat ⊗ nat ⊗ nat ⊗ nat ⊗ nat ⊗ nat)
        (fun (i, j, len, p0, p1, dstPre, dstOne, dstPost, dstRemIdx) =>
          .brLtIdx i j len p0 p1 dstPre dstOne dstPost dstRemIdx)
    | 7 => readAs (nat ⊗ nat ⊗ nat ⊗ nat) (fun (ptr1, len1, ptr2, dstEq) => .brAdj ptr1 len1 ptr2 dstEq)
    | 8 => readAs (nat ⊗ nat ⊗ nat) (fun (ptr, a, dstAlign) => .brAligned ptr a dstAlign)
    | 9 => readAs (nat ⊗ nat ⊗ nat) (fun (len, stride, dstLen) => .brDivLen len stride dstLen)
    | 10 => readAs (elemTy poolRef ⊗ nat ⊗ nat ⊗ nat ⊗ nat)
        (fun (targetTy, ptr, len, dstPtr, dstLen) => .brPoolCastPod targetTy ptr len dstPtr dstLen)
    | 11 => readAs (nat ⊗ nat ⊗ nat ⊗ nat ⊗ nat ⊗ nat ⊗ nat ⊗ nat ⊗ nat ⊗ nat ⊗ nat)
        (fun (bytes, alignReg, minAlign, c, lo, hi, dstLen, dstPtr, dstAlign, memCap, baseCap) =>
          .brAllocCell bytes alignReg minAlign c lo hi dstLen dstPtr dstAlign memCap baseCap)
    | 12 => readAs (nat ⊗ nat ⊗ nat ⊗ nat ⊗ matchArmSpecs)
        (fun (tid, ptr, one, cap, armSpecs) => .brMatch tid ptr one cap armSpecs)
    | 13 => readAs (nat ⊗ list poolRef ⊗ nat ⊗ option nat ⊗ list nat ⊗ option nat ⊗ list openPackArmSpec)
        (fun (pid, pools, pv, tagSrc, slotSrcs, capSrc, armSpecs) =>
          .brOpenPack pid pools pv tagSrc slotSrcs capSrc armSpecs)
    | 14 => readAs (nat ⊗ list nat ⊗ list nat ⊗ nat ⊗ nat ⊗ nat ⊗ nat ⊗ callSubst)
        (fun (fn, argVals, argCaps, syncCap, hVar, dstId, handle, subst) =>
          .brSpawn fn argVals argCaps syncCap hVar dstId handle subst)
    | 15 => readAs (isaFeat ⊗ nat) (fun (f, dstCap) => .brHasFeat f dstCap)
    | _ => fun _ => none

def callTarget : Wire CallTarget where
  put v ts := match v with
    | .direct fn => 0 :: nat.put fn ts
    | .indirect fnReg => 1 :: nat.put fnReg ts
    | .closure clReg => 2 :: nat.put clReg ts
    | .extern id => 3 :: nat.put id ts
  get := dispatch fun
    | 0 => readAs nat (fun fn => .direct fn)
    | 1 => readAs nat (fun fnReg => .indirect fnReg)
    | 2 => readAs nat (fun clReg => .closure clReg)
    | 3 => readAs nat (fun id => .extern id)
    | _ => fun _ => none

/-! Each recursive edge passes a constructor byte. A single bound for
the entire file suffices, even for nested lists of branch arms. -/

mutual
  def putTree : Expr → Bytes → Bytes
    | .step i next, ts => 0 :: instr.put i (putTree next ts)
    | .call target args caps outVals outCaps subst fresh next, ts =>
      1 :: (callTarget ⊗ list nat ⊗ list nat ⊗ list nat ⊗ list nat ⊗ callSubst ⊗ nomQuant).put
        (target, args, caps, outVals, outCaps, subst, fresh) (putTree next ts)
    | .threadJoin tid handle outVals outCaps fresh next, ts =>
      2 :: (nat ⊗ nat ⊗ list nat ⊗ list nat ⊗ nomQuant).put
        (tid, handle, outVals, outCaps, fresh) (putTree next ts)
    | .jp j paramVals paramCaps ex joinBody cont, ts =>
      3 :: (nat ⊗ list (nat ⊗ valTy poolRef) ⊗ list (nat ⊗ capTy poolRef) ⊗ nomQuant).put
        (j, paramVals, paramCaps, ex) (putTree joinBody (putTree cont ts))
    | .loop initVals initCaps initWits paramVals paramCaps ex body, ts =>
      4 :: (list nat ⊗ list nat ⊗ existsWits ⊗ list (nat ⊗ valTy poolRef) ⊗
          list (nat ⊗ capTy poolRef) ⊗ nomQuant).put
        (initVals, initCaps, initWits, paramVals, paramCaps, ex) (putTree body ts)
    | .branch cond arms, ts => 5 :: narrowCond.put cond (putVarNat arms.length (putForest arms ts))
    | .jmp j argVals argCaps wits, ts =>
      6 :: (nat ⊗ list nat ⊗ list nat ⊗ existsWits).put (j, argVals, argCaps, wits) ts
    | .contLoop nextVals nextCaps wits, ts =>
      7 :: (list nat ⊗ list nat ⊗ existsWits).put (nextVals, nextCaps, wits) ts
    | .tailCall target args caps subst wits, ts =>
      8 :: (callTarget ⊗ list nat ⊗ list nat ⊗ callSubst ⊗ existsWits).put
        (target, args, caps, subst, wits) ts
    | .ret vals caps wits, ts => 9 :: (list nat ⊗ list nat ⊗ existsWits).put (vals, caps, wits) ts
    | .exit code exitCap, ts => 10 :: (nat ⊗ nat).put (code, exitCap) ts
    | .trap tauCap, ts => 11 :: nat.put tauCap ts

  def putForest : List Expr → Bytes → Bytes
    | [], ts => ts
    | x :: xs, ts => putTree x (putForest xs ts)
end

def treeCases (tree : Wire Expr) : Nat → Reader Expr
    | 0 => readAs (instr ⊗ tree) (fun (i, next) => .step i next)
    | 1 => readAs (callTarget ⊗ list nat ⊗ list nat ⊗ list nat ⊗ list nat ⊗ callSubst ⊗ nomQuant ⊗ tree)
        (fun (target, args, caps, outVals, outCaps, subst, fresh, next) =>
          .call target args caps outVals outCaps subst fresh next)
    | 2 => readAs (nat ⊗ nat ⊗ list nat ⊗ list nat ⊗ nomQuant ⊗ tree)
        (fun (tid, handle, outVals, outCaps, fresh, next) =>
          .threadJoin tid handle outVals outCaps fresh next)
    | 3 => readAs (nat ⊗ (list (nat ⊗ valTy poolRef)) ⊗ (list (nat ⊗ capTy poolRef)) ⊗ nomQuant ⊗ tree ⊗
          tree)
        (fun (j, paramVals, paramCaps, ex, joinBody, cont) => .jp j paramVals paramCaps ex joinBody cont)
    | 4 => readAs (list nat ⊗ list nat ⊗ existsWits ⊗ (list (nat ⊗ valTy poolRef)) ⊗ (list (nat ⊗
          capTy poolRef)) ⊗ nomQuant ⊗ tree)
        (fun (initVals, initCaps, initWits, paramVals, paramCaps, ex, body) =>
          .loop initVals initCaps initWits paramVals paramCaps ex body)
    | 5 => readAs (narrowCond ⊗ list tree) (fun (cond, arms) => .branch cond arms)
    | 6 => readAs (nat ⊗ list nat ⊗ list nat ⊗ existsWits)
        (fun (j, argVals, argCaps, wits) => .jmp j argVals argCaps wits)
    | 7 => readAs (list nat ⊗ list nat ⊗ existsWits)
        (fun (nextVals, nextCaps, wits) => .contLoop nextVals nextCaps wits)
    | 8 => readAs (callTarget ⊗ list nat ⊗ list nat ⊗ callSubst ⊗ existsWits)
        (fun (target, args, caps, subst, wits) => .tailCall target args caps subst wits)
    | 9 => readAs (list nat ⊗ list nat ⊗ existsWits) (fun (vals, caps, wits) => .ret vals caps wits)
    | 10 => readAs (nat ⊗ nat) (fun (code, exitCap) => .exit code exitCap)
    | 11 => readAs nat (fun tauCap => .trap tauCap)
    | _ => fun _ => none

def getTree : Nat → Reader Expr
  | 0, _ => none
  | k+1, bs => dispatch (treeCases ⟨putTree, getTree k⟩) bs

def tree (k : Nat) : Wire Expr := ⟨putTree, getTree k⟩

/-! Function and program envelopes. -/

def func (tree : Wire Expr) : Wire Func :=
  record (nat ⊗ callConv ⊗ funcQuant ⊗ (list (nat ⊗ valTy poolRef)) ⊗ (list (nat ⊗ capTy poolRef)) ⊗
      (list (valTy poolRef)) ⊗ (list (capTy poolRef)) ⊗ tree ⊗ nat ⊗ nat ⊗ nat)
    (fun v =>
      (v.id, v.cc, v.quant, v.paramVals, v.paramCaps, v.retVals, v.retCaps, v.body, v.numVals, v.numCaps,
        v.numPacks))
    (fun (id, cc, quant, paramVals, paramCaps, retVals, retCaps, body, numVals, numCaps, numPacks) =>
      .mk id cc quant paramVals paramCaps retVals retCaps body numVals numCaps numPacks)

def moduleIface : Wire ModuleIface :=
  record ((list (string ⊗ nat ⊗ callConv ⊗ funcSig)) ⊗ (list (string ⊗ nat ⊗ callConv ⊗ funcSig)) ⊗
      (list (nat ⊗ containerLayout)) ⊗ (list (nat ⊗ packDecl)) ⊗ (list (nat ⊗ funcSig)))
    (fun v => (v.exports, v.imports, v.schema, v.packs, v.sigs))
    (fun (exports, imports, schema, packs, sigs) => .mk exports imports schema packs sigs)

/-- Bit 7 of the version byte selects the 32-bit word geometry. -/
def version : Wire WordWidth :=
  refineWire byte (fun | .w32 => 0x81 | .w64 => 1) fun b =>
    if b = 1 then some .w64 else if b = 0x81 then some .w32 else none

def prog (tree : Wire Expr) : Wire Prog :=
  record (version ⊗ (list (nat ⊗ containerLayout)) ⊗ (list (nat ⊗ packDecl)) ⊗ (list (nat ⊗ funcSig)) ⊗
      list staticDecl ⊗ list externDecl ⊗ (list (func tree)) ⊗ nat ⊗ bool ⊗ bool ⊗ bool ⊗
      option moduleIface)
    (fun v =>
      (v.wordWidth, v.schema, v.packs, v.sigs, v.statics, v.externs, v.funcs, v.main, v.hasTau, v.hasRec, v.hasExtern,
        v.iface))
    (fun (ww, schema, packs, sigs, statics, externs, funcs, main, hasTau, hasRec, hasExtern, iface) =>
      .mk schema packs sigs statics externs funcs main hasTau hasRec hasExtern iface ww)

def magic : Bytes := [0x4c, 0x49, 0x52, 0x42]
def header : Bytes := magic ++ [1]

-- Only the reader of a tree uses fuel. The writer is independent of it.
def encodeProgList (p : Prog) : Bytes := magic ++ (prog (tree 0)).put p []

def decodeProgList (bs : Bytes) : Except String Prog :=
  if bs.take 4 = magic then
    let body := bs.drop 4
    match (prog (tree body.length)).get body with
    | some (p, []) => .ok p
    | some (_, _ :: _) => .error "trailing LIRB bytes"
    | none => .error "invalid or truncated LIRB program"
  else .error "expected LIRB version 1"

def isLirb (bs : ByteArray) : Bool :=
  if h : 5 ≤ bs.size then
    let atByte (i : Nat) (hi : i < 5) := (bs.get i (Nat.lt_of_lt_of_le hi h)).toNat
    atByte 0 (by decide) == 0x4c && atByte 1 (by decide) == 0x49 &&
    atByte 2 (by decide) == 0x52 && atByte 3 (by decide) == 0x42 &&
    (atByte 4 (by decide) == 1 || atByte 4 (by decide) == 0x81)
  else false

def encodeProg (p : Prog) : ByteArray := ⟨(encodeProgList p).toArray⟩

def decodeProg (bs : ByteArray) : Except String Prog := decodeProgList bs.data.toList

end LambekSpec.CodecBin
