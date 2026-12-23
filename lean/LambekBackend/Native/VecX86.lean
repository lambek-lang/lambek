import LambekBackend.EncodeX86

/-! Canonical register and indexed memory x86-64 templates. XMM, YMM and ZMM views share their
allocation identity. Restricted widths carry erased evidence so every inhabitant
has exactly one encoding. Scalar counts exclude masked aliases. SIMD controls retain all eight bits. -/
namespace LambekBackend
open LambekSpec X86

inductive AluImmOp where
  | add | or | and | sub | xor
deriving DecidableEq, Repr

def AluImmOp.digit : AluImmOp → Nat
  | .add => 0 | .or => 1 | .and => 4 | .sub => 5 | .xor => 6

abbrev ShiftImmOp := X86.Shift
deriving instance DecidableEq, Repr for X86.Shift, X86.Scale

inductive Bmi2ShiftOp where
  | shlx | sarx | shrx
deriving DecidableEq, Repr

private def Bmi2ShiftOp.pp : Bmi2ShiftOp → Nat
  | .shlx => 1 | .sarx => 2 | .shrx => 3

inductive VecX86Instr where
  | cpuid
  | bmi2Shift (op : Bmi2ShiftOp) (w : IntWidth) (dst src cnt : X86Reg)
      (hw : w = .u32 ∨ w = .u64 := by simp)
  | loadMemSib (w : IntWidth) (dst base idx : X86Reg) (scale : Scale) (disp : UInt32)
      (h : idx ≠ .rsp := by decide)
  | storeMemSib (w : IntWidth) (base idx : X86Reg) (scale : Scale) (disp : UInt32) (src : X86Reg)
      (h : idx ≠ .rsp := by decide)
  | loadSseSib (dst : X86Xmm) (base idx : X86Reg) (scale : Scale) (disp : UInt32)
      (h : idx ≠ .rsp := by decide)
  | storeSseSib (base idx : X86Reg) (scale : Scale) (disp : UInt32) (src : X86Xmm)
      (h : idx ≠ .rsp := by decide)
  | loadVecSib (wide : Bool) (dst : X86Xmm) (base idx : X86Reg) (scale : Scale) (disp : UInt32)
      (h : idx ≠ .rsp := by decide)
  | storeVecSib (wide : Bool) (base idx : X86Reg) (scale : Scale) (disp : UInt32) (src : X86Xmm)
      (h : idx ≠ .rsp := by decide)
  | loadVecSib512 (dst : X86Xmm) (base idx : X86Reg) (scale : Scale) (disp : UInt32)
      (h : idx ≠ .rsp := by decide)
  | storeVecSib512 (base idx : X86Reg) (scale : Scale) (disp : UInt32) (src : X86Xmm)
      (h : idx ≠ .rsp := by decide)
  | imulImm64 (dst src : X86Reg) (imm : UInt32)
  | mul64NoPush (src : X86Reg)
  | vpshufd128 (dst src : X86Xmm) (imm : UInt8)
  | vpsrldq128 (dst src : X86Xmm) (imm : UInt8)
  | vpadd128 (w : IntWidth) (dst lhs rhs : X86Xmm)
  | vpinsrd (dst src : X86Xmm) (r : X86Reg) (lane : UInt8)
  | vpinsrq (dst src : X86Xmm) (r : X86Reg) (lane : UInt8)
  | vmovqFromXmm (dst : X86Reg) (src : X86Xmm)
  | vmovqToXmm (dst : X86Xmm) (src : X86Reg)
  | xor32 (dst : X86Reg)
  | movImm32 (dst : X86Reg) (imm : UInt32)
  /-- The bit pattern of the signed 32-bit operand, sign-extended by the CPU. -/
  | aluImm64 (op : AluImmOp) (dst : X86Reg) (imm : UInt32)
  | andImm32 (dst : X86Reg) (imm : UInt32)
  | shiftImm (op : ShiftImmOp) (w : IntWidth) (dst : X86Reg) (imm : UInt8)
      (h : w = .u32 ∨ w = .u64 := by decide) (hi : imm.toNat < w.bitWidth := by decide)
  | btImm (src : X86Reg) (imm : UInt8) (h : imm.toNat < 64 := by decide)
  | testImm32 (src : X86Reg) (imm : UInt32)
  | pinsrd (dst : X86Xmm) (src : X86Reg) (imm : UInt8)
  | pinsrq (dst : X86Xmm) (src : X86Reg) (imm : UInt8)
  | psrldq (dst : X86Xmm) (imm : UInt8)
  | vpunpcklbw (dst src1 src2 : X86Xmm)
  | vpunpckhbw (dst src1 src2 : X86Xmm)
  | vpunpckldq (dst src1 src2 : X86Xmm)
  | vpshufd (dst src : X86Xmm) (imm : UInt8)
  | vpsraImm (w : IntWidth) (dst src : X86Xmm) (imm : UInt8)
      (h : w = .u16 ∨ w = .u32 := by decide)
  | vpsrlImm (w : IntWidth) (dst src : X86Xmm) (imm : UInt8)
      (h : w = .u16 ∨ w = .u32 := by decide)
  | vpsllImm (w : IntWidth) (dst src : X86Xmm) (imm : UInt8)
      (h : w = .u16 ∨ w = .u32 := by decide)
  | vinserti128 (dst src1 src2 : X86Xmm) (imm : UInt8)
  | vextracti128 (dst src : X86Xmm) (imm : UInt8)
  | vpalignr (dst src1 src2 : X86Xmm) (imm : UInt8)
  | cmov (w : IntWidth) (cc : CondCode) (dst src : X86Reg)
      (h : w = .u32 ∨ w = .u64 := by decide)
  | padd (w : IntWidth) (dst src : X86Xmm)
  | psub (w : IntWidth) (dst src : X86Xmm)
  | pmullw (dst src : X86Xmm)
  | pmulhuw (dst src : X86Xmm)
  | pmulhw (dst src : X86Xmm)
  | pmaddwd (dst src : X86Xmm)
  | paddusb (dst src : X86Xmm)
  | paddusw (dst src : X86Xmm)
  | psubusb (dst src : X86Xmm)
  | psubusw (dst src : X86Xmm)
  | paddsb (dst src : X86Xmm)
  | paddsw (dst src : X86Xmm)
  | psubsb (dst src : X86Xmm)
  | psubsw (dst src : X86Xmm)
  | pand (dst src : X86Xmm)
  | pandn (dst src : X86Xmm)
  | por (dst src : X86Xmm)
  | pxor (dst src : X86Xmm)
  | pcmpeq (w : IntWidth) (dst src : X86Xmm) (h : w ≠ .u64 := by decide)
  | pcmpgt (w : IntWidth) (dst src : X86Xmm) (h : w ≠ .u64 := by decide)
  | pminub (dst src : X86Xmm)
  | pmaxub (dst src : X86Xmm)
  | pminsw (dst src : X86Xmm)
  | pmaxsw (dst src : X86Xmm)
  | psadbw (dst src : X86Xmm)
  | punpcklbw (dst src : X86Xmm)
  | punpckhbw (dst src : X86Xmm)
  | punpcklwd (dst src : X86Xmm)
  | punpckhwd (dst src : X86Xmm)
  | punpckldq (dst src : X86Xmm)
  | punpckhdq (dst src : X86Xmm)
  | packuswb (dst src : X86Xmm)
  | packsswb (dst src : X86Xmm)
  | packssdw (dst src : X86Xmm)
  | psllImm (w : IntWidth) (dst : X86Xmm) (imm : UInt8) (h : w ≠ .u8 := by decide)
  | psrlImm (w : IntWidth) (dst : X86Xmm) (imm : UInt8) (h : w ≠ .u8 := by decide)
  | psraImm (w : IntWidth) (dst : X86Xmm) (imm : UInt8)
      (h : w = .u16 ∨ w = .u32 := by decide)
  | pshufd (dst src : X86Xmm) (imm : UInt8)
  | movqToXmm (dst : X86Xmm) (src : X86Reg)
  | movqFromXmm (dst : X86Reg) (src : X86Xmm)
  | pmovmskb (dst : X86Reg) (src : X86Xmm)
  | pshufb (dst src : X86Xmm)
  | pmulld (dst src : X86Xmm)
  | pcmpeqq (dst src : X86Xmm)
  | palignr (dst src : X86Xmm) (imm : UInt8)
  | pclmulqdq (dst src : X86Xmm) (imm : UInt8)
  | vpadd (w : IntWidth) (dst src1 src2 : X86Xmm)
  | vpsub (w : IntWidth) (dst src1 src2 : X86Xmm)
  | vpand (dst src1 src2 : X86Xmm)
  | vpandn (dst src1 src2 : X86Xmm)
  | vpor (dst src1 src2 : X86Xmm)
  | vpxor (dst src1 src2 : X86Xmm)
  | vpcmpeq (w : IntWidth) (dst src1 src2 : X86Xmm)
  | vpmaddwd (dst src1 src2 : X86Xmm)
  | vpsubusw (dst src1 src2 : X86Xmm)
  | vpaddusw (dst src1 src2 : X86Xmm)
  | vpmovmskb (dst : X86Reg) (src : X86Xmm)
  | vpshufb (dst src1 src2 : X86Xmm)
  | vpbroadcastb (dst src : X86Xmm)
  | vpbroadcastw (dst src : X86Xmm)
  | vpbroadcastd (dst src : X86Xmm)
  | vpbroadcastq (dst src : X86Xmm)
  | vperm2i128 (dst src1 src2 : X86Xmm) (imm : UInt8)
  | vpclmulqdq (dst src1 src2 : X86Xmm) (imm : UInt8)
  | vpadd512 (w : IntWidth) (dst src1 src2 : X86Xmm)
  | vpsub512 (w : IntWidth) (dst src1 src2 : X86Xmm)
  | vpandd512 (dst src1 src2 : X86Xmm)
  | vpandnd512 (dst src1 src2 : X86Xmm)
  | vpord512 (dst src1 src2 : X86Xmm)
  | vpxord512 (dst src1 src2 : X86Xmm)
  | vpbroadcastb512 (dst src : X86Xmm)
  | vpbroadcastw512 (dst src : X86Xmm)
  | vpbroadcastd512 (dst src : X86Xmm)
  | vpbroadcastq512 (dst src : X86Xmm)
  | vinserti64x4 (dst src1 src2 : X86Xmm) (imm : UInt8)
  | vextracti64x4 (dst src : X86Xmm) (imm : UInt8)
  | vpclmulqdq512 (dst src1 src2 : X86Xmm) (imm : UInt8)
  | vpdpbusd512 (acc unsignedBytes signedBytes : X86Xmm)
  | vzeroupper
deriving Repr

/-- VEX.W=0, no index. Inputs are register numbers before inversion.
Pass zero for an unused source to encode the reserved field as 1111. -/
def vex3 (L : Bool) (map pp r b vvvv : Nat) : Bytes :=
  [0xc4, UInt8.ofNat (0xe0 - 128*(r/8) - 32*(b/8) + map),
    UInt8.ofNat (8*(15-vvvv) + (if L then 4 else 0) + pp)]

/-- Unmasked EVEX.512 within the low 16 registers. R, X and B are
inverted, R' and V' stay set. Zero encodes an absent index or vvvv. -/
def evex4Sib (W : Bool) (map pp r idx b vvvv : Nat) : Bytes :=
  [0x62, UInt8.ofNat (0xf0 - 128*(r/8) - 64*(idx/8) - 32*(b/8) + map),
    UInt8.ofNat ((if W then 128 else 0) + 8*(15-vvvv) + 4 + pp), 0x48]

def evex4 (W : Bool) (map pp r b vvvv : Nat) : Bytes :=
  evex4Sib W map pp r 0 b vvvv

namespace VecX86

private inductive Map where
  | base | x38 | x3a

private def Map.code : Map → Nat
  | .base => 1 | .x38 => 2 | .x3a => 3

private def Map.escape : Map → Bytes
  | .base => [] | .x38 => [0x38] | .x3a => [0x3a]

private def legacy (simd wide : Bool) (m : Map) (op : UInt8) (r b : Nat) (tail : Bytes) : Bytes :=
  (if simd then [0x66] else []) ++ rex wide r 0 b ++ [0x0f] ++ m.escape ++ [op, mr 3 r b] ++ tail

private def sse (op : UInt8) (d s : X86Xmm) : Bytes :=
  legacy true false .base op d.encoding s.encoding []

private def avx (m : Map) (op : UInt8) (r v b : Nat) (tail : Bytes) : Bytes :=
  vex3 true m.code 1 r b v ++ [op, mr 3 r b] ++ tail

private def evex (W : Bool) (m : Map) (op : UInt8) (r v b : X86Xmm) (tail : Bytes) : Bytes :=
  evex4 W m.code 1 r.encoding b.encoding v.encoding ++ [op, mr 3 r.encoding b.encoding] ++ tail

private def ymm (op : UInt8) (d a b : X86Xmm) : Bytes :=
  avx .base op d.encoding a.encoding b.encoding []

private def extend8 (i : UInt8) : UInt32 :=
  UInt32.ofNat (if i.toNat < 128 then i.toNat else 0xffffff00 + i.toNat)

-- Use Nat equality for the sign-extension test.
private def short (i : UInt32) := (extend8 (UInt8.ofNat i.toNat)).toNat == i.toNat

-- Full-vector EVEX disp8 is a signed count of 64-byte tuples.
-- Round-trip the candidate in UInt32 so negative offsets work too.
private def dispByte (n : Nat) (d : UInt32) := UInt8.ofNat (d.toNat / n)
private def dispValue (n : Nat) (i : UInt8) := UInt32.ofNat ((extend8 i).toNat * n)

-- Match X86.address, including the mandatory displacement for RBP/R13.
private def sibMode (n : Nat) (b : X86Reg) (d : UInt32) : Nat :=
  if d.toNat == 0 && b.encoding % 8 != 5 then 0 else if dispValue n (dispByte n d) == d then 1 else 2

private def sibTail (n r : Nat) (b x : X86Reg) (sc : Scale) (d : UInt32) : Bytes :=
  let m := sibMode n b d
  mr m r 4 :: mr sc.bits x.encoding b.encoding ::
    (if m == 0 then [] else if m == 1 then [dispByte n d] else encodeBytesNat 4 d.toNat)

private def sibHead (store : Bool) (w : IntWidth) (r x b : Nat) : Bytes :=
  let op := if store then Op.store else match w with
    | .u8 | .u16 => .zx
    | .u32 | .u64 => .mov
  op.head w r x b false

-- Inverted R/X/B bits. VMOVDQU uses map 0F, pp=F3, vvvv=1111.
private def vexExt (map r x b : Nat) : UInt8 :=
  UInt8.ofNat (0xe0 - 128*(r/8) - 64*(x/8) - 32*(b/8) + map)

private def sseHead (op : UInt8) (r x b : Nat) : Bytes :=
  0xf3 :: (rex false r x b ++ [0x0f,op])

private def vecSib (wide : Bool) (op : UInt8) (r : Nat) (b x : X86Reg) (sc : Scale)
    (disp : UInt32) : Bytes :=
  0xc4 :: vexExt 1 r x.encoding b.encoding :: (if wide then 0x7e else 0x7a) :: op ::
    sibTail 1 r b x sc disp

private def vecSib512 (op : UInt8) (r : X86Xmm) (b x : X86Reg) (sc : Scale)
    (disp : UInt32) : Bytes :=
  evex4Sib false 1 2 r.encoding x.encoding b.encoding 0 ++
    op :: sibTail 64 r.encoding b x sc disp

private def avx128 (wide : Bool) (m : Map) (op : UInt8) (r v b : Nat) (tail : Bytes) : Bytes :=
  0xc4 :: vexExt m.code r 0 b :: UInt8.ofNat ((if wide then 128 else 0) + 8*(15-v) + 1) ::
    op :: mr 3 r b :: tail

private def group (wide : Bool) (op : UInt8) (digit : Nat) (d : X86Reg) (tail : Bytes) :=
  rex wide 0 0 d.encoding ++ [op, mr 3 digit d.encoding] ++ tail

private def shiftOp (w : IntWidth) (h : w ≠ .u8) : UInt8 :=
  match w with
  | .u8 => False.elim (h rfl)
  | .u16 => 0x71 | .u32 => 0x72 | .u64 => 0x73

end VecX86
open VecX86

def encodeVecX86 : VecX86Instr → Bytes
  | .cpuid => [0x0f,0xa2]
  | .bmi2Shift op w d s c _ =>
    let wide := if w == .u64 then 128 else 0
    [0xc4, vexExt 2 d.encoding 0 s.encoding, UInt8.ofNat (wide + 8*(15-c.encoding) + op.pp),
      0xf7, mr 3 d.encoding s.encoding]
  | .loadMemSib w r b x sc d _ =>
    sibHead false w r.encoding x.encoding b.encoding ++ sibTail 1 r.encoding b x sc d
  | .storeMemSib w b x sc d r _ =>
    sibHead true w r.encoding x.encoding b.encoding ++ sibTail 1 r.encoding b x sc d
  | .loadSseSib r b x sc d _ =>
    sseHead 0x6f r.encoding x.encoding b.encoding ++ sibTail 1 r.encoding b x sc d
  | .storeSseSib b x sc d r _ =>
    sseHead 0x7f r.encoding x.encoding b.encoding ++ sibTail 1 r.encoding b x sc d
  | .loadVecSib wide r b x sc d _ => vecSib wide 0x6f r.encoding b x sc d
  | .storeVecSib wide b x sc d r _ => vecSib wide 0x7f r.encoding b x sc d
  | .loadVecSib512 r b x sc d _ => vecSib512 0x6f r b x sc d
  | .storeVecSib512 b x sc d r _ => vecSib512 0x7f r b x sc d
  | .imulImm64 d s i => rex true d.encoding 0 s.encoding ++
      [0x69, mr 3 d.encoding s.encoding] ++ encodeBytesNat 4 i.toNat
  | .mul64NoPush s => (Atom.group .mul s).bytes
  | .vpshufd128 d s i => avx128 false .base 0x70 d.encoding 0 s.encoding [i]
  | .vpsrldq128 d s i => avx128 false .base 0x73 3 d.encoding s.encoding [i]
  | .vpadd128 .u8 d a b => avx128 false .base 0xfc d.encoding a.encoding b.encoding []
  | .vpadd128 .u16 d a b => avx128 false .base 0xfd d.encoding a.encoding b.encoding []
  | .vpadd128 .u32 d a b => avx128 false .base 0xfe d.encoding a.encoding b.encoding []
  | .vpadd128 .u64 d a b => avx128 false .base 0xd4 d.encoding a.encoding b.encoding []
  | .vpinsrd d s r i => avx128 false .x3a 0x22 d.encoding s.encoding r.encoding [i]
  | .vpinsrq d s r i => avx128 true .x3a 0x22 d.encoding s.encoding r.encoding [i]
  | .vmovqFromXmm d s => avx128 true .base 0x7e s.encoding 0 d.encoding []
  | .vmovqToXmm d s => avx128 true .base 0x6e d.encoding 0 s.encoding []
  | .xor32 d => rex false d.encoding 0 d.encoding ++ [0x31, mr 3 d.encoding d.encoding]
  | .movImm32 d i =>
    rex false 0 0 d.encoding ++ UInt8.ofNat (0xb8 + d.encoding%8) :: encodeBytesNat 4 i.toNat
  | .aluImm64 op d i =>
    if short i then group true 0x83 op.digit d [UInt8.ofNat i.toNat]
    else group true 0x81 op.digit d (encodeBytesNat 4 i.toNat)
  | .andImm32 d i => group false 0x81 4 d (encodeBytesNat 4 i.toNat)
  | .shiftImm op w d i _ _ => group (decide (w = .u64)) 0xc1 op.digit d [i]
  | .btImm s i _ => legacy false true .base 0xba 4 s.encoding [i]
  | .testImm32 s i => group false 0xf7 0 s (encodeBytesNat 4 i.toNat)
  | .pinsrd d s i => legacy true false .x3a 0x22 d.encoding s.encoding [i]
  | .pinsrq d s i => legacy true true .x3a 0x22 d.encoding s.encoding [i]
  | .psrldq d i => legacy true false .base 0x73 3 d.encoding [i]
  | .vpunpcklbw d a b => ymm 0x60 d a b
  | .vpunpckhbw d a b => ymm 0x68 d a b
  | .vpunpckldq d a b => ymm 0x62 d a b
  | .vpshufd d s i => avx .base 0x70 d.encoding 0 s.encoding [i]
  -- Group /4 (/2, /6), destination in VEX.vvvv, source in ModRM.r/m.
  | .vpsraImm w d s i h =>
    avx .base (shiftOp w (by rcases h with rfl|rfl <;> decide)) 4 d.encoding s.encoding [i]
  | .vpsrlImm w d s i h =>
    avx .base (shiftOp w (by rcases h with rfl|rfl <;> decide)) 2 d.encoding s.encoding [i]
  | .vpsllImm w d s i h =>
    avx .base (shiftOp w (by rcases h with rfl|rfl <;> decide)) 6 d.encoding s.encoding [i]
  | .vinserti128 d a b i => avx .x3a 0x38 d.encoding a.encoding b.encoding [i]
  | .vextracti128 d s i => avx .x3a 0x39 s.encoding 0 d.encoding [i]
  | .vpalignr d a b i => avx .x3a 0x0f d.encoding a.encoding b.encoding [i]
  | .cmov w cc d s _ =>
    legacy false (decide (w = .u64)) .base (UInt8.ofNat (0x40 + ccBits cc)) d.encoding s.encoding []
  | .padd .u8 d s => sse 0xfc d s
  | .padd .u16 d s => sse 0xfd d s
  | .padd .u32 d s => sse 0xfe d s
  | .padd .u64 d s => sse 0xd4 d s
  | .psub .u8 d s => sse 0xf8 d s
  | .psub .u16 d s => sse 0xf9 d s
  | .psub .u32 d s => sse 0xfa d s
  | .psub .u64 d s => sse 0xfb d s
  | .pmullw d s => sse 0xd5 d s
  | .pmulhuw d s => sse 0xe4 d s
  | .pmulhw d s => sse 0xe5 d s
  | .pmaddwd d s => sse 0xf5 d s
  | .paddusb d s => sse 0xdc d s
  | .paddusw d s => sse 0xdd d s
  | .psubusb d s => sse 0xd8 d s
  | .psubusw d s => sse 0xd9 d s
  | .paddsb d s => sse 0xec d s
  | .paddsw d s => sse 0xed d s
  | .psubsb d s => sse 0xe8 d s
  | .psubsw d s => sse 0xe9 d s
  | .pand d s => sse 0xdb d s
  | .pandn d s => sse 0xdf d s
  | .por d s => sse 0xeb d s
  | .pxor d s => sse 0xef d s
  | .pcmpeq .u8 d s _ => sse 0x74 d s
  | .pcmpeq .u16 d s _ => sse 0x75 d s
  | .pcmpeq .u32 d s _ => sse 0x76 d s
  | .pcmpgt .u8 d s _ => sse 0x64 d s
  | .pcmpgt .u16 d s _ => sse 0x65 d s
  | .pcmpgt .u32 d s _ => sse 0x66 d s
  | .pminub d s => sse 0xda d s
  | .pmaxub d s => sse 0xde d s
  | .pminsw d s => sse 0xea d s
  | .pmaxsw d s => sse 0xee d s
  | .psadbw d s => sse 0xf6 d s
  | .punpcklbw d s => sse 0x60 d s
  | .punpckhbw d s => sse 0x68 d s
  | .punpcklwd d s => sse 0x61 d s
  | .punpckhwd d s => sse 0x69 d s
  | .punpckldq d s => sse 0x62 d s
  | .punpckhdq d s => sse 0x6a d s
  | .packuswb d s => sse 0x67 d s
  | .packsswb d s => sse 0x63 d s
  | .packssdw d s => sse 0x6b d s
  | .pcmpeq .u64 _ _ h | .pcmpgt .u64 _ _ h => False.elim (h rfl)
  | .psllImm w d i h => legacy true false .base (shiftOp w h) 6 d.encoding [i]
  | .psrlImm w d i h => legacy true false .base (shiftOp w h) 2 d.encoding [i]
  | .psraImm w d i h =>
    legacy true false .base (shiftOp w (by rcases h with rfl|rfl <;> decide)) 4 d.encoding [i]
  | .pshufd d s i => legacy true false .base 0x70 d.encoding s.encoding [i]
  | .movqToXmm d s => legacy true true .base 0x6e d.encoding s.encoding []
  | .movqFromXmm d s => legacy true true .base 0x7e s.encoding d.encoding []
  | .pmovmskb d s => legacy true false .base 0xd7 d.encoding s.encoding []
  | .pshufb d s => legacy true false .x38 0x00 d.encoding s.encoding []
  | .pmulld d s => legacy true false .x38 0x40 d.encoding s.encoding []
  | .pcmpeqq d s => legacy true false .x38 0x29 d.encoding s.encoding []
  | .palignr d s i => legacy true false .x3a 0x0f d.encoding s.encoding [i]
  | .pclmulqdq d s i => legacy true false .x3a 0x44 d.encoding s.encoding [i]
  | .vpadd .u8 d a b => ymm 0xfc d a b
  | .vpadd .u16 d a b => ymm 0xfd d a b
  | .vpadd .u32 d a b => ymm 0xfe d a b
  | .vpadd .u64 d a b => ymm 0xd4 d a b
  | .vpsub .u8 d a b => ymm 0xf8 d a b
  | .vpsub .u16 d a b => ymm 0xf9 d a b
  | .vpsub .u32 d a b => ymm 0xfa d a b
  | .vpsub .u64 d a b => ymm 0xfb d a b
  | .vpand d a b => ymm 0xdb d a b
  | .vpandn d a b => ymm 0xdf d a b
  | .vpor d a b => ymm 0xeb d a b
  | .vpxor d a b => ymm 0xef d a b
  | .vpcmpeq .u8 d a b => ymm 0x74 d a b
  | .vpcmpeq .u16 d a b => ymm 0x75 d a b
  | .vpcmpeq .u32 d a b => ymm 0x76 d a b
  | .vpmaddwd d a b => ymm 0xf5 d a b
  | .vpsubusw d a b => ymm 0xd9 d a b
  | .vpaddusw d a b => ymm 0xdd d a b
  | .vpcmpeq .u64 d a b => avx .x38 0x29 d.encoding a.encoding b.encoding []
  | .vpshufb d a b => avx .x38 0x00 d.encoding a.encoding b.encoding []
  | .vpmovmskb d s => avx .base 0xd7 d.encoding 0 s.encoding []
  | .vpbroadcastb d s => avx .x38 0x78 d.encoding 0 s.encoding []
  | .vpbroadcastw d s => avx .x38 0x79 d.encoding 0 s.encoding []
  | .vpbroadcastd d s => avx .x38 0x58 d.encoding 0 s.encoding []
  | .vpbroadcastq d s => avx .x38 0x59 d.encoding 0 s.encoding []
  | .vperm2i128 d a b i => avx .x3a 0x46 d.encoding a.encoding b.encoding [i]
  | .vpclmulqdq d a b i => avx .x3a 0x44 d.encoding a.encoding b.encoding [i]
  | .vpadd512 .u8 d a s => evex false .base 0xfc d a s []
  | .vpadd512 .u16 d a s => evex false .base 0xfd d a s []
  | .vpadd512 .u32 d a s => evex false .base 0xfe d a s []
  | .vpadd512 .u64 d a s => evex true .base 0xd4 d a s []
  | .vpsub512 .u8 d a s => evex false .base 0xf8 d a s []
  | .vpsub512 .u16 d a s => evex false .base 0xf9 d a s []
  | .vpsub512 .u32 d a s => evex false .base 0xfa d a s []
  | .vpsub512 .u64 d a s => evex true .base 0xfb d a s []
  | .vpandd512 d a s => evex false .base 0xdb d a s []
  | .vpandnd512 d a s => evex false .base 0xdf d a s []
  | .vpord512 d a s => evex false .base 0xeb d a s []
  | .vpxord512 d a s => evex false .base 0xef d a s []
  | .vpbroadcastb512 d s => evex false .x38 0x78 d .xmm0 s []
  | .vpbroadcastw512 d s => evex false .x38 0x79 d .xmm0 s []
  | .vpbroadcastd512 d s => evex false .x38 0x58 d .xmm0 s []
  | .vpbroadcastq512 d s => evex true .x38 0x59 d .xmm0 s []
  | .vinserti64x4 d a s i => evex true .x3a 0x3a d a s [i]
  | .vextracti64x4 s d i => evex true .x3a 0x3b d .xmm0 s [i]
  | .vpclmulqdq512 d a s i => evex false .x3a 0x44 d a s [i]
  | .vpdpbusd512 d a s => evex false .x38 0x50 d a s []
  | .vzeroupper => [0xc5,0xf8,0x77]

namespace VecX86

private abbrev Result := Option (VecX86Instr × Bytes)

private def readCC : Nat → Option CondCode
  | 0x40 => some .overflow | 0x41 => some .noOverflow
  | 0x42 => some .lt | 0x43 => some .ge | 0x44 => some .eq | 0x45 => some .ne
  | 0x46 => some .le | 0x47 => some .gt | 0x48 => some .sign | 0x49 => some .noSign
  | 0x4c => some .slt | 0x4d => some .sge | 0x4e => some .sle | 0x4f => some .sgt
  | _ => none

private def read0F (wide : Bool) (op r b : Nat) (xs : Bytes) : Result := do
  if op = 0xba then
    let i::rest := xs | none
    if h : wide = true ∧ r = 4 ∧ i.toNat < 64 then
      return (.btImm (← X86Reg.ofEncoding b) i h.2.2, rest)
    else none
  else
    let cc ← readCC op
    let d ← X86Reg.ofEncoding r
    let s ← X86Reg.ofEncoding b
    return (if wide then .cmov .u64 cc d s else .cmov .u32 cc d s, xs)

private def readShift (op digit : Nat) (d : X86Xmm) (i : UInt8) : Option VecX86Instr :=
  match op, digit with
  | 0x73, 3 => some (.psrldq d i)
  | 0x71, 6 => some (.psllImm .u16 d i)
  | 0x72, 6 => some (.psllImm .u32 d i)
  | 0x73, 6 => some (.psllImm .u64 d i)
  | 0x71, 2 => some (.psrlImm .u16 d i)
  | 0x72, 2 => some (.psrlImm .u32 d i)
  | 0x73, 2 => some (.psrlImm .u64 d i)
  | 0x71, 4 => some (.psraImm .u16 d i)
  | 0x72, 4 => some (.psraImm .u32 d i)
  | _, _ => none

private def readBinary (d s : X86Xmm) : Nat → Option VecX86Instr
  | 0xfc => some (.padd .u8 d s)
  | 0xfd => some (.padd .u16 d s)
  | 0xfe => some (.padd .u32 d s)
  | 0xd4 => some (.padd .u64 d s)
  | 0xf8 => some (.psub .u8 d s)
  | 0xf9 => some (.psub .u16 d s)
  | 0xfa => some (.psub .u32 d s)
  | 0xfb => some (.psub .u64 d s)
  | 0xd5 => some (.pmullw d s)
  | 0xe4 => some (.pmulhuw d s)
  | 0xe5 => some (.pmulhw d s)
  | 0xf5 => some (.pmaddwd d s)
  | 0xdc => some (.paddusb d s)
  | 0xdd => some (.paddusw d s)
  | 0xd8 => some (.psubusb d s)
  | 0xd9 => some (.psubusw d s)
  | 0xec => some (.paddsb d s)
  | 0xed => some (.paddsw d s)
  | 0xe8 => some (.psubsb d s)
  | 0xe9 => some (.psubsw d s)
  | 0xdb => some (.pand d s)
  | 0xdf => some (.pandn d s)
  | 0xeb => some (.por d s)
  | 0xef => some (.pxor d s)
  | 0x74 => some (.pcmpeq .u8 d s)
  | 0x75 => some (.pcmpeq .u16 d s)
  | 0x76 => some (.pcmpeq .u32 d s)
  | 0x64 => some (.pcmpgt .u8 d s)
  | 0x65 => some (.pcmpgt .u16 d s)
  | 0x66 => some (.pcmpgt .u32 d s)
  | 0xda => some (.pminub d s)
  | 0xde => some (.pmaxub d s)
  | 0xea => some (.pminsw d s)
  | 0xee => some (.pmaxsw d s)
  | 0xf6 => some (.psadbw d s)
  | 0x60 => some (.punpcklbw d s)
  | 0x68 => some (.punpckhbw d s)
  | 0x61 => some (.punpcklwd d s)
  | 0x69 => some (.punpckhwd d s)
  | 0x62 => some (.punpckldq d s)
  | 0x6a => some (.punpckhdq d s)
  | 0x67 => some (.packuswb d s)
  | 0x63 => some (.packsswb d s)
  | 0x6b => some (.packssdw d s)
  | _ => none

private def readPacked (m : Map) (op : Nat) (d s : X86Xmm) (xs : Bytes) : Result := do
  match m, op with
  | .base, 0x70 =>
    let i::rest := xs | none
    return (.pshufd d s i, rest)
  | .base, _ => return (← readBinary d s op, xs)
  | .x38, 0x00 => return (.pshufb d s, xs)
  | .x38, 0x40 => return (.pmulld d s, xs)
  | .x38, 0x29 => return (.pcmpeqq d s, xs)
  | .x3a, 0x0f =>
    let i::rest := xs | none
    return (.palignr d s i, rest)
  | .x3a, 0x44 =>
    let i::rest := xs | none
    return (.pclmulqdq d s i, rest)
  | _, _ => none

private def readSSE (wide : Bool) (m : Map) (op r b : Nat) (xs : Bytes) : Result := do
  match wide, m, op with
  | _, .x3a, 0x22 =>
    let i::rest := xs | none
    let d ← X86Xmm.ofEncoding r
    let s ← X86Reg.ofEncoding b
    return (if wide then .pinsrq d s i else .pinsrd d s i, rest)
  | true, .base, 0x6e => return (.movqToXmm (← X86Xmm.ofEncoding r) (← X86Reg.ofEncoding b), xs)
  | true, .base, 0x7e => return (.movqFromXmm (← X86Reg.ofEncoding b) (← X86Xmm.ofEncoding r), xs)
  | true, _, _ => none
  | false, .base, 0xd7 => return (.pmovmskb (← X86Reg.ofEncoding r) (← X86Xmm.ofEncoding b), xs)
  | false, .base, 0x71 | false, .base, 0x72 | false, .base, 0x73 =>
    let i::rest := xs | none
    return (← readShift op r (← X86Xmm.ofEncoding b) i, rest)
  | false, _, _ => readPacked m op (← X86Xmm.ofEncoding r) (← X86Xmm.ofEncoding b) xs

private def readTernary (d a b : X86Xmm) : Nat → Option VecX86Instr
  | 0x60 => some (.vpunpcklbw d a b)
  | 0x68 => some (.vpunpckhbw d a b)
  | 0x62 => some (.vpunpckldq d a b)
  | 0xfc => some (.vpadd .u8 d a b)
  | 0xfd => some (.vpadd .u16 d a b)
  | 0xfe => some (.vpadd .u32 d a b)
  | 0xd4 => some (.vpadd .u64 d a b)
  | 0xf8 => some (.vpsub .u8 d a b)
  | 0xf9 => some (.vpsub .u16 d a b)
  | 0xfa => some (.vpsub .u32 d a b)
  | 0xfb => some (.vpsub .u64 d a b)
  | 0xdb => some (.vpand d a b)
  | 0xdf => some (.vpandn d a b)
  | 0xeb => some (.vpor d a b)
  | 0xef => some (.vpxor d a b)
  | 0x74 => some (.vpcmpeq .u8 d a b)
  | 0x75 => some (.vpcmpeq .u16 d a b)
  | 0x76 => some (.vpcmpeq .u32 d a b)
  | 0xf5 => some (.vpmaddwd d a b)
  | 0xd9 => some (.vpsubusw d a b)
  | 0xdd => some (.vpaddusw d a b)
  | _ => none

private def readAVX (m : Map) (op r v b : Nat) (xs : Bytes) : Result := do
  let s ← X86Xmm.ofEncoding b
  match m, op with
  | .base, 0x70 =>
    if v != 0 then none else
    let i::rest := xs | none
    return (.vpshufd (← X86Xmm.ofEncoding r) s i, rest)
  | .base, 0x71 | .base, 0x72 =>
    let i::rest := xs | none
    let d ← X86Xmm.ofEncoding v
    match r with
    | 2 => return (if op = 0x71 then .vpsrlImm .u16 d s i else .vpsrlImm .u32 d s i, rest)
    | 4 => return (if op = 0x71 then .vpsraImm .u16 d s i else .vpsraImm .u32 d s i, rest)
    | 6 => return (if op = 0x71 then .vpsllImm .u16 d s i else .vpsllImm .u32 d s i, rest)
    | _ => none
  | .x3a, 0x39 =>
    if v != 0 then none else
    let i::rest := xs | none
    return (.vextracti128 s (← X86Xmm.ofEncoding r) i, rest)
  | .base, 0xd7 =>
    if v != 0 then none else return (.vpmovmskb (← X86Reg.ofEncoding r) s, xs)
  | .x38, 0x78 | .x38, 0x79 | .x38, 0x58 | .x38, 0x59 =>
    if v != 0 then none else
    let d ← X86Xmm.ofEncoding r
    match op with
    | 0x78 => return (.vpbroadcastb d s, xs)
    | 0x79 => return (.vpbroadcastw d s, xs)
    | 0x58 => return (.vpbroadcastd d s, xs)
    | _ => return (.vpbroadcastq d s, xs)
  | _, _ =>
    let d ← X86Xmm.ofEncoding r
    let a ← X86Xmm.ofEncoding v
    match m, op with
    | .base, _ => return (← readTernary d a s op, xs)
    | .x38, 0x29 => return (.vpcmpeq .u64 d a s, xs)
    | .x38, 0x00 => return (.vpshufb d a s, xs)
    | .x3a, 0x38 =>
      let i::rest := xs | none
      return (.vinserti128 d a s i, rest)
    | .x3a, 0x0f =>
      let i::rest := xs | none
      return (.vpalignr d a s i, rest)
    | .x3a, 0x46 =>
      let i::rest := xs | none
      return (.vperm2i128 d a s i, rest)
    | .x3a, 0x44 =>
      let i::rest := xs | none
      return (.vpclmulqdq d a s i, rest)
    | _, _ => none

/-- Only register mode. Group opcodes use the entire extended reg field as
a digit, which also excludes a redundant REX.R. -/
private def registers (r b : Nat) (u : UInt8) : Option (Nat × Nat) :=
  if u.toNat / 8 / 8 == 3 then some (8*r + u.toNat/8%8, 8*b + u.toNat%8)
  else none

private def read32 : Bytes → Option (UInt32 × Bytes)
  | a::b::c::d::xs => some (UInt32.ofNat (decodeBytesNat [a,b,c,d]), xs)
  | _ => none

private def readDisp (n m : Nat) (bs : Bytes) : Option (UInt32 × Bytes) :=
  match m, bs with
  | 0, _ => some (0, bs)
  | 1, i::rest => some (dispValue n i, rest)
  | 2, _ => read32 bs
  | _, _ => none

private def scale : Nat → Scale
  | 0 => .one | 1 => .two | 2 => .four | _ => .eight

private def fields (r b : Nat) (u : UInt8) : Nat × Nat × Nat :=
  (u.toNat/8/8, 8*r + u.toNat/8%8, 8*b + u.toNat%8)

private def readSib (n r x b : Nat) (bs : Bytes) :
    Option (Nat × X86Reg × X86Reg × Scale × UInt32 × Bytes) := do
  let u::v::xs := bs | none
  let (m, reg, rm) := fields r 0 u
  if rm != 4 then failure
  let (sc, idx, base) := fields x b v
  let base ← X86Reg.ofEncoding base
  let idx ← X86Reg.ofEncoding idx
  let (d, rest) ← readDisp n m xs
  if sibMode n base d != m then failure
  return (reg, base, idx, scale sc, d, rest)

private def byteRex (r x b : Nat) : Bool := decide (4 ≤ r) || r/8 != 0 || x != 0 || b != 0

private def readMem (store : Bool) (w : IntWidth) (hasRex : Bool) (r x b : Nat) (bs : Bytes) :
    Result := do
  let (reg, base, idx, sc, d, rest) ← readSib 1 r x b bs
  if store && w == .u8 && hasRex != byteRex reg x b then failure
  let a ← X86Reg.ofEncoding reg
  if h : idx ≠ .rsp then
    return (if store then .storeMemSib w base idx sc d a h else .loadMemSib w a base idx sc d h, rest)
  else none

private inductive VecForm where
  | sse | vex (wide : Bool) | evex

private def readVecMem (form : VecForm) (op r x b : Nat) (bs : Bytes) : Result := do
  let n := match form with | .evex => 64 | _ => 1
  let (reg, base, idx, sc, d, rest) ← readSib n r x b bs
  let a ← X86Xmm.ofEncoding reg
  if h : idx ≠ .rsp then
    match form, op with
    | .sse, 0x6f => return (.loadSseSib a base idx sc d h, rest)
    | .sse, 0x7f => return (.storeSseSib base idx sc d a h, rest)
    | .vex wide, 0x6f => return (.loadVecSib wide a base idx sc d h, rest)
    | .vex wide, 0x7f => return (.storeVecSib wide base idx sc d a h, rest)
    | .evex, 0x6f => return (.loadVecSib512 a base idx sc d h, rest)
    | .evex, 0x7f => return (.storeVecSib512 base idx sc d a h, rest)
    | _, _ => none
  else none

private def readMovdqu : Bytes → Result
  | u::op::xs =>
    if u.toNat == 0x0f then readVecMem .sse op.toNat 0 0 0 xs
    else if 0x41 ≤ u.toNat ∧ u.toNat ≤ 0x47 ∧ op.toNat = 0x0f then do
      let code::rest := xs | none
      readVecMem .sse code.toNat (u.toNat/4%2) (u.toNat/2%2) (u.toNat%2) rest
    else none
  | _ => none

private def readAluOp : Nat → Option AluImmOp
  | 0 => some .add | 1 => some .or | 4 => some .and | 5 => some .sub | 6 => some .xor
  | _ => none

private def readShiftOp : Nat → Option ShiftImmOp
  | 0 => some .rol | 1 => some .ror | 4 => some .shl | 5 => some .shr | 7 => some .sar
  | _ => none

private def readGroup (wide : Bool) (op digit : Nat) (d : X86Reg) (xs : Bytes) : Result := do
  match wide, op with
  | true, 0xf7 => if digit = 4 then return (.mul64NoPush d, xs) else none
  | true, 0x69 =>
    let (i, rest) ← read32 xs
    return (.imulImm64 (← X86Reg.ofEncoding digit) d i, rest)
  | true, 0x83 =>
    let i::rest := xs | none
    return (.aluImm64 (← readAluOp digit) d (extend8 i), rest)
  | true, 0x81 =>
    let (i, rest) ← read32 xs
    if short i then none else return (.aluImm64 (← readAluOp digit) d i, rest)
  | false, 0x81 =>
    let (i, rest) ← read32 xs
    if digit = 4 then return (.andImm32 d i, rest) else none
  | false, 0xf7 =>
    let (i, rest) ← read32 xs
    if digit = 0 then return (.testImm32 d i, rest) else none
  | _, 0xc1 =>
    let i::rest := xs | none
    let kind ← readShiftOp digit
    let w : IntWidth := if wide then .u64 else .u32
    if hi : i.toNat < w.bitWidth then
      return (.shiftImm kind w d i (by unfold w; split <;> decide) hi, rest)
    else none
  | _, _ => none

private def readScalar (wide : Bool) (r b op : Nat) (bs : Bytes) : Result := do
  if 0xb8 ≤ op ∧ op < 0xc0 then
    if wide || r != 0 then none else
    let (i, rest) ← read32 bs
    return (.movImm32 (← X86Reg.ofEncoding (8*b + op%8)) i, rest)
  else
    let u::xs := bs | none
    let (digit, dst) ← registers r b u
    let d ← X86Reg.ofEncoding dst
    if op = 0x31 then
      if !wide && digit == dst then return (.xor32 d, xs) else none
    else readGroup wide op digit d xs

private def readLegacy (simd wide : Bool) (r b : Nat) (m : Map) (op : UInt8) (bs : Bytes) :
    Result := do
  let u::xs := bs | none
  let (d,s) ← registers r b u
  if simd then readSSE wide m op.toNat d s xs else read0F wide op.toNat d s xs

private def escaped (simd wide : Bool) (r x b : Nat) : Bytes → Result
  | op::xs =>
    if !simd && !wide && op.toNat == 0xb6 then readMem false .u8 false r x b xs
    else if !simd && !wide && op.toNat == 0xb7 then readMem false .u16 false r x b xs
    else if x != 0 then none
    else if !simd && !wide && op.toNat == 0xa2 then
      if r == 0 && b == 0 then some (.cpuid,xs) else none
    else if simd && op.toNat == 0x38 then
      match xs with
      | o::ys => readLegacy simd wide r b .x38 o ys
      | [] => none
    else if simd && op.toNat == 0x3a then
      match xs with
      | o::ys => readLegacy simd wide r b .x3a o ys
      | [] => none
    else readLegacy simd wide r b .base op xs
  | [] => none

-- Only a byte store can require a bare REX (SPL/BPL/SIL/DIL).
private def readOp (simd : Bool) (n op : Nat) (xs : Bytes) : Result :=
  let wide := decide (n%16 ≥ 8)
  let r := n/4%2
  let x := n/2%2
  let b := n%2
  if op == 0x88 && !wide && !simd then readMem true .u8 (n != 0) r x b xs
  else if n == 0x40 then none
  else if op == 0x0f then escaped simd wide r x b xs
  else if op == 0x89 && simd && !wide then readMem true .u16 false r x b xs
  else if simd then none
  else if op == 0x89 then readMem true (if wide then .u64 else .u32) false r x b xs
  else if op == 0x8b then readMem false (if wide then .u64 else .u32) false r x b xs
  else if x != 0 then none else readScalar wide r b op xs

private def readRex (simd : Bool) : Bytes → Result
  | u::xs =>
    if u.toNat/16 == 4 then
      match xs with
      | o::ys => readOp simd u.toNat o.toNat ys
      | [] => none
    else readOp simd 0 u.toNat xs
  | [] => none

private def readBmi2 (kind : Bmi2ShiftOp) (wide : Bool) (d s c : Nat) (xs : Bytes) : Result := do
  let w : IntWidth := if wide then .u64 else .u32
  return (.bmi2Shift kind w (← X86Reg.ofEncoding d) (← X86Reg.ofEncoding s)
    (← X86Reg.ofEncoding c) (by unfold w; split <;> decide), xs)

private def read128 (wide : Bool) (m : Map) (op r v b : Nat) (xs : Bytes) : Result := do
  match wide, m, op with
  | _, .x38, 0xf7 => readBmi2 .shlx wide r b v xs
  | _, .x3a, 0x22 =>
    let i::rest := xs | none
    let d ← X86Xmm.ofEncoding r
    let a ← X86Xmm.ofEncoding v
    let s ← X86Reg.ofEncoding b
    return (if wide then .vpinsrq d a s i else .vpinsrd d a s i, rest)
  | true, .base, 0x6e =>
    if v != 0 then none else return (.vmovqToXmm (← X86Xmm.ofEncoding r) (← X86Reg.ofEncoding b), xs)
  | true, .base, 0x7e =>
    if v != 0 then none else return (.vmovqFromXmm (← X86Reg.ofEncoding b) (← X86Xmm.ofEncoding r), xs)
  | false, .base, 0x70 =>
    if v != 0 then failure
    let i::rest := xs | none
    return (.vpshufd128 (← X86Xmm.ofEncoding r) (← X86Xmm.ofEncoding b) i, rest)
  | false, .base, 0x73 =>
    if r != 3 then failure
    let i::rest := xs | none
    return (.vpsrldq128 (← X86Xmm.ofEncoding v) (← X86Xmm.ofEncoding b) i, rest)
  | false, .base, _ =>
    let d ← X86Xmm.ofEncoding r
    let a ← X86Xmm.ofEncoding v
    let s ← X86Xmm.ofEncoding b
    match op with
    | 0xfc => return (.vpadd128 .u8 d a s, xs)
    | 0xfd => return (.vpadd128 .u16 d a s, xs)
    | 0xfe => return (.vpadd128 .u32 d a s, xs)
    | 0xd4 => return (.vpadd128 .u64 d a s, xs)
    | _ => none
  | _, _, _ => none

private def vexMap (u : UInt8) : Option (Map × Nat × Nat × Nat) := do
  let n := u.toNat
  let m : Map ← match n%32 with
    | 1 => some Map.base | 2 => some Map.x38 | 3 => some Map.x3a | _ => none
  return (m, 1-n/128, 1-n/64%2, 1-n/32%2)

private def vexSrc (u : UInt8) : Bool × Nat × Nat :=
  (decide (u.toNat ≥ 128), 15-u.toNat/8%16, u.toNat%8)

private def read512 (w : Bool) (m : Map) (op r v b : Nat) (xs : Bytes) : Result := do
  let d ← X86Xmm.ofEncoding r
  let a ← X86Xmm.ofEncoding v
  let s ← X86Xmm.ofEncoding b
  match w, m, op with
  | false, .base, 0xfc => return (.vpadd512 .u8 d a s, xs)
  | false, .base, 0xfd => return (.vpadd512 .u16 d a s, xs)
  | false, .base, 0xfe => return (.vpadd512 .u32 d a s, xs)
  | true, .base, 0xd4 => return (.vpadd512 .u64 d a s, xs)
  | false, .base, 0xf8 => return (.vpsub512 .u8 d a s, xs)
  | false, .base, 0xf9 => return (.vpsub512 .u16 d a s, xs)
  | false, .base, 0xfa => return (.vpsub512 .u32 d a s, xs)
  | true, .base, 0xfb => return (.vpsub512 .u64 d a s, xs)
  | false, .base, 0xdb => return (.vpandd512 d a s, xs)
  | false, .base, 0xdf => return (.vpandnd512 d a s, xs)
  | false, .base, 0xeb => return (.vpord512 d a s, xs)
  | false, .base, 0xef => return (.vpxord512 d a s, xs)
  | false, .x38, 0x78 => if v != 0 then none else return (.vpbroadcastb512 d s, xs)
  | false, .x38, 0x79 => if v != 0 then none else return (.vpbroadcastw512 d s, xs)
  | false, .x38, 0x58 => if v != 0 then none else return (.vpbroadcastd512 d s, xs)
  | true, .x38, 0x59 => if v != 0 then none else return (.vpbroadcastq512 d s, xs)
  | true, .x3a, 0x3a =>
    let i::rest := xs | none
    return (.vinserti64x4 d a s i, rest)
  | true, .x3a, 0x3b =>
    let i::rest := xs | none
    if v != 0 then none else return (.vextracti64x4 s d i, rest)
  | false, .x3a, 0x44 =>
    let i::rest := xs | none
    return (.vpclmulqdq512 d a s i, rest)
  | false, .x38, 0x50 => return (.vpdpbusd512 d a s, xs)
  | _, _, _ => none

private def evexMap (u : UInt8) : Option (Map × Nat × Nat × Nat) :=
  if u.toNat < 16 then none else vexMap (UInt8.ofNat (u.toNat - 16))

private def readEvex : Bytes → Result
  | ext::src::len::op::u::xs => do
    if len.toNat != 0x48 then failure
    let (m,r,x,b) ← evexMap ext
    let (w,v,flags) := vexSrc src
    match flags, w, m, v with
    | 6, false, .base, 0 => readVecMem .evex op.toNat r x b (u::xs)
    | 5, _, _, _ =>
      if x != 0 then failure
      let (d,s) ← registers r b u
      read512 w m op.toNat d v s xs
    | _, _, _, _ => none
  | _ => none

private def readVex : Bytes → Result
  | ext::src::op::u::xs => do
    let (m,r,x,b) ← vexMap ext
    let (w,v,flags) := vexSrc src
    match flags, w, m, v with
    | 2, false, .base, 0 => readVecMem (.vex false) op.toNat r x b (u::xs)
    | 6, false, .base, 0 => readVecMem (.vex true) op.toNat r x b (u::xs)
    | _, _, _, _ =>
      if x != 0 then failure
      let (d,s) ← registers r b u
      match w, flags with
      | false, 5 => readAVX m op.toNat d v s xs
      | _, 1 => read128 w m op.toNat d v s xs
      | _, 2 | _, 3 =>
        match m, op.toNat with
        | .x38, 0xf7 => readBmi2 (if flags == 2 then .sarx else .shrx) w d s v xs
        | _, _ => none
      | _, _ => none
  | _ => none

end VecX86

def decodeVecX86 (bs : Bytes) : Option (VecX86Instr × Bytes) :=
  match bs with
  | u::xs =>
    if u.toNat == 0x66 then readRex true xs
    else if u.toNat == 0xf3 then readMovdqu xs
    else if u.toNat == 0x62 then readEvex xs
    else if u.toNat == 0xc4 then readVex xs
    else if u.toNat == 0xc5 then
      match xs with
      | a::b::ys => if a.toNat == 0xf8 && b.toNat == 0x77 then some (.vzeroupper,ys) else none
      | _ => none
    else readRex false bs
  | [] => none

namespace VecX86

private theorem high (n : Nat) (h : n < 16) : n/8 = 0 ∨ n/8 = 1 := by
  have t : n/8 < 2 := (Nat.div_lt_iff_lt_mul (by decide : 0 < 8)).mpr h
  match e : n/8 with
  | 0 => exact .inl rfl
  | 1 => exact .inr rfl
  | k + 2 =>
    rw [e] at t
    exact False.elim (Nat.not_lt_of_ge (Nat.le_add_left 2 k) t)

private theorem fields_mr (m r b : Nat) (hm : m < 4) :
    fields (r/8) (b/8) (mr m r b) = (m,r,b) := by
  have split8 (a c : Nat) (hc : c < 8) :
      (8*a+c)/8 = a ∧ (8*a+c)%8 = c := by
    rw [Nat.add_comm, Nat.add_mul_div_left _ _ (by decide), Nat.div_eq_of_lt hc,
      Nat.zero_add, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hc]
    exact ⟨rfl,rfl⟩
  have hr := Nat.mod_lt r (by decide : 0 < 8)
  have hb := Nat.mod_lt b (by decide : 0 < 8)
  have lt : 8*(8*m+r%8)+b%8 < 256 :=
    Nat.lt_of_le_of_lt (Nat.add_le_add (Nat.mul_le_mul_left 8
      (Nat.add_le_add (Nat.mul_le_mul_left 8 (Nat.le_of_lt_succ hm)) (Nat.le_of_lt_succ hr))) (Nat.le_of_lt_succ hb)) (by decide)
  have e : (mr m r b).toNat = 8*(8*m+r%8)+b%8 := by
    unfold mr
    rw [Nat.mul_add, ← Nat.mul_assoc] at lt ⊢
    exact Nat.mod_eq_of_lt lt
  rw [fields, e, (split8 _ _ hb).1, (split8 _ _ hb).2,
    (split8 _ _ hr).1, (split8 _ _ hr).2, Nat.div_add_mod, Nat.div_add_mod]

private theorem unpack (r b : Nat) :
    registers (r/8) (b/8) (mr 3 r b) = some (r,b) := by
  let f := fields (r/8) (b/8) (mr 3 r b)
  change (if f.1 == 3 then some f.2 else none) = _
  unfold f
  rw [fields_mr _ _ _ (by decide)]
  rfl

private theorem scan (simd wide : Bool) (r b : Nat) (xs : Bytes) (hr : r < 16) (hb : b < 16) :
    decodeVecX86 ((if simd then [0x66] else []) ++ (rex wide r 0 b ++ 0x0f::xs)) =
      escaped simd wide (r/8) 0 (b/8) xs := by
  unfold rex
  rcases high r hr with a|a <;> rcases high b hb with c|c <;>
    rw [a,c] <;> cases wide <;> cases simd <;> rfl

private theorem decode_legacy (simd wide : Bool) (m : Map) (op : UInt8) (r b : Nat)
    (tail xs : Bytes) (hr : r < 16) (hb : b < 16)
    (ok : match m with
      | .base => (simd && op.toNat == 0x38) = false ∧ (simd && op.toNat == 0x3a) = false ∧
        (!simd && !wide && op.toNat == 0xb6) = false ∧ (!simd && !wide && op.toNat == 0xb7) = false ∧
        (!simd && !wide && op.toNat == 0xa2) = false
      | _ => simd = true) :
    decodeVecX86 (legacy simd wide m op r b tail ++ xs) =
      if simd then readSSE wide m op.toNat r b (tail ++ xs)
      else read0F wide op.toNat r b (tail ++ xs) := by
  simp only [legacy, List.append_assoc, List.cons_append, List.nil_append, scan _ _ _ _ _ hr hb]
  have e (ys : Bytes) : escaped simd wide (r/8) 0 (b/8) (m.escape ++ op::ys) =
      readLegacy simd wide (r/8) (b/8) m op ys := by
    cases m with
    | base =>
      obtain ⟨h,k,l,q,t⟩ := ok
      simp only [Map.escape, List.nil_append, escaped, h, k, l, q, t, Bool.false_eq_true, ↓reduceIte]
      rfl
    | x38 | x3a =>
      change simd = true at ok
      subst simd
      rfl
  rw [e]
  simp only [readLegacy, unpack, bind, Option.bind]

private theorem vexMap_ok (m : Map) (r x b : Nat) (hr : r < 16) (hx : x < 16) (hb : b < 16) :
    vexMap (vexExt m.code r x b) = some (m,r/8,x/8,b/8) := by
  unfold vexExt
  rcases high r hr with a|a <;> rcases high b hb with c|c <;> rcases high x hx with e|e <;>
    rw [a,c,e] <;> cases m <;> rfl

private theorem evexMap_ok (m : Map) (r x b : Nat) (hr : r < 16) (hx : x < 16) (hb : b < 16) :
    evexMap (UInt8.ofNat (0xf0 - 128*(r/8) - 64*(x/8) - 32*(b/8) + m.code)) =
      some (m,r/8,x/8,b/8) := by
  rcases high r hr with a|a <;> rcases high b hb with c|c <;> rcases high x hx with e|e <;>
    rw [a,c,e] <;> cases m <;> rfl

private theorem decode_evex (w : Bool) (m : Map) (op : UInt8) (r a b : X86Xmm)
    (tail xs : Bytes) :
    decodeVecX86 (evex w m op r a b tail ++ xs) =
      read512 w m op.toNat r.encoding a.encoding b.encoding (tail ++ xs) := by
  have src : vexSrc (UInt8.ofNat ((if w then 128 else 0) + 8*(15-a.encoding) + 4 + 1)) =
      (w,a.encoding,5) := by cases w <;> cases a <;> rfl
  change readEvex (UInt8.ofNat (0xf0 - 128*(r.encoding/8) - 64*(0/8) - 32*(b.encoding/8) + m.code) ::
    UInt8.ofNat ((if w then 128 else 0) + 8*(15-a.encoding) + 4 + 1) ::
    0x48 :: op :: mr 3 r.encoding b.encoding :: (tail ++ xs)) = _
  rw [readEvex, evexMap_ok m _ 0 _ r.encoding_lt (by decide) b.encoding_lt]
  dsimp only [bind, Option.bind, Bool.false_eq_true, ↓reduceIte]
  rw [src]
  dsimp only [Option.bind]
  rw [unpack]
  rfl

private theorem decode_vecSib512 (op : UInt8) (r : X86Xmm) (b x : X86Reg)
    (sc : Scale) (d : UInt32) (xs : Bytes) :
    decodeVecX86 (vecSib512 op r b x sc d ++ xs) =
      readVecMem .evex op.toNat (r.encoding/8) (x.encoding/8) (b.encoding/8)
        (sibTail 64 r.encoding b x sc d ++ xs) := by
  dsimp only [vecSib512, evex4Sib, sibTail, List.cons_append, List.nil_append,
    decodeVecX86, readEvex, bind, Option.bind]
  have e := evexMap_ok .base _ _ _ r.encoding_lt x.encoding_lt b.encoding_lt
  dsimp only [Map.code] at e
  rw [e]
  rfl

private theorem vexSrc_ok (a : X86Xmm) :
    vexSrc (UInt8.ofNat (8*(15-a.encoding) + 4 + 1)) = (false, a.encoding, 5) := by
  cases a <;> rfl

private theorem decode_avx (m : Map) (op : UInt8) (r : Nat) (a : X86Xmm) (b : Nat)
    (tail xs : Bytes) (hr : r < 16) (hb : b < 16) :
    decodeVecX86 (avx m op r a.encoding b tail ++ xs) =
      readAVX m op.toNat r a.encoding b (tail ++ xs) := by
  change readVex (vexExt m.code r 0 b ::
    UInt8.ofNat (8*(15-a.encoding) + 4 + 1) :: op :: mr 3 r b :: (tail ++ xs)) = _
  rw [readVex, vexMap_ok m r 0 b hr (by decide) hb]
  dsimp only [bind, Option.bind]
  rw [vexSrc_ok]
  dsimp only [Option.bind]
  rw [unpack]
  rfl

private theorem decode_avx128 (wide : Bool) (m : Map) (op : UInt8) (r : Nat) (a : X86Xmm)
    (b : Nat) (tail xs : Bytes) (hr : r < 16) (hb : b < 16) :
    decodeVecX86 (avx128 wide m op r a.encoding b tail ++ xs) =
      read128 wide m op.toNat r a.encoding b (tail ++ xs) := by
  have src : vexSrc (UInt8.ofNat ((if wide then 128 else 0) + 8*(15-a.encoding) + 1)) =
      (wide,a.encoding,1) := by cases wide <;> cases a <;> rfl
  change readVex (vexExt m.code r 0 b ::
    UInt8.ofNat ((if wide then 128 else 0) + 8*(15-a.encoding) + 1) :: op :: mr 3 r b :: (tail ++ xs)) = _
  rw [readVex, vexMap_ok m r 0 b hr (by decide) hb]
  dsimp only [bind, Option.bind]
  rw [src]
  dsimp only [Option.bind]
  rw [unpack]
  cases wide <;> rfl

private theorem decode_reserved128 (wide : Bool) (m : Map) (op : UInt8) (r b : Nat)
    (tail xs : Bytes) (hr : r < 16) (hb : b < 16) :
    decodeVecX86 (avx128 wide m op r 0 b tail ++ xs) = read128 wide m op.toNat r 0 b (tail ++ xs) :=
  decode_avx128 wide m op r .xmm0 b tail xs hr hb

private theorem decode_reserved (m : Map) (op : UInt8) (r b : Nat)
    (tail xs : Bytes) (hr : r < 16) (hb : b < 16) :
    decodeVecX86 (avx m op r 0 b tail ++ xs) = readAVX m op.toNat r 0 b (tail ++ xs) :=
  decode_avx m op r .xmm0 b tail xs hr hb

private theorem decode_sse (op : UInt8) (d s : X86Xmm) (xs : Bytes)
    (ok : (op.toNat == 0x38) = false ∧ (op.toNat == 0x3a) = false) :
    decodeVecX86 (sse op d s ++ xs) = readSSE false .base op.toNat d.encoding s.encoding xs := by
  rw [sse, decode_legacy _ _ _ _ _ _ _ _ d.encoding_lt s.encoding_lt (by exact ⟨ok.1,ok.2,rfl,rfl,rfl⟩)]
  rfl

private theorem readCC_ok (cc : CondCode) :
    readCC (UInt8.ofNat (0x40 + ccBits cc)).toNat = some cc := by
  cases cc <;> rfl

private theorem read32_ok (i : UInt32) (xs : Bytes) :
    read32 (encodeBytesNat 4 i.toNat ++ xs) = some (i, xs) := by
  change some (UInt32.ofNat (decodeBytesNat (encodeBytesNat 4 i.toNat)), xs) = _
  rw [decodeBytesNat_encodeBytesNat, Nat.mod_eq_of_lt (show i.toNat < 256^4 from i.toNat_lt),
    UInt32.ofNat_toNat]

private theorem readDisp_ok (n : Nat) (b : X86Reg) (d : UInt32) (xs : Bytes) :
    let m := sibMode n b d
    readDisp n m ((if m == 0 then [] else if m == 1 then [dispByte n d]
      else encodeBytesNat 4 d.toNat) ++ xs) = some (d, xs) := by
  dsimp only [sibMode]
  split
  · rename_i h
    have e : d = 0 := UInt32.toNat_inj.mp (Nat.eq_of_beq_eq_true ((Bool.and_eq_true _ _).mp h).1)
    rw [e]
    rfl
  · split
    · rename_i h
      have e : dispValue n (dispByte n d) = d := eq_of_beq h
      exact congrArg (fun i => some (i, xs)) e
    · exact read32_ok d xs

private theorem readSib_ok (n r : Nat) (b x : X86Reg) (sc : Scale) (d : UInt32) (xs : Bytes) :
    readSib n (r/8) (x.encoding/8) (b.encoding/8) (sibTail n r b x sc d ++ xs) =
      some (r,b,x,sc,d,xs) := by
  have hm : sibMode n b d < 4 := by unfold sibMode; split <;> first | decide | split <;> decide
  have f := fields_mr _ r 4 hm
  have g := fields_mr sc.bits x.encoding b.encoding (by cases sc <;> decide)
  have e : scale sc.bits = sc := by cases sc <;> rfl
  dsimp only [sibTail, List.cons_append, readSib, bind, Option.bind]
  rw [show 4/8 = 0 from rfl] at f
  rw [f, g]
  dsimp only [Option.bind]
  rw [X86Reg.ofEncoding_encoding, X86Reg.ofEncoding_encoding, readDisp_ok]
  dsimp only [Option.bind]
  have same (a : Nat) : (a != a) = false := congrArg Bool.not (Nat.beq_refl a)
  rw [e, same, same]
  rfl

private theorem scanMem (store : Bool) (w : IntWidth) (r x b : Nat) (xs : Bytes)
    (hr : r < 16) (hx : x < 16) (hb : b < 16) :
    decodeVecX86 (sibHead store w r x b ++ xs) =
      readMem store w (store && decide (w = .u8) && byteRex r (x/8) (b/8)) (r/8) (x/8) (b/8) xs := by
  unfold sibHead byteRex
  delta Op.head
  cases store <;> cases w <;> dsimp only [rex, ↓reduceIte] <;>
    rcases high r hr with a|a <;> rcases high x hx with c|c <;> rcases high b hb with e|e <;>
    rw [a,c,e] <;> first | rfl | cases h : decide (4 ≤ r) <;> rfl

private theorem decode_sseHead (op : UInt8) (r x b : Nat) (xs : Bytes)
    (hr : r < 16) (hx : x < 16) (hb : b < 16) :
    decodeVecX86 (sseHead op r x b ++ xs) = readVecMem .sse op.toNat (r/8) (x/8) (b/8) xs := by
  unfold sseHead rex
  rcases high r hr with a|a <;> rcases high x hx with c|c <;> rcases high b hb with e|e <;>
    rw [a,c,e] <;> rfl

private theorem decode_vecSib (wide : Bool) (op : UInt8) (r : X86Xmm) (b x : X86Reg)
    (sc : Scale) (d : UInt32) (xs : Bytes) :
    decodeVecX86 (vecSib wide op r.encoding b x sc d ++ xs) =
      readVecMem (.vex wide) op.toNat (r.encoding/8) (x.encoding/8) (b.encoding/8)
        (sibTail 1 r.encoding b x sc d ++ xs) := by
  have ve := vexMap_ok .base r.encoding x.encoding b.encoding r.encoding_lt x.encoding_lt b.encoding_lt
  change vexMap (vexExt 1 r.encoding x.encoding b.encoding) = _ at ve
  unfold vecSib
  dsimp only [sibTail, List.cons_append, decodeVecX86, readVex, bind, Option.bind]
  rw [ve]
  cases wide <;> rfl

private theorem decode_imul (d s : X86Reg) (i : UInt32) (xs : Bytes) :
    decodeVecX86 (encodeVecX86 (.imulImm64 d s i) ++ xs) = some (.imulImm64 d s i, xs) := by
  have scan (ys : Bytes) : decodeVecX86 (rex true d.encoding 0 s.encoding ++ 0x69::ys) =
      readScalar true (d.encoding/8) (s.encoding/8) 0x69 ys := by
    unfold rex
    rcases high _ d.encoding_lt with a|a <;> rcases high _ s.encoding_lt with c|c <;>
      rw [a,c] <;> rfl
  simp only [encodeVecX86, List.append_assoc, List.cons_append, List.nil_append, scan]
  dsimp only [readScalar, bind, Option.bind]
  rw [unpack]
  dsimp only [Option.bind]
  rw [X86Reg.ofEncoding_encoding]
  dsimp only [Option.bind, readGroup]
  rw [read32_ok, X86Reg.ofEncoding_encoding]
  rfl

private theorem decode_mov (d : X86Reg) (i : UInt32) (xs : Bytes) :
    decodeVecX86 (encodeVecX86 (.movImm32 d i) ++ xs) = some (.movImm32 d i, xs) := by
  suffices (do
      let (v, rest) ← read32 (encodeBytesNat 4 i.toNat ++ xs)
      return (VecX86Instr.movImm32 d v, rest)) = some (.movImm32 d i, xs) by
    cases d <;> exact this
  rw [read32_ok]
  rfl

private theorem decode_group (wide : Bool) (op : UInt8) (digit : Nat) (d : X86Reg)
    (tail xs : Bytes) (hd : digit < 8) (ho : op = 0x81 ∨ op = 0x83 ∨ op = 0xc1 ∨ op = 0xf7) :
    decodeVecX86 (group wide op digit d tail ++ xs) = readGroup wide op.toNat digit d (tail ++ xs) := by
  have scan (ys : Bytes) : decodeVecX86 (rex wide 0 0 d.encoding ++ op::ys) =
      readScalar wide 0 (d.encoding/8) op.toNat ys := by
    unfold rex
    rcases high _ d.encoding_lt with e|e <;> rw [e] <;> cases wide <;>
      rcases ho with rfl|rfl|rfl|rfl <;> rfl
  have h := unpack digit d.encoding
  rw [Nat.div_eq_of_lt hd] at h
  simp only [group, List.append_assoc, List.cons_append, List.nil_append, scan]
  have noMov : ¬ (0xb8 ≤ op.toNat ∧ op.toNat < 0xc0) := by
    rcases ho with rfl|rfl|rfl|rfl <;> decide
  have noXor : op.toNat ≠ 0x31 := by rcases ho with rfl|rfl|rfl|rfl <;> decide
  rw [readScalar, ite_eq_right noMov]
  dsimp only [bind, Option.bind]
  rw [h]
  dsimp only [Option.bind]
  rw [X86Reg.ofEncoding_encoding]
  dsimp only [Option.bind]
  rw [ite_eq_right noXor]

private theorem decode_alu (op : AluImmOp) (d : X86Reg) (i : UInt32) (xs : Bytes) :
    decodeVecX86 (encodeVecX86 (.aluImm64 op d i) ++ xs) = some (.aluImm64 op d i, xs) := by
  have hd : op.digit < 8 := by cases op <;> decide
  have inv : readAluOp op.digit = some op := by cases op <;> rfl
  rw [encodeVecX86]
  split
  · rename_i h
    have e : extend8 (UInt8.ofNat i.toNat) = i := UInt32.toNat_inj.mp (Nat.eq_of_beq_eq_true h)
    rw [decode_group _ _ _ _ _ _ hd (by decide)]
    dsimp only [readGroup, List.cons_append, List.nil_append, bind, Option.bind]
    rw [inv]
    dsimp only [Option.bind]
    rw [e]
    rfl
  · rename_i h
    rw [decode_group _ _ _ _ _ _ hd (by decide)]
    dsimp only [readGroup, bind, Option.bind]
    rw [read32_ok]
    dsimp only [Option.bind]
    rw [ite_eq_right h, inv]
    rfl

private theorem decode_shift (op : ShiftImmOp) (w : IntWidth) (d : X86Reg) (i : UInt8)
    (h : w = .u32 ∨ w = .u64) (hi : i.toNat < w.bitWidth) (xs : Bytes) :
    decodeVecX86 (encodeVecX86 (.shiftImm op w d i h hi) ++ xs) =
      some (.shiftImm op w d i h hi, xs) := by
  have inv : readShiftOp op.digit = some op := by cases op <;> rfl
  rw [encodeVecX86, decode_group _ _ _ _ _ _ (by cases op <;> decide) (by decide)]
  suffices (do
      let kind ← readShiftOp op.digit
      if ok : i.toNat < w.bitWidth then
        return (VecX86Instr.shiftImm kind w d i h ok, xs)
      else none) = some (.shiftImm op w d i h hi, xs) by
    rcases h with rfl|rfl <;> exact this
  rw [inv]
  dsimp only [bind, Option.bind]
  rw [dite_eq_left hi]
  rfl

private theorem decode_bmi2 (op : Bmi2ShiftOp) (w : IntWidth) (d s c : X86Reg)
    (hw : w = .u32 ∨ w = .u64) (xs : Bytes) :
    decodeVecX86 (encodeVecX86 (.bmi2Shift op w d s c hw) ++ xs) =
      some (.bmi2Shift op w d s c hw,xs) := by
  have src (wide : Bool) :
      vexSrc (UInt8.ofNat ((if wide then 128 else 0) + 8*(15-c.encoding) + op.pp)) =
        (wide,c.encoding,op.pp) := by cases wide <;> cases op <;> cases c <;> rfl
  change readVex (vexExt Map.x38.code d.encoding 0 s.encoding ::
    UInt8.ofNat ((if w == .u64 then 128 else 0) + 8*(15-c.encoding) + op.pp) ::
    0xf7 :: mr 3 d.encoding s.encoding :: xs) = _
  rw [readVex, vexMap_ok .x38 _ 0 _ d.encoding_lt (by decide) s.encoding_lt]
  dsimp only [bind, Option.bind]
  rw [src]
  have read : readBmi2 op (w == .u64) d.encoding s.encoding c.encoding xs =
      some (.bmi2Shift op w d s c hw,xs) := by
    dsimp only [readBmi2, bind, Option.bind]
    rw [X86Reg.ofEncoding_encoding, X86Reg.ofEncoding_encoding, X86Reg.ofEncoding_encoding]
    rcases hw with rfl|rfl <;> rfl
  rw [← read, unpack]
  rcases hw with rfl|rfl <;> cases op <;> rfl

private theorem decode_cmov (w : IntWidth) (cc : CondCode) (d s : X86Reg)
    (h : w = .u32 ∨ w = .u64) (xs : Bytes) :
    decodeVecX86 (encodeVecX86 (.cmov w cc d s h) ++ xs) = some (.cmov w cc d s h, xs) := by
  rw [encodeVecX86, decode_legacy _ _ _ _ _ _ _ _ d.encoding_lt s.encoding_lt
    (by cases cc <;> cases w <;> decide)]
  have ne : (UInt8.ofNat (0x40 + ccBits cc)).toNat ≠ 0xba := by cases cc <;> decide
  simp only [Bool.false_eq_true, ↓reduceIte, read0F, ne, readCC_ok]
  dsimp only [bind, Option.bind]
  rw [X86Reg.ofEncoding_encoding]
  dsimp only [Option.bind]
  rw [X86Reg.ofEncoding_encoding]
  rcases h with rfl|rfl <;> rfl

end VecX86

theorem decodeVecX86_encodeVecX86 (i : VecX86Instr) (rest : Bytes) :
    decodeVecX86 (encodeVecX86 i ++ rest) = some (i, rest) := by
  cases i with
  | cpuid => rfl
  | bmi2Shift op w d s c hw => exact decode_bmi2 op w d s c hw rest
  | loadMemSib w r b x sc d h | storeMemSib w b x sc d r h =>
    rw [encodeVecX86, List.append_assoc, scanMem _ _ _ _ _ _ r.encoding_lt x.encoding_lt b.encoding_lt]
    rw [readMem, readSib_ok]
    dsimp only [bind, Option.bind]
    rw [X86Reg.ofEncoding_encoding]
    dsimp only [Option.bind]
    rw [dite_eq_left h]
    cases w <;> first | rfl | cases byteRex r.encoding (x.encoding/8) (b.encoding/8) <;> rfl
  | loadSseSib r b x sc d h | storeSseSib b x sc d r h =>
    rw [encodeVecX86, List.append_assoc, decode_sseHead _ _ _ _ _ r.encoding_lt x.encoding_lt b.encoding_lt]
    rw [readVecMem]
    dsimp only
    rw [readSib_ok]
    dsimp only [bind, Option.bind]
    rw [X86Xmm.ofEncoding_encoding]
    dsimp only [Option.bind]
    rw [dite_eq_left h]
    all_goals first | rfl | intro e; cases e
  | loadVecSib wide r b x sc d h | storeVecSib wide b x sc d r h =>
    rw [encodeVecX86, decode_vecSib]
    rw [readVecMem]
    dsimp only
    rw [readSib_ok]
    dsimp only [bind, Option.bind]
    rw [X86Xmm.ofEncoding_encoding]
    dsimp only [Option.bind]
    rw [dite_eq_left h]
    all_goals first | rfl | intro e; cases e
  | loadVecSib512 r b x sc d h | storeVecSib512 b x sc d r h =>
    rw [encodeVecX86, decode_vecSib512, readVecMem]
    dsimp only
    rw [readSib_ok]
    dsimp only [bind, Option.bind]
    rw [X86Xmm.ofEncoding_encoding]
    dsimp only [Option.bind]
    rw [dite_eq_left h]
    rfl
  | vpadd512 w d a b | vpsub512 w d a b =>
    cases w <;> rw [encodeVecX86, decode_evex] <;>
      dsimp only [read512, bind, Option.bind] <;> (repeat rw [X86Xmm.ofEncoding_encoding]) <;> rfl
  | vpandd512 _ _ _ | vpandnd512 _ _ _ | vpord512 _ _ _ | vpxord512 _ _ _ | vpdpbusd512 _ _ _
  | vpbroadcastb512 _ _ | vpbroadcastw512 _ _ | vpbroadcastd512 _ _ | vpbroadcastq512 _ _
  | vinserti64x4 _ _ _ _ | vextracti64x4 _ _ _ | vpclmulqdq512 _ _ _ _ =>
    rw [encodeVecX86, decode_evex]
    dsimp only [read512, bind, Option.bind]
    repeat rw [X86Xmm.ofEncoding_encoding]
    all_goals rfl
  | imulImm64 d s i => exact decode_imul d s i rest
  | mul64NoPush d => cases d <;> rfl
  | vpshufd128 d s _ | vmovqFromXmm s d | vmovqToXmm d s =>
    rw [encodeVecX86, decode_reserved128 _ _ _ _ _ _ _ d.encoding_lt s.encoding_lt]
    dsimp only [read128, bind, Option.bind]
    repeat first | rw [X86Xmm.ofEncoding_encoding] | rw [X86Reg.ofEncoding_encoding]
    all_goals rfl
  | vpsrldq128 d s _ =>
    rw [encodeVecX86, decode_avx128 _ _ _ _ d _ _ _ (by decide) s.encoding_lt]
    dsimp only [read128, bind, Option.bind]
    rw [X86Xmm.ofEncoding_encoding, X86Xmm.ofEncoding_encoding]
    rfl
  | vpinsrd d a s _ | vpinsrq d a s _ =>
    rw [encodeVecX86, decode_avx128 _ _ _ _ a _ _ _ d.encoding_lt s.encoding_lt]
    dsimp only [read128, bind, Option.bind]
    rw [X86Xmm.ofEncoding_encoding, X86Xmm.ofEncoding_encoding, X86Reg.ofEncoding_encoding]
    rfl
  | vpadd128 w d a b =>
    cases w <;> rw [encodeVecX86, decode_avx128 _ _ _ _ a _ _ _ d.encoding_lt b.encoding_lt] <;>
      dsimp only [read128, bind, Option.bind] <;> (repeat rw [X86Xmm.ofEncoding_encoding]) <;> rfl
  | xor32 d => cases d <;> rfl
  | movImm32 d i => exact decode_mov d i rest
  | aluImm64 op d i => exact decode_alu op d i rest
  | shiftImm op w d i h hi => exact decode_shift op w d i h hi rest
  | andImm32 d i | testImm32 d i =>
    rw [encodeVecX86, decode_group _ _ _ _ _ _ (by decide) (by decide)]
    dsimp only [readGroup, bind, Option.bind]
    rw [read32_ok]
    rfl
  | btImm d i h =>
    rw [encodeVecX86, decode_legacy _ _ _ _ _ _ _ _ (by decide) d.encoding_lt (by exact ⟨rfl,rfl,rfl,rfl,rfl⟩)]
    dsimp only [read0F, List.cons_append, List.nil_append, ↓reduceIte, bind, Option.bind]
    rw [dite_eq_left ⟨rfl, rfl, h⟩, X86Reg.ofEncoding_encoding]
    rfl
  | psrldq d i =>
    rw [encodeVecX86, decode_legacy _ _ _ _ _ _ _ _ (by decide) d.encoding_lt (by exact ⟨rfl,rfl,rfl,rfl,rfl⟩)]
    dsimp only [↓reduceIte, readSSE, bind, Option.bind]
    rw [X86Xmm.ofEncoding_encoding]
    rfl
  | vpsraImm w d s i h | vpsrlImm w d s i h | vpsllImm w d s i h =>
    rcases h with rfl|rfl <;>
      rw [encodeVecX86, decode_avx _ _ _ d _ _ _ (by decide) s.encoding_lt] <;>
      dsimp only [readAVX, bind, Option.bind] <;>
      (repeat rw [X86Xmm.ofEncoding_encoding]) <;> rfl
  | cmov w cc d s h => exact decode_cmov w cc d s h rest
  | vzeroupper => rfl
  | psllImm w d i h | psrlImm w d i h | psraImm w d i h =>
    cases w <;> first
      | contradiction
      | exact False.elim (h.elim (by intro e; contradiction) (by intro e; contradiction))
      | rw [encodeVecX86, decode_legacy _ _ _ _ _ _ _ _ (by decide) d.encoding_lt (by exact ⟨rfl,rfl,rfl,rfl,rfl⟩)]
        dsimp only [↓reduceIte, readSSE, bind, Option.bind]
        repeat rw [X86Xmm.ofEncoding_encoding]
        all_goals rfl
  | pinsrd d s _ | pinsrq d s _ | pshufd d s _ | movqToXmm d s | movqFromXmm s d | pmovmskb d s
  | pshufb d s | pmulld d s | pcmpeqq d s | palignr d s _ | pclmulqdq d s _ =>
    rw [encodeVecX86, decode_legacy _ _ _ _ _ _ _ _ d.encoding_lt s.encoding_lt
      (by first | rfl | exact ⟨rfl,rfl,rfl,rfl,rfl⟩)]
    dsimp only [↓reduceIte, readSSE, bind, Option.bind]
    repeat first | rw [X86Xmm.ofEncoding_encoding] | rw [X86Reg.ofEncoding_encoding]
    all_goals rfl
  | vpshufd d s _ | vextracti128 s d _
  | vpbroadcastb d s | vpbroadcastw d s | vpbroadcastd d s | vpbroadcastq d s | vpmovmskb d s =>
    rw [encodeVecX86, decode_reserved _ _ _ _ _ _ d.encoding_lt s.encoding_lt]
    dsimp only [readAVX, bind, Option.bind]
    repeat first | rw [X86Xmm.ofEncoding_encoding] | rw [X86Reg.ofEncoding_encoding]
    all_goals rfl
  | vpadd w d a b | vpsub w d a b | vpcmpeq w d a b =>
    cases w <;> simp only [encodeVecX86, ymm, decode_avx _ _ _ a _ _ _ d.encoding_lt b.encoding_lt,
      readAVX] <;> dsimp only [bind, Option.bind] <;>
      (repeat rw [X86Xmm.ofEncoding_encoding]) <;> rfl
  | vpunpcklbw d a b | vpunpckhbw d a b | vpunpckldq d a b | vinserti128 d a b _ | vpalignr d a b _
  | vpand d a b | vpandn d a b | vpor d a b | vpxor d a b | vpmaddwd d a b
  | vpsubusw d a b | vpaddusw d a b | vpshufb d a b | vperm2i128 d a b _ | vpclmulqdq d a b _ =>
    simp only [encodeVecX86, ymm, decode_avx _ _ _ a _ _ _ d.encoding_lt b.encoding_lt,
      readAVX]
    dsimp only [bind, Option.bind]
    repeat rw [X86Xmm.ofEncoding_encoding]
    all_goals rfl
  | padd w _ _ | psub w _ _ | pcmpeq w _ _ _ | pcmpgt w _ _ _ =>
    cases w <;> first | contradiction |
      rw [encodeVecX86, decode_sse _ _ _ _ (by decide)]
      dsimp only [readSSE, bind, Option.bind]
      repeat rw [X86Xmm.ofEncoding_encoding]
      all_goals rfl
  | _ =>
    rw [encodeVecX86, decode_sse _ _ _ _ (by decide)]
    dsimp only [readSSE, bind, Option.bind]
    repeat rw [X86Xmm.ofEncoding_encoding]
    all_goals rfl

/-- Equality of streams determines both the first instruction and the suffix. -/
theorem encodeVecX86_prefix_injective {i j : VecX86Instr} {xs ys : Bytes}
    (h : encodeVecX86 i ++ xs = encodeVecX86 j ++ ys) : i = j ∧ xs = ys := by
  have e := congrArg decodeVecX86 h
  rw [decodeVecX86_encodeVecX86, decodeVecX86_encodeVecX86] at e
  exact Prod.mk.inj (Option.some.inj e)

/-- Reuse the canonical encoding for equality. This keeps the self-hosted
validator from generating a second large case split over all templates. -/
instance : DecidableEq VecX86Instr := fun i j =>
  if h : encodeVecX86 i = encodeVecX86 j then
    isTrue (encodeVecX86_prefix_injective (congrArg (· ++ ([] : Bytes)) h)).1
  else isFalse fun e => h (congrArg encodeVecX86 e)

theorem encodeVecX86_nonempty (i : VecX86Instr) : encodeVecX86 i ≠ [] := by
  intro h
  have e := decodeVecX86_encodeVecX86 i []
  rw [h] at e
  contradiction

end LambekBackend
