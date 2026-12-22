import LambekBackend.SeedLayout
import LambekSpec.Syntax
import LambekBackend.EncodeAArch64

/-! Structured ANF to ARMv8.0-A. Labels are instruction indices in the body.
The fixed frame is sized after lowering, so its prefix cancels from every
local PC difference. Only the linker assigns addresses to symbols. -/
namespace LambekBackend
open LambekSpec

abbrev StaticId := Nat

structure A64Func where
  id : FuncId
  chunk : A64Chunk
deriving Repr

structure A64Static where
  id : StaticId
  align : Nat
  bytes : List UInt8
  relocs : List StaticReloc
deriving Repr

structure A64Prog where
  main : FuncId
  funcs : List A64Func
  statics : List A64Static
deriving Repr

namespace SeedAArch64

abbrev Result := Except String
abbrev Elem := ElemTy PoolRef
abbrev Label := Nat

def alignUp (n a : Nat) := (n + a - 1) / a * a

-- Nominal indices do not affect the address calculation.
def layoutTy {P : Type} (t : ElemTy P) : Elem := t.mapPool fun _ => .static
def bytesTy : Elem := .bits (.int .u8) true

inductive Rep where
  | erased
  | int (w : IntWidth)
  | len
  | ptr (ty : Elem)
  | fn (sid : SigId)
  | vec (w : SimdWidth) (extra : Nat := 0)

def bitsRep : BitsRep → Rep
  | .int w => .int w
  | .float .f32 => .int .u32
  | .float .f64 => .int .u64
  | .vec sh => .vec sh.width

def valRep {P : Type} : ValTy P → Rep
  | .bits b => bitsRep b
  | .len .. => .len
  | .isOne .. | .align .. | .eqPos .. | .ltPos .. => .erased
  | .ptr ty .. => .ptr (layoutTy ty)
  | .fnPtr sid | .closure _ sid .. => .fn sid
  | _ => .int .u64

def size : IntWidth → A64MemSize
  | .u8 => .b8 | .u16 => .h16 | .u32 => .w32 | .u64 => .x64

structure Out where
  code : Array A64Item := #[]
  labels : Array (Option Nat) := #[]
  reps : Array Rep
  nextSlot : Nat
  slots : Nat
  -- A cap identifies the child signature even when its ID crosses a join.
  children : List (CapVar × FuncId) := []
  results : List (VReg × Nat) := []
  incoming : Nat := 0

def Out.item (s : Out) (i : A64Item) : Out := { s with code := s.code.push i }
def Out.emit (s : Out) (i : A64Instr) : Out := s.item (.raw i)
def Out.add (s : Out) (is : List A64Instr) : Out := is.foldl Out.emit s
def Out.call (s : Out) (name : String) := s.item (.symBranch true (.runtime name))
def Out.addr (s : Out) (r : A64Reg) (t : A64RelocTarget) :=
  (s.item (.symAdrp r t)).item (.symAddLo12 r r t)

def Out.reserve (s : Out) (n : Nat) : Out :=
  { s with labels := (List.range n).foldl (fun ls _ => ls.push none) s.labels }

def Out.mark (s : Out) (l : Label) : Out :=
  { s with labels := s.labels.setIfInBounds l (some s.code.size) }

def Out.jump (s : Out) (l : Label) := s.item (.symBranch false (.label l))
def Out.cond (s : Out) (c : A64Cond) (l : Label) := s.item (.symCond c (.label l))
def Out.zero (s : Out) (r : A64Reg) (l : Label) :=
  s.item (.symCbz .w64 false (.reg r) (.label l))

def resolveLocal (ls : Array (Option Nat)) (item : A64Item) (pc : Nat) : Result A64Item := do
  let delta := fun l => do
    let some dst := ls.getD l none | throw "unbound local label"
    pure (Int.ofNat dst - Int.ofNat pc)
  match item with
  | .symBranch false (.label l) => return .raw (.b (← delta l))
  | .symCond c (.label l) => return .raw (.bCond c (← delta l))
  | .symCbz w nz r (.label l) =>
    let d ← delta l
    return .raw (if nz then .cbnz w r d else .cbz w r d)
  | _ => return item

def Out.imm (s : Out) (r : A64Reg) (n : Nat) : Out :=
  let t := s.emit (.movz .w64 (.reg r) (n % 65536) 0)
  [1,2,3].foldl (fun u i =>
    let k := (n >>> (16*i)) % 65536
    if k == 0 then u else u.emit (.movk .w64 (.reg r) k i)) t

-- x15 belongs exclusively to address formation. SP is register 31 only
-- for the immediate and extended forms, never for a shifted-register ALU.
def Out.plus (s : Out) (d : A64Reg) (b : A64BaseReg) (n : Nat) : Out :=
  if n < 4096 then s.emit (.addImm .w64 (.reg d) b n false)
  else (s.imm .x15 n).emit (.addExtSp (.reg d) b (.reg .x15))

def Out.minus (s : Out) (d b : A64Reg) (n : Nat) : Out :=
  if n < 4096 then s.emit (.subImm .w64 (.reg d) (.reg b) n false)
  else (s.imm .x15 n).emit (.subReg .w64 (.reg d) (.reg b) (.reg .x15))

def Out.mem (s : Out) (write : Bool) (sz : A64MemSize) (r : A64Reg)
    (b : A64BaseReg) (off : Nat := 0) : Out :=
  let (t,base,i) := if off % sz.bytes == 0 && off / sz.bytes < 4096
    then (s,b,off / sz.bytes) else (s.plus .x15 b off, A64BaseReg.reg .x15,0)
  t.emit (if write then .strUoff sz (.reg r) base i else .ldrUoff sz (.reg r) base i)

def Out.slot (s : Out) (write : Bool) (v : Nat) (r : A64Reg) : Out :=
  let n := 8 * (v + 1)
  if n ≤ 256 then
    let off := -Int.ofNat n
    s.emit (if write then .stur .x64 (.reg r) (.reg .x29) off
            else .ldur .x64 (.reg r) (.reg .x29) off)
  else
    ((s.imm .x15 n).emit (.subReg .w64 (.reg .x15) (.reg .x29) (.reg .x15))).mem
      write .x64 r (.reg .x15)

def Out.get (s : Out) (v : Nat) (r : A64Reg := .x9) := s.slot false v r
def Out.put (s : Out) (v : Nat) (r : A64Reg := .x9) := s.slot true v r
def Out.copy (s : Out) (src dst : Nat) := (s.get src).put dst
def Out.lit (s : Out) (v n : Nat) := (s.imm .x9 n).put v
def Out.space (s : Out) (n : Nat) := { s with slots := max s.slots (s.nextSlot + n) }

def Out.rep (s : Out) (v : VReg) : Rep := s.reps.getD v (.int .u64)

-- Each runtime value starts at slot v. A vector's additional words live above
-- the dense name space to avoid overlapping the next vreg. A parallel copy
-- borrows the as yet unused suffix of the very same private slot array.
def Out.bind (s : Out) (v : VReg) (r : Rep) : Out :=
  match r with
  | .vec w _ =>
    let n := s.nextSlot + w.byteSize / 8 - 1
    { s with
      reps := s.reps.setIfInBounds v (.vec w s.nextSlot),
      nextSlot := n, slots := max s.slots n }
  | _ => { s with reps := s.reps.setIfInBounds v r }

def Out.ports (s : Out) (ps : ValPorts) : Out :=
  ps.foldl (fun t p => t.bind p.1 (valRep p.2)) s

def Out.words (s : Out) (v : VReg) : List Nat :=
  match s.rep v with
  | .erased => []
  | .vec w n => v :: List.range' n (w.byteSize / 8 - 1)
  | _ => [v]

def Out.width (s : Out) (v : VReg) : IntWidth :=
  match s.rep v with
  | .int w => w
  | _ => .u64

def Out.pointee (s : Out) (v : VReg) : Result Elem :=
  match s.rep v with
  | .ptr ty => .ok ty
  | _ => .error "expected typed pointer"

def Out.alias (s : Out) (src dst : VReg) (r : Rep) : Out :=
  let xs := s.words src
  let t := s.bind dst r
  (xs.zip (t.words dst)).foldl (fun u p => u.copy p.1 p.2) t

def parallel (s : Out) (args : List VReg) (ports : ValPorts) : Result Out := do
  unless args.length == ports.length do throw "edge arity mismatch"
  let src := args.flatMap s.words
  let dst := ports.flatMap fun p => s.words p.1
  unless src.length == dst.length do throw "edge representation mismatch"
  let base := s.nextSlot
  let t := src.zipIdx.foldl (fun u p => u.copy p.1 (base + p.2)) s
  let t := dst.zipIdx.foldl (fun u p => u.copy (base + p.2) p.1) t
  return { t with slots := max t.slots (base + src.length) }

def Out.adjust (s : Out) (down : Bool) (n : Nat) : Out :=
  if n == 0 then s
  else if n < 4096 then
    s.emit (if down then .subImm .w64 .sp .sp n false else .addImm .w64 .sp .sp n false)
  else
    let t := s.plus .x9 .sp 0
    let t := if down then t.minus .x9 .x9 n else t.plus .x9 (.reg .x9) n
    t.emit (.addImm .w64 .sp (.reg .x9) 0 false)

def Out.leave (s : Out) := s.add [
  .addImm .w64 .sp (.reg .x29) 0 false, .ldpPost (.reg .x29) (.reg .x30) .sp 2]

def finish (f : Func) (s : Out) : Result A64Func := do
  let frame := alignUp (8 * s.slots) 16
  if frame ≥ 2^64 then throw "frame exceeds address space"
  let pre : Out := { reps := #[], nextSlot := 0, slots := 0 }
  let pre := (pre.add [.stpPre (.reg .x29) (.reg .x30) .sp (-2),
                       .addImm .w64 (.reg .x29) .sp 0 false]).adjust true frame
  let body ← s.code.toList.zipIdx.mapM fun (i,pc) => resolveLocal s.labels i pc
  return ⟨f.id, ← encodeItems (pre.code.toList ++ body)⟩

-- Scalar slots contain zero-extended patterns. Sign extension is local
-- to the operations that interpret the sign bit.
def Out.extend (s : Out) (w : IntWidth) (r : A64Reg) (signed : Bool := false) : Out :=
  if w = .u64 then s else
  let k := w.bitWidth - 1
  s.emit (if signed then .sbfm .w64 (.reg r) (.reg r) 0 k
          else .ubfm .w64 (.reg r) (.reg r) 0 k)

def Out.cmp (s : Out) (a b : A64Reg) :=
  s.emit (.subsReg .w64 .xzr (.reg a) (.reg b))

def Out.args2 (s : Out) (x y : Nat) := (s.get x).get y .x10

def alu (s : Out) (a : AluOp) (w : IntWidth) : Out :=
  let x := A64ValReg.reg .x9
  let y := A64ValReg.reg .x10
  let z := A64ValReg.reg .x11
  let t := match a with
    | .add => s.emit (.addReg .w64 x x y)
    | .sub => s.emit (.subReg .w64 x x y)
    | .mul => s.emit (.madd .w64 x x y .xzr)
    | .umulhi | .smulhi =>
      let signed := decide (a = AluOp.smulhi)
      if w = IntWidth.u64 then
        s.emit (if signed then .smulh .x9 .x9 .x10 else .umulh .x9 .x9 .x10)
      else
        let t := (s.extend w .x9 signed).extend w .x10 signed
        t.add [.madd .w64 x x y .xzr, .ubfm .w64 x x w.bitWidth 63]
    | .and => s.emit (.andReg .w64 x x y)
    | .or => s.emit (.orrReg .w64 x x y)
    | .xor => s.emit (.eorReg .w64 x x y)
    | .eq | .lt | .le | .slt | .sle =>
      let t := if a = AluOp.slt ∨ a = AluOp.sle then (s.extend w .x9 true).extend w .x10 true else s
      let inv := match a with
        | .lt => A64Cond.cs | .le => .hi | .slt => .ge | .sle => .gt | _ => .ne
      (t.cmp .x9 .x10).emit (.csinc .w64 inv x .xzr .xzr)
    | .shl | .shr | .sar | .rol | .ror =>
      let t := if w = IntWidth.u64 then s else
        (s.imm .x11 (w.bitWidth-1)).emit (.andReg .w64 y y z)
      match a with
      | .shl => t.emit (.lslv .w64 x x y)
      | .shr => t.emit (.lsrv .w64 x x y)
      | .sar => (t.extend w .x9 true).emit (.asrv .w64 x x y)
      | _ =>
        let t := (t.imm .x11 w.bitWidth).emit (.subReg .w64 z z y)
        let (l,r) := if a = AluOp.rol then (y,z) else (z,y)
        t.add [.lslv .w64 (.reg .x12) x l, .lsrv .w64 x x r,
               .orrReg .w64 x x (.reg .x12)]
  t.extend w .x9

-- Scalarize lanes in private slots. Every destination is fresh, so even
-- horizontal addition can read both sources without a staging vector.
def Out.lane (s : Out) (write : Bool) (v i : Nat) (w : IntWidth) (r : A64Reg) : Out :=
  let byte := i * w.byteWidth
  let slot := (s.words v)[byte / 8]?.getD v
  let n := 8 * (slot+1) - byte % 8
  (s.minus .x15 .x29 n).mem write (size w) r (.reg .x15)

-- Move narrow operands to the high bits so NZCV records lane overflow.
def saturated (s : Out) (w : IntWidth) (signed sub : Bool) : Out :=
  let x := A64ValReg.reg .x9
  let y := A64ValReg.reg .x10
  let z := A64ValReg.reg .x11
  let k := w.bitWidth
  let s := if k == 64 then s else s.add [.ubfm .w64 x x k (k-1),.ubfm .w64 y y k (k-1)]
  let s := if signed then
    let s := (s.imm .x11 (2^(k-1)-1)).imm .x12 (2^(k-1))
    s.add [.subsReg .w64 .xzr x .xzr,.csel .w64 .mi z (.reg .x12) z]
    else s.imm .x11 (if sub then 0 else 2^k-1)
  let s := s.emit (if sub then .subsReg .w64 x x y else .addsReg .w64 x x y)
  let s := if k == 64 then s else s.emit (.ubfm .w64 x x (64-k) 63)
  s.emit (.csel .w64 (if signed then .vs else if sub then .cc else .cs) x z x)

def laneBin (s : Out) (op : SimdBinOp) (w : IntWidth) : Out :=
  match op with
  | .andnot => s.add [.ornReg .w64 (.reg .x9) .xzr (.reg .x9),
      .andReg .w64 (.reg .x9) (.reg .x9) (.reg .x10)]
  | .uaddSat => saturated s w false false
  | .usubSat => saturated s w false true
  | .saddSat => saturated s w true false
  | .ssubSat => saturated s w true true
  | .umulhi => alu s .umulhi w
  | .smulhi => alu s .smulhi w
  | .umin | .umax | .smin | .smax =>
    let signed := decide (op = .smin ∨ op = .smax)
    let t := if signed then (s.extend w .x9 true).extend w .x10 true else s
    let c := match op with
      | .umin => A64Cond.cc | .umax => .cs | .smin => .lt | _ => .ge
    (t.cmp .x9 .x10).emit (.csel .w64 c (.reg .x9) (.reg .x9) (.reg .x10))
  | .eq | .lt | .slt =>
    let cmp := if op = .eq then AluOp.eq else if op = .lt then .lt else .slt
    (alu s cmp w).emit (.subReg .w64 (.reg .x9) .xzr (.reg .x9))
  | _ =>
    let a := match op with
      | .sub => AluOp.sub | .mul => .mul | .and => .and | .or => .or | .xor => .xor
      | _ => .add
    alu s a w

def simd (s : Out) (op : SimdOp) (args : List VReg) (d : VReg) : Result Out := do
  let sh := op.inputShape
  let w := sh.lane
  let n := sh.laneCount
  let lanes := List.range n
  let t := match op with
    | .bitmask .. => s.bind d (.int .u64)
    | .extract .. | .hsum .. => s.bind d (.int w)
    | _ => s.bind d (.vec sh.width)
  match op, args with
  | .extract _ i, [x] => return (t.lane false x i w .x9).put d
  | .hsum _, [x] =>
    let t := lanes.foldl (fun u i => (u.lane false x i w .x10).emit
      (.addReg .w64 (.reg .x9) (.reg .x9) (.reg .x10))) (t.imm .x9 0)
    return (t.extend w .x9).put d
  | .splat _, [x] => return lanes.foldl (fun u i => u.lane true d i w .x9) (t.get x)
  | .insert _ j, [x,y] =>
    return lanes.foldl (fun u i =>
      let u := if i == j then u.get y else u.lane false x i w .x9
      u.lane true d i w .x9) t
  | .shift a _, [x,y] =>
    let k := match a with | .shl => AluOp.shl | .shr => .shr | .sar => .sar
    return lanes.foldl (fun u i =>
      (alu ((u.lane false x i w .x9).get y .x10) k w).lane true d i w .x9) t
  | .bin a _, [x,y] =>
    return lanes.foldl (fun u i =>
      let (l,r) := if a = .hadd then (2*i,2*i+1) else (i,n+i)
      let u := u.lane false (if l < n then x else y) (l%n) w .x9
      let u := u.lane false (if r < n then x else y) (r%n) w .x10
      (laneBin u a w).lane true d i w .x9) t
  | .bitcast .., [x] =>
    return (List.range (sh.byteSize / 8)).foldl (fun u i =>
      (u.lane false x i .u64 .x9).lane true d i .u64 .x9) t
  | .alignr _ j, [x,y] =>
    return lanes.foldl (fun u i =>
      let k := i+j
      (u.lane false (if k < n then x else y) (k%n) w .x9).lane true d i w .x9) t
  | .permute .., [x,y] =>
    return lanes.foldl (fun u i =>
      let u := lanes.foldl (fun a j =>
        let a := ((a.lane false x j w .x11).imm .x12 j).cmp .x10 .x12
        a.emit (.csel .w64 .eq (.reg .x9) (.reg .x11) (.reg .x9)))
        ((u.lane false y i w .x10).imm .x9 0)
      u.lane true d i w .x9) t
  | .bitmask .., [x] =>
    let t := lanes.reverse.foldl (fun u i =>
      (u.lane false x i w .x10).add [
        .ubfm .w64 (.reg .x10) (.reg .x10) (w.bitWidth-1) (w.bitWidth-1),
        .addReg .w64 (.reg .x9) (.reg .x9) (.reg .x9),
        .orrReg .w64 (.reg .x9) (.reg .x9) (.reg .x10)]) (t.imm .x9 0)
    return t.put d
  | .widen _ _ signed hi, [x] =>
    return (List.range (n/2)).foldl (fun u i =>
      let u := u.lane false x (if hi then i+n/2 else i) w .x9
      (u.extend w .x9 signed).lane true d i w.nextWidth .x9) t
  | .narrow _ _ sat, [x,y] =>
    let k := w.prevWidth.bitWidth
    return (List.range (2*n)).foldl (fun u i =>
      let u := u.lane false (if i < n then x else y) (i%n) w .x9
      let clamp := fun (a : Out) limit cond => ((a.imm .x10 limit).cmp .x9 .x10).emit
        (.csel .w64 cond (.reg .x9) (.reg .x10) (.reg .x9))
      let u := match sat with
        | none => u
        | some false => clamp u (2^k-1) .hi
        | some true => clamp (clamp (u.extend w .x9 true) (2^(k-1)-1) .gt) (2^64-2^(k-1)) .lt
      u.lane true d i w.prevWidth .x9) t
  | .dot4 _ signed, [x,y] =>
    return (List.range (n/4)).foldl (fun u i =>
      let u := (List.range 4).foldl (fun a j =>
        let a := (a.lane false x (4*i+j) w .x10).lane false y (4*i+j) w .x11
        (a.extend w .x11 signed).emit (.madd .w64 (.reg .x9) (.reg .x10) (.reg .x11) (.reg .x9)))
        (u.imm .x9 0)
      u.lane true d i .u32 .x9) t
  | .select .., [m,x,y] =>
    return (List.range (sh.byteSize/8)).foldl (fun u i =>
      let u := ((u.lane false m i .u64 .x9).lane false x i .u64 .x10).lane false y i .u64 .x11
      (u.add [.eorReg .w64 (.reg .x10) (.reg .x10) (.reg .x11),
        .andReg .w64 (.reg .x9) (.reg .x9) (.reg .x10),
        .eorReg .w64 (.reg .x9) (.reg .x9) (.reg .x11)]).lane true d i .u64 .x9) t
  | .clmul _ imm, [x,y] =>
    return (List.range (n/2)).foldl (fun u i =>
      let u := (u.lane false x (2*i+imm%2) w .x9).lane false y (2*i+(imm/16)%2) w .x10
      let u := (List.range 64).foldl (fun a j =>
        let a := a.add [.ubfm .w64 (.reg .x13) (.reg .x10) j j,
          .subsReg .w64 .xzr (.reg .x13) .xzr,
          .csel .w64 .ne (.reg .x13) (.reg .x9) .xzr]
        if j == 0 then a.emit (.eorReg .w64 (.reg .x11) (.reg .x11) (.reg .x13))
        else a.add [.ubfm .w64 (.reg .x14) (.reg .x13) (64-j) 63,
          .ubfm .w64 (.reg .x13) (.reg .x13) (64-j) (63-j),
          .eorReg .w64 (.reg .x11) (.reg .x11) (.reg .x13),
          .eorReg .w64 (.reg .x12) (.reg .x12) (.reg .x14)]) ((u.imm .x11 0).imm .x12 0)
      (u.lane true d (2*i) w .x11).lane true d (2*i+1) w .x12) t
  | _, _ => throw "invalid SIMD operands"

def compute (s : Out) (op : PureOp) (xs : List VReg) (d : VReg) : Result Out := do
  match op, xs with
  | .const w v, [] => return (s.bind d (.int w)).lit d (w.trunc64 v).toNat
  | .toWord, [x] | .ptrAddr, [x] => return s.copy x d
  | .unop u, [x] =>
    let t := (s.bind d (.int (u.resultWidth .w64))).get x
    let t := match u with
      | .bnot w => (t.emit (.ornReg .w64 (.reg .x9) .xzr (.reg .x9))).extend w .x9
      | .trunc w => t.extend w .x9
      | .sext w => t.extend w .x9 true
      | .popcnt w =>
        let t := t.imm .x10 0
        let t := (List.range w.bitWidth).foldl (fun (u : Out) i =>
          u.add [.ubfm .w64 (.reg .x11) (.reg .x9) i i,
                 .addReg .w64 (.reg .x10) (.reg .x10) (.reg .x11)]) t
        t.emit (.addImm .w64 (.reg .x9) (.reg .x10) 0 false)
      | .clz .u64 => t.emit (.clz true .x9 .x9)
      | .clz .u32 => t.emit (.clz false .x9 .x9)
      | .clz w => (t.extend w .x9).add [.clz false .x9 .x9,
          .subImm .w32 (.reg .x9) (.reg .x9) (32 - w.bitWidth) false]
      | .ctz w =>
        -- A sentinel one terminates the scan even for a zero narrow input.
        let t := if w.bitWidth < 32 then
            ((t.extend w .x9).imm .x10 (2 ^ w.bitWidth)).emit
              (.orrReg .w32 (.reg .x9) (.reg .x9) (.reg .x10))
          else t
        let wide := decide (w = IntWidth.u64)
        t.add [.rbit wide .x9 .x9, .clz wide .x9 .x9]
      | .bswap .u8 => t.extend .u8 .x9
      | .bswap .u16 => (t.emit (.rev16 false .x9 .x9)).extend .u16 .x9
      | .bswap w => t.emit (.rev (decide (w = IntWidth.u64)) .x9 .x9)
    return t.put d
  | .select w, [c,x,y] =>
    let t := (((s.bind d (.int w)).get c).get x .x10).get y .x11
    return ((t.add [.subsReg .w64 .xzr (.reg .x9) .xzr,
      .csel .w64 .ne (.reg .x9) (.reg .x10) (.reg .x11)]).extend w .x9).put d
  | .alu a, [x,y] =>
    let w := s.width x
    return (alu ((s.bind d (.int w)).args2 x y) a w).put d
  | .divNz rem sign, [x,y] =>
    let t := (s.args2 x y).emit (if sign then .sdiv .w64 (.reg .x11) (.reg .x9) (.reg .x10)
      else .udiv .w64 (.reg .x11) (.reg .x9) (.reg .x10))
    if !rem then return t.put d .x11
    return (t.emit (.msub .w64 (.reg .x9) (.reg .x11) (.reg .x10) (.reg .x9))).put d
  | .ptrEq, [x,y] => return (alu (s.args2 x y) .eq .u64).put d
  | .simd a _, args => simd s a args d
  | _, _ => throw "invalid scalar operands"

def ghost (s : Out) : GhostOp → Out
  | .castPosVal d _ x _ | .deposit d _ x .. => s.alias x d (s.rep x)
  | .castMem ty d x .. => s.alias x d (.ptr (layoutTy ty))
  | .uncastMem d x .. => s.alias x d (.ptr bytesTy)
  | .alignWeaken d .. | .alignStep d .. => s.bind d .erased
  | _ => s

def layout (p : Prog) (tid : Nat) : Result ContainerLayout :=
  match p.schema.lookup? tid with
  | some cl => .ok cl
  | none => .error "unknown container"

def pack (p : Prog) (pid : Nat) : Result PackDecl :=
  match p.packs.lookup? pid with
  | some pd => .ok pd
  | none => .error "unknown pack"

-- Inline edges consume schema depth. A stored pack terminates the descent.
def fields (p : Prog) (off : Nat) (ty : Elem) :
    Nat → Result (List (Nat × BitsRep))
  | 0 => .error "recursive inline layout"
  | n + 1 => do
    match ty with
    | .bits b _ => return [(off, b)]
    | .pack pid _ reps =>
      let pd ← pack p pid
      unless pd.slotCount == reps.length do throw "pack layout mismatch"
      return (List.range pd.slotCount).map fun i => (off + 8*i, .int .u64)
    | .data tid _ =>
      let cl ← layout p tid
      let [arm] := cl.arms | throw "project the active variant before accessing fields"
      let parts ← arm.fields.mapM fun f => fields p (off + f.off) (layoutTy f.ty) n
      return parts.flatten

def access (s : Out) (write : Bool) (v off : Nat) (b : BitsRep) : Out :=
  let t := if write then s else s.bind v (bitsRep b)
  let sz := match bitsRep b with | .int k => size k | _ => .x64
  (t.words v).zipIdx.foldl (fun u (slot,i) =>
    let pos := off + i * 8
    if write then (u.get slot).mem true sz .x9 (.reg .x10) pos
    else (u.mem false sz .x9 (.reg .x10) pos).put slot) t

def transfer (p : Prog) (s : Out) (write : Bool) (ptr : Nat) (vs : List VReg) :
    Result Out := do
  let fs ← fields p 0 (← s.pointee ptr) (p.schema.length + 1)
  unless fs.length == vs.length do throw "memory operand count"
  return (vs.zip fs).foldl (fun t (v, off, b) => access t write v off b)
    (s.get ptr .x10)

def putTag (p : Prog) (s : Out) (tid arm ptr : Nat) : Result Out := do
  let cl ← layout p tid
  let (off,w) ← match cl.disc with
    | .unit => return s
    | .nicheZero off =>
      if arm != 0 then return s
      pure (off, IntWidth.u64)
    | .tag off w => pure (off,w)
  return ((s.get ptr .x10).imm .x9 arm).mem true (size w) .x9 (.reg .x10) off

def makePack (p : Prog) (s : Out) (pid arm : Nat) (tag : Option VReg)
    (ds xs : List VReg) : Result Out := do
  let pd ← pack p pid
  let some a := pd.arms[arm]? | throw "unknown pack arm"
  unless ds.length == pd.slotCount && xs.length == a.valTypes.length && xs.length ≤ ds.length do
    throw "pack operand count"
  let t ← match pd.disc, tag with
    | .tag, some v =>
      if arm ≥ 2^64 then throw "pack arm exceeds word range"
      pure (s.lit v arm)
    | .tag, none => throw "missing pack tag"
    | _, _ => pure s
  -- In particular, unused arm-zero slots include the niche itself.
  let t := (xs.zip ds).foldl (fun u (x,d) => u.alias x d (.int .u64)) t
  return (ds.drop xs.length).foldl (fun u d => u.lit d 0) t

def unpack (pd : PackDecl) (s : Out) (arm : Nat) (xs ds zs : List VReg) :
    Result Out := do
  let some a := pd.arms[arm]? | throw "unknown pack arm"
  unless ds.length == a.valTypes.length && ds.length ≤ xs.length do throw "open pack arity"
  let t := (xs.zip (ds.zip a.valTypes)).foldl (fun u (x,d,ty) => u.alias x d (valRep ty)) s
  return zs.foldl (fun u z => u.bind z .erased) t

def difference (s : Out) (a b d : Nat) : Out :=
  ((alu (s.args2 a b) .sub .u64).minus .x9 .x9 1).put d

def splitIndex (s : Out) (i len pre one post : Nat) : Out :=
  let t := (((s.bind one .erased).bind pre .len).bind post .len).copy i pre
  difference t len i post

def project (s : Out) (ptr d one : Nat) (f : FieldLayout) : Out :=
  let t := ((s.bind d (.ptr (layoutTy f.ty))).bind one .erased).get ptr
  (t.plus .x9 (.reg .x9) f.off).put d

def memory (p : Prog) (s : Out) (op : MemOp) : Result Out := do
  match op with
  | .load ptr _ _ _ _ ds _ | .take ptr _ _ _ _ _ ds _ => transfer p s false ptr ds
  | .store ptr _ _ _ _ xs | .put ptr _ _ _ _ _ xs _ => transfer p s true ptr xs
  | .putTag tid a ptr .. => putTag p s tid a ptr
  | .mkPack pid _ a _ _ tag ds _ xs .. => makePack p s pid a tag ds xs
  | .openPack pid _ _ _ xs _ ds zs _ => unpack (← pack p pid) s 0 xs ds zs
  | .splitCut lo hi _ cut len =>
    let t := ((s.bind lo .len).bind hi .len).copy cut lo
    return (alu (t.args2 len cut) .sub .u64).put hi
  | .splitIdxPos pre one post _ _ i len => return splitIndex s i len pre one post
  | .lenJoin d x y => return (alu ((s.bind d .len).args2 x y) .add .u64).put d
  | .lenBytes d stride len =>
    return (alu (((s.bind d .len).get len).imm .x10 stride) .mul .u64).put d
  | .oneLen d _ => return (s.bind d .len).lit d 1
  | .zeroLen d .. => return (s.bind d .len).lit d 0
  | .ptrSplit lo hi stride ptr len _ =>
    let r := s.rep ptr
    let t := ((s.alias ptr lo r).bind hi r).args2 ptr len
    return ((t.imm .x11 stride).emit
      (.madd .w64 (.reg .x9) (.reg .x10) (.reg .x11) (.reg .x9))).put hi
  | .ptrJoin d x _ => return s.alias x d (s.rep x)
  | .ptrField d one tid a i ptr _ =>
    let cl ← layout p tid
    let some arm := cl.arms[a]? | throw "unknown layout arm"
    let some f := arm.fields[i]? | throw "unknown field"
    return project s ptr d one f
  | .pushStack bytes a _ _ _ _ len ptr proof .. =>
    let padded := alignUp bytes 16
    unless a != 0 && (a &&& (a-1)) == 0 && a < 2^64 && padded < 2^64 do
      throw "invalid stack extent"
    let t := (((s.bind proof .erased).bind ptr (.ptr bytesTy)).bind len .len).lit len bytes
    -- Keep the previous SP in a private header below the aligned object.
    -- The current stack top selects it even across loop and join edges.
    let t := (t.plus .x10 .sp 0).minus .x9 .x10 padded
    let t := if a ≤ 16 then t else (t.imm .x11 (2^64-a)).emit
      (.andReg .w64 (.reg .x9) (.reg .x9) (.reg .x11))
    return (t.add [.subImm .w64 .sp (.reg .x9) 16 false,
                   .strUoff .x64 (.reg .x10) .sp 0]).put ptr
  | .popStack .. => return s.add [.ldrUoff .x64 (.reg .x9) .sp 0,
                                  .addImm .w64 .sp (.reg .x9) 0 false]
  | .freeCell ptr .. => return (s.get ptr .x0).call "rt_free_cell"
  | .staticPtr ptr len _ _ id =>
    let some st := p.lookupStatic? id | throw "unknown static"
    let some stride := st.elemTy.byteSize? .w64 p.schema | throw "unknown static element size"
    if stride == 0 then throw "zero static stride"
    let t := ((s.bind ptr (.ptr (layoutTy st.elemTy))).bind len .len).lit len (st.bytes.length / stride)
    return (t.addr .x9 (.static id 0)).put ptr
  | .mkFnPtr d fid sid => return ((s.bind d (.fn sid)).addr .x9 (.func fid)).put d
  | .mkClosure d sid _ ptr .. => return s.alias ptr d (.fn sid)

def acquire : SyncOrder → Bool
  | .acquire | .acqRel | .seqCst => true
  | _ => false

def release : SyncOrder → Bool
  | .release | .acqRel | .seqCst => true
  | _ => false

def atomicWidth : AtomicTy PoolRef → IntWidth
  | .scalar w => w
  | _ => .u64

-- x9 is the address, x10:x11 the observed pair, w14 the status.
-- No spills, calls or unrelated accesses in an exclusive sequence.
def Out.retry (s : Out) (l : Label) :=
  s.item (.symCbz .w32 true (.reg .x14) (.label l))

def Out.pairRead (s : Out) (acq : Bool) :=
  s.emit (.ldxp acq (.reg .x10) (.reg .x11) (.reg .x9))

-- On v8.0 the two halves of LDXP can tear. Only a successful STXP
-- validates the snapshot, including on the mismatch path of pair CAS.
def Out.validatePair (s : Out) (l : Label) :=
  (s.emit (.stxp false (.reg .x14) (.reg .x10) (.reg .x11) (.reg .x9))).retry l

def atomicRead (s : Out) (ty : AtomicTy PoolRef) (ord : SyncOrder) (ptr : Nat)
    (ds : List VReg) : Result Out := do
  let t := s.get ptr
  match ty, ds with
  | .pair128 _, [lo,hi] =>
    let l := t.labels.size
    let t := (((t.reserve 1).mark l).pairRead (acquire ord)).validatePair l
    return (t.put lo .x10).put hi .x11
  | .pair128 _, _ => throw "expected two atomic load results"
  | _, [d] =>
    let w := atomicWidth ty
    let t := t.bind d (.int w)
    let t := if acquire ord then t.emit (.ldar (size w) (.reg .x10) (.reg .x9))
             else t.mem false (size w) .x10 (.reg .x9)
    return t.put d .x10
  | _, _ => throw "expected one atomic load result"

def atomicWrite (s : Out) (ty : AtomicTy PoolRef) (ord : SyncOrder) (ptr : Nat)
    (xs : List VReg) : Result Out := do
  let t := s.get ptr
  match ty, xs with
  | .pair128 _, [lo,hi] =>
    let l := t.labels.size
    let t := (((t.get lo .x12).get hi .x13).reserve 1).mark l
    return ((t.pairRead false).emit
      (.stxp (release ord) (.reg .x14) (.reg .x12) (.reg .x13) (.reg .x9))).retry l
  | .pair128 _, _ => throw "expected two atomic store inputs"
  | _, [x] =>
    let sz := size (atomicWidth ty)
    let t := t.get x .x10
    if release ord then return t.emit (.stlr sz (.reg .x10) (.reg .x9))
    return t.mem true sz .x10 (.reg .x9)
  | _, _ => throw "expected one atomic store input"

def rmw (s : Out) (a : AtomicRmwOp) (w : IntWidth) (ord : SyncOrder)
    (ptr x : Nat) (dst : Option VReg) : Out :=
  let l := s.labels.size
  let t := (((s.get ptr).get x .x11).reserve 1).mark l
  let d := A64ValReg.reg .x12
  let old := A64ValReg.reg .x10
  let v := A64ValReg.reg .x11
  let op := match a with
    | .add => A64Instr.addReg .w64 d old v
    | .sub => .subReg .w64 d old v
    | .and => .andReg .w64 d old v
    | .or => .orrReg .w64 d old v
    | .xor => .eorReg .w64 d old v
    | .xchg => .orrReg .w64 d .xzr v
  let t := (t.add [.ldxr (size w) (acquire ord) old (.reg .x9), op,
    .stxr (size w) (release ord) (.reg .x14) d (.reg .x9)]).retry l
  match dst with
  | none => t
  | some v => (t.bind v (.int w)).put v .x10

def compareSwap (s : Out) (ty : AtomicTy PoolRef) (succ fail : SyncOrder) (ptr : Nat)
    (exp des old : List VReg) (ok : Nat) : Result Out := do
  let l := s.labels.size
  let bad := l+1
  let done := l+2
  let acq := acquire succ || acquire fail
  let t := (s.reserve 3).get ptr
  let t ← match ty, exp, des, old with
    | .pair128 _, [a,b], [c,d], [_,_] =>
      let t := (((t.get a .x12).get b .x13).get c .x0).get d .x1
      let t := (((t.mark l).pairRead acq).cmp .x10 .x12).cond .ne bad
      pure (((t.cmp .x11 .x13).cond .ne bad).emit
        (.stxp (release succ) (.reg .x14) (.reg .x0) (.reg .x1) (.reg .x9)))
    | .pair128 _, _, _, _ => throw "expected atomic pairs"
    | _, [a], [b], [d] =>
      let w := atomicWidth ty
      let t := (((t.bind d (.int w)).get a .x12).get b .x13).mark l
      let t := t.emit (.ldxr (size w) acq (.reg .x10) (.reg .x9))
      pure (((t.cmp .x10 .x12).cond .ne bad).emit
        (.stxr (size w) (release succ) (.reg .x14) (.reg .x13) (.reg .x9)))
    | _, _, _, _ => throw "invalid compare-exchange operands"
  let t := (((t.retry l).imm .x12 1).jump done).mark bad
  let t := match ty with | .pair128 _ => t.validatePair l | _ => t
  let t := ((t.imm .x12 0).mark done).put ok .x12
  return (old.zip [A64Reg.x10,.x11]).foldl (fun u (d,r) => u.put d r) t

def fence (s : Out) : FenceKind → Out
  | .compiler => s
  | .globalExpedited => s.call "rt_global_barrier"
  | .mem .acquire _ => s.emit (.dmb .ishld)
  | .mem .storeStore _ => s.emit (.dmb .ishst)
  | .mem _ _ => s.emit (.dmb .ish)

def effect (s : Out) (op : EffectOp) : Result Out := do
  match op with
  | .ioEmit x _ => return (s.get x .x0).call "rt_io_emit"
  | .mmioLoad d w addr _ =>
    return (((s.bind d (.int w)).get addr).mem false (size w) .x10 (.reg .x9)).put d .x10
  | .mmioStore w addr x _ => return (s.args2 addr x).mem true (size w) .x10 (.reg .x9)
  | .atomicLoad ty ord _ ptr _ _ _ _ _ ds _ => atomicRead s ty ord ptr ds
  | .atomicStore ty ord _ ptr _ xs .. => atomicWrite s ty ord ptr xs
  | .atomicRmw a w ord _ ptr _ x dst .. => return rmw s a w ord ptr x dst
  | .atomicCas ty _ succ fail _ ptr _ exp des old ok .. =>
    compareSwap s ty succ fail ptr exp des old ok
  | .fence kind _ xs ds =>
    unless xs.length == ds.length do throw "fence upgrade arity"
    return (xs.zip ds).foldl (fun u (x,d) => u.alias x d (u.rep x)) (fence s kind)
  | .cpuRelax _ => return s.emit .yield
  | .atomicWaitEq _ ptr _ exp .. =>
    -- The runtime consumes the low 32 bits of x1 as the futex value.
    return ((s.get ptr .x0).get exp .x1).call "rt_futex_wait_eq"

def step (p : Prog) (s : Out) : Instr → Result Out
  | .pure op args d => compute s op args d
  | .mem op => memory p s op
  | .effect op => effect s op
  | .ghost op => .ok (ghost s op)

-- Private slot runs grow toward lower addresses. Their last slot is
-- therefore byte zero when passing a conventional ascending buffer.
def Out.buffer (s : Out) (r : A64Reg) (base count : Nat) : Out :=
  s.minus r .x29 (8 * (base + count))

def wordCount (ts : List (ValTy PoolRef)) : Nat :=
  ts.foldl (fun n ty => n + match valRep ty with
    | .erased => 0 | .vec w _ => w.byteSize / 8 | _ => 1) 0

def Out.caps (s : Out) (cs : CapPorts) : Out :=
  cs.foldl (fun u (c,ty) => match ty with
    | .threadHandle _ fn _ => { u with children := (c,fn) :: u.children }
    | _ => u) s

-- The runtime transports two results. For wider tuples (including IRIW)
-- pass a final pointer to disjoint parent slots for the remaining words.
-- Only the 64-byte argument area may be reused before joining.
def spawn (p : Prog) (s : Out) (l fn : Nat) (rs : List VReg) (dst cap : Nat) : Result Out := do
  let some f := p.lookupFunc? fn | throw "unknown worker"
  let extra := wordCount f.retVals - 2
  let args := rs.flatMap s.words
  let used := args.length + (if extra == 0 then 0 else 1)
  let count := max rs.length used
  if count > 8 then throw "worker exceeds eight argument words"
  let base := s.nextSlot
  let buf := base + extra
  let t := (s.space (extra+8)).buffer .x1 buf 8
  let t := args.zipIdx.foldl (fun u (v,i) =>
    (u.get v).mem true .x64 .x9 (.reg .x1) (8*i)) t
  let t := if extra == 0 then t else
    (t.buffer .x9 base extra).mem true .x64 .x9 (.reg .x1) (8*args.length)
  let t := (List.range' used (count-used)).foldl (fun u i =>
    u.emit (.strUoff .x64 .xzr (.reg .x1) i)) t
  let t := (((t.addr .x0 (.func fn)).imm .x2 count).call "rt_spawn").zero .x0 (l+1)
  let t := (t.put dst .x0).jump l
  return { t with
    nextSlot := buf, children := (cap,fn) :: t.children,
    results := if extra == 0 then t.results else (dst,base) :: t.results }

def joinThread (p : Prog) (s : Out) (id cap : Nat) (ds : List VReg) : Result Out := do
  let some fn := s.children.lookup cap | throw "unknown thread signature"
  let some f := p.lookupFunc? fn | throw "unknown worker"
  unless f.retVals.length == ds.length do throw "join result arity"
  let t := s.ports (ds.zip f.retVals)
  let ws := ds.flatMap t.words
  let buf := t.nextSlot
  let t := (((t.space 2).get id .x0).buffer .x1 buf 2).call "rt_join"
  let t := match ws with
    | [] => t
    | [a] => t.put a .x0
    | a :: b :: _ => (t.put a .x0).copy buf b
  if ws.length ≤ 2 then return t
  let some base := s.results.lookup id | throw "wide join requires local result storage"
  return (ws.drop 2).reverse.zipIdx.foldl (fun u (v,i) => u.copy (base+i) v) t

def selectTwo (s : Out) (l : Label) (cond : A64Cond) := (s.cond cond l).jump (l+1)

def dispatch (s : Out) (l n : Nat) : Result Out := do
  if n == 0 then throw "empty dispatch"
  let t := (List.range (n-1)).foldl (fun u i =>
    ((u.imm .x10 i).cmp .x9 .x10).cond .eq (l+i)) s
  return t.jump (l+n-1)

def matchTest (p : Prog) (s : Out) (l n tid ptr : Nat) : Result Out := do
  let cl ← layout p tid
  unless cl.arms.length == n do throw "container arm count"
  match cl.disc with
  | .unit => return s.jump l
  | .tag off w => dispatch ((s.get ptr).mem false (size w) .x9 (.reg .x9) off) l n
  | .nicheZero off =>
    unless n == 2 do throw "niche arm count"
    return (((s.get ptr).mem false .x64 .x9 (.reg .x9) off).zero .x9 l).jump (l+1)

def packTest (p : Prog) (s : Out) (l n pid : Nat) (tag : Option VReg)
    (xs : List VReg) : Result Out := do
  let pd ← pack p pid
  unless pd.arms.length == n do throw "pack arm count"
  match pd.disc with
  | .unit => return s.jump l
  | .tag =>
    let some v := tag | throw "missing tag"
    dispatch (s.get v) l n
  | .nicheNull i | .nicheZero i =>
    unless n == 2 do throw "niche arm count"
    let some v := xs[i]? | throw "missing niche slot"
    return ((s.get v).zero .x9 l).jump (l+1)

def alignment (s : Out) (ptr a : Nat) : Result Out := do
  unless a != 0 && a < 2^64 && (a &&& (a-1)) == 0 do throw "invalid alignment"
  return ((s.get ptr).imm .x10 (a-1)).emit (.andsReg .w64 .xzr (.reg .x9) (.reg .x10))

def divideLen (s : Out) (l len stride d : Nat) : Result Out := do
  if stride == 0 || stride ≥ 2^64 then throw "invalid stride"
  let t := (((s.bind d .len).get len).imm .x10 stride).add [
    .udiv .w64 (.reg .x11) (.reg .x9) (.reg .x10),
    .msub .w64 (.reg .x9) (.reg .x11) (.reg .x10) (.reg .x9)]
  let t := t.item (.symCbz .w64 true (.reg .x9) (.label (l+1)))
  return (t.put d .x11).jump l

def binaryTest (p : Prog) (s : Out) (l : Label) (c : NarrowCond) : Result Out := do
  match c with
  | .brNz x d =>
    let t := s.get x
    let t := match s.rep x with | .len => t.bind d .erased | _ => t.put d
    return (t.zero .x9 (l+1)).jump l
  | .brLt x len d | .brLe x len d =>
    let cond := match c with | .brLt .. => A64Cond.cc | _ => .ls
    return selectTwo (((s.args2 x len).put d).cmp .x9 .x10) l cond
  | .brUnconsLen len _ eq one tail =>
    let t := (((s.bind eq .erased).bind one .erased).bind tail .len).get len
    return (((t.zero .x9 l).minus .x9 .x9 1).put tail).jump (l+1)
  | .brTakeBytes len k _ one tail =>
    let t := (s.bind one .erased).bind tail .len
    if k ≥ 2^64 then return t.jump (l+1)
    let t := (((t.get len).imm .x10 k).cmp .x9 .x10).cond .cc (l+1)
    return ((alu t .sub .u64).put tail).jump l
  | .brAdj ptr len other eq =>
    let t := alu ((s.bind eq .erased).args2 ptr len) .add .u64
    return selectTwo ((t.get other .x10).cmp .x9 .x10) l .eq
  | .brAligned ptr a d => return selectTwo (← alignment (s.bind d .erased) ptr a) l .eq
  | .brDivLen len stride d => divideLen s l len stride d
  | .brPoolCastPod ty ptr len d dl =>
    let some a := ty.align? .w64 p.schema | throw "unknown Pod alignment"
    let some n := ty.byteSize? .w64 p.schema | throw "unknown Pod size"
    if a == 1 then return ← divideLen (s.alias ptr d (.ptr (layoutTy ty))) l len n dl
    let t ← alignment s ptr a
    divideLen ((t.cond .ne (l+1)).alias ptr d (.ptr (layoutTy ty))) l len n dl
  | .brAllocCell bytes a minA _ _ _ len ptr proof .. =>
    let t := ((s.bind proof .erased).bind ptr (.ptr bytesTy)).bind len .len
    if minA ≥ 2^64 then return t.jump (l+1)
    let t := (((t.get bytes .x0).get a .x1).imm .x9 minA).cmp .x1 .x9
    let t := ((t.cond .cc (l+1)).call "rt_alloc_aligned").zero .x0 (l+1)
    return ((t.put ptr .x0).copy bytes len).jump l
  | .brHasFeat .. => return s.jump (l+1)
  | .brSpawn fn rs _ _ _ dst cap _ => spawn p s l fn rs dst cap
  | _ => throw "expected binary test"

def test (p : Prog) (s : Out) (l n : Nat) (c : NarrowCond) : Result Out := do
  match c with
  | .brSwitch x count =>
    unless n == count + 1 do throw "switch arm count"
    dispatch (s.get x) l n
  | .brMatch tid ptr .. => matchTest p s l n tid ptr
  | .brOpenPack pid _ _ tag xs .. => packTest p s l n pid tag xs
  | .brLtIdx i j .. =>
    unless n == 3 do throw "index comparison needs three arms"
    let t := (s.args2 i j).cmp .x9 .x10
    return ((t.cond .cc l).cond .eq (l+1)).jump (l+2)
  | _ =>
    unless n == 2 do throw "binary branch arm count"
    binaryTest p s l c

def armEntry (p : Prog) (s : Out) (c : NarrowCond) (k : Nat) : Result Out := do
  match c with
  | .brLtIdx i j len _ _ pre one post rem =>
    let (a,b) := if k == 2 then (j,i) else (i,j)
    let t := splitIndex s a len pre one post
    if k == 1 then return t
    return difference t b a rem
  | .brMatch tid ptr _ _ (.pool arms) =>
    let cl ← layout p tid
    let some arm := cl.arms[k]? | throw "unknown arm"
    let some ds := arms[k]? | throw "missing projections"
    unless ds.length == arm.fields.length do throw "projection count"
    return (ds.zip arm.fields).foldl (fun u ((d,one),f) => project u ptr d one f) s
  | .brOpenPack pid _ _ _ xs _ specs =>
    let some a := specs[k]? | throw "missing arm binders"
    unpack (← pack p pid) s k xs a.valDsts a.zeroWitDsts
  | _ => return s

/-! The integer calling sequence flattens runtime values into words.
The first eight arguments travel in x0..x7. A normal call temporarily
extends SP, while a tail transfer reuses the incoming stack area above FP. -/

def stackSize (ws : List Nat) := alignUp ((ws.length - 8) * 8) 16

def incoming (s : Out) (ws : List Nat) : Out :=
  let t := (ws.zip a64ArgRegs).foldl (fun u (v,r) => u.put v r) s
  let t := (ws.drop 8).zipIdx.foldl (fun u (v,i) =>
    (u.mem false .x64 .x9 (.reg .x29) (16+8*i)).put v) t
  { t with incoming := stackSize ws }

def outgoing (s : Out) (ws : List Nat) (tail : Bool) : Result Out := do
  let n := stackSize ws
  if tail && n > s.incoming then throw "tail call grows incoming stack area"
  let t := if tail then s else s.adjust true n
  let t := (ws.zip a64ArgRegs).foldl (fun u (v,r) => u.get v r) t
  let (b,off) := if tail then (A64BaseReg.reg .x29,16) else (.sp,0)
  return (ws.drop 8).zipIdx.foldl (fun u (v,i) =>
    (u.get v).mem true .x64 .x9 b (off+8*i)) t

structure Callee where
  returns : List (ValTy PoolRef)
  retCaps : List (CapTy PoolRef)
  jump : A64Item
  args : List VReg
  indirect : Option (VReg × Bool) := none

def resolve (p : Prog) (s : Out) (target : CallTarget) (args : List VReg)
    (tail : Bool) : Result Callee := do
  match target with
  | .direct fid =>
    let some f := p.lookupFunc? fid | throw "unknown function"
    return { returns := f.retVals, retCaps := f.retCaps, args, jump := .symBranch (!tail) (.func fid) }
  | .extern id =>
    let some e := p.lookupExtern? id | throw "unknown extern"
    return {
      returns := e.sig.retVals, retCaps := e.sig.retCaps, args
      jump := .symBranch (!tail) (.extern id e.name) }
  | .indirect v | .closure v =>
    let .fn sid := s.rep v | throw "missing function pointer type"
    let some sig := p.sigs.lookup? sid | throw "unknown function signature"
    let env := match target with | .closure _ => true | _ => false
    return {
      returns := sig.retVals, retCaps := sig.retCaps, args := if env then v :: args else args
      jump := .raw (if tail then .br .x16 else .blr .x16)
      indirect := some (v,env) }

def transferCall (s : Out) (c : Callee) (args : List Nat) (tail : Bool) : Result Out := do
  let t ← outgoing s args tail
  let t := match c.indirect with
    | none => t
    | some (v,env) =>
      let t := t.get v .x16
      if env then t.mem false .x64 .x16 (.reg .x16) else t
  if tail then return t.leave.item c.jump
  return (t.item c.jump).adjust false (stackSize args)

def invoke (p : Prog) (s : Out) (target : CallTarget) (args ds cs : List Nat) :
    Result Out := do
  let c ← resolve p s target args false
  unless ds.length == c.returns.length do throw "call result arity"
  let t := (s.ports (ds.zip c.returns)).caps (cs.zip c.retCaps)
  let ws := ds.flatMap t.words
  let extra := ws.length - 2
  let base := t.nextSlot
  let args := c.args.flatMap s.words
  let (t,args) := if extra == 0 then (t,args) else
    let u := ((t.space (extra+1)).buffer .x9 base extra).put (base+extra)
    (u,args ++ [base+extra])
  let t ← transferCall t c args false
  let t := (ws.zip [A64Reg.x0,.x1]).foldl (fun u (v,r) => u.put v r) t
  return (ws.drop 2).reverse.zipIdx.foldl (fun u (v,i) => u.copy (base+i) v) t

structure Scope where
  resultPtr : Option Nat := none
  joins : List (JoinId × Label × ValPorts) := []
  head : Option (Label × ValPorts) := none

def sendResults (s : Out) (ctx : Scope) (vs : List VReg) : Out :=
  let ws := vs.flatMap s.words
  let t := (ws.zip a64ArgRegs).foldl (fun u (v,r) => u.get v r) s
  let t := match ctx.resultPtr with
    | none => t
    | some ptr =>
      -- A tail transfer from the process entry has no caller-owned buffer.
      let l := t.labels.size
      let t := ((t.reserve 1).get ptr .x10).zero .x10 l
      let t := (ws.drop 2).zipIdx.foldl (fun (u : Out) (v,i) =>
        (u.get v).mem true .x64 .x9 (.reg .x10) (8*i)) t
      t.mark l
  t.leave.emit (.ret .x30)

mutual
def lower (p : Prog) (ctx : Scope) (s : Out) : Expr → Result Out
  | .step i next => do
    let t ← step p s i
    lower p ctx t next
  | .call target args _ ds cs _ _ next => do
    let t ← invoke p s target args ds cs
    lower p ctx t next
  | .threadJoin id cap ds _ _ next => do
    let t ← joinThread p s id cap ds
    lower p ctx t next
  | .jp j ps cs _ body cont => do
    let l := s.labels.size
    let t := ((s.reserve 1).ports ps).caps cs
    let t ← lower p { ctx with joins := (j,l,ps) :: ctx.joins } t cont
    lower p ctx (t.mark l) body
  | .loop init _ _ ps cs _ body => do
    let l := s.labels.size
    let t ← parallel (((s.reserve 1).ports ps).caps cs) init ps
    lower p { ctx with head := some (l,ps) } (t.mark l) body
  | .branch c arms => do
    let l := s.labels.size
    let n := arms.length
    if n == 0 then throw "empty branch"
    let t ← test p (s.reserve n) l n c
    lowerArms p ctx t c l 0 arms
  | .jmp j args .. => do
    let some (l,ps) := ctx.joins.lookup j | throw "unbound join"
    return (← parallel s args ps).jump l
  | .contLoop args .. => do
    let some (l,ps) := ctx.head | throw "no enclosing loop"
    return (← parallel s args ps).jump l
  | .tailCall target args .. => do
    let c ← resolve p s target args true
    let ws := c.args.flatMap s.words
    if ctx.resultPtr.isNone && wordCount c.returns > 2 then
      let nullSlot := s.nextSlot
      return ← transferCall ((s.space 1).lit nullSlot 0) c (ws ++ [nullSlot]) true
    transferCall s c (ws ++ ctx.resultPtr.toList) true
  | .ret vs .. => .ok (sendResults s ctx vs)
  | .exit v _ => .ok ((s.get v .x0).call "rt_exit")
  | .trap _ => .ok (s.emit (.brk 0))

def lowerArms (p : Prog) (ctx : Scope) (s : Out) (c : NarrowCond) (l k : Nat) :
    List Expr → Result Out
  | [] => .ok s
  | a :: rest => do
    let t ← armEntry p (s.mark (l+k)) c k
    let t ← lower p ctx t a
    lowerArms p ctx t c l (k+1) rest
end

def function (p : Prog) (f : Func) : Result A64Func := do
  let s : Out := {
    reps := Array.replicate f.numVals (.int .u64)
    nextSlot := f.numVals, slots := f.numVals }
  let s := (s.ports f.paramVals).caps f.paramCaps
  let ws := f.paramVals.flatMap fun (v,_) => s.words v
  let wide := f.id != p.main && wordCount f.retVals > 2
  let ptr := if wide then some s.nextSlot else none
  let s := if wide then { (s.space 1) with nextSlot := s.nextSlot + 1 } else s
  let t := incoming s (ws ++ ptr.toList)
  finish f (← lower p { resultPtr := ptr } t f.body)

end SeedAArch64

/-- Lower a verified, preorder-dense LambekIR program to relocatable chunks. -/
def lowerSeedAArch64 (p : Prog) : Except String A64Prog := do
  unless p.wordWidth == .w64 do throw "lowerSeedAArch64 requires 64-bit words"
  unless wordPacks p.packs do throw "seed pack slots must fit one word"
  let fs ← p.funcs.mapM (SeedAArch64.function p)
  let ss := p.statics.map fun st => A64Static.mk st.id st.align st.bytes st.relocs
  return { main := p.main, funcs := fs, statics := ss }

end LambekBackend
