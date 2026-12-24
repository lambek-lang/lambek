import LambekEmit.RuntimeABI
import LambekSpec.RichFacts
import LambekSpec.Passes.StructOpt

/-! Host-only LLVM lowering. Keep SSA names in the verifier's original numbering
until erasing witnesses. A moved register aliases an operand, never a new allocation. -/
namespace LambekEmit
open LambekSpec LambekSpec.Verify LambekSpec.RichFacts

abbrev CertLiveSite := FuncId × List Nat × Nat
abbrev CertLivePlan := List CertLiveSite

namespace LLVM

private def csv := String.intercalate ", "
private def intTy (w : IntWidth) := s!"i{w.bitWidth}"
private def vectorTy (s : SimdShape) := s!"<{s.laneCount} x i{s.laneBits}>"
private def fn (k : Nat) := s!"@fn_{k}"
private def cc : CallConv → String
  | .fast => "fastcc "
  | .sysv | .bare => ""

-- A tagged pack need not have a memory layout. If its arms overlay a pointer
-- and a word, carry both components in SSA to preserve pointer provenance.
private inductive Ty where
  | word | ptr | vec (s : SimdShape) | mixed (bytes : Nat)
  deriving DecidableEq, Inhabited

private def Ty.ir : Ty → String
  | .word => "i64"
  | .ptr => "ptr"
  | .vec s => vectorTy s
  | .mixed n => "<{ ptr, i" ++ toString (8*n) ++ " }>"

private def Ty.size : Ty → Nat
  | .vec s => s.byteSize
  | .mixed n => 8+n
  | _ => 8

private def Ty.zero : Ty → String
  | .ptr => "null"
  | .word => "0"
  | _ => "zeroinitializer"

private def slotTy (p : Env) : Nat → PackId → Nat → Ty
  | 0, _, _ => .word
  | fuel+1, k, i => Id.run do
    let rep := (p.reps.get k >>= fun row => row[i]?).map Slot.rep
    match rep with
    | some .ptr | some .optPtr => return .ptr
    | _ => pure ()
    let some pd := p.packIndex.get k | return .word
    let ts := pd.arms.filterMap fun a => a.valTypes[i]?.map fun
      | .ptr .. | .fnPtr .. | .closure .. | .mmioPtr .. | .threadId .. => Ty.ptr
      | .bits (.vec s) => .vec s
      | .packSlot id _ _ j .. => slotTy p fuel id j
      | _ => .word
    -- A stored word can carry code pointers. Preserve their provenance
    -- when every payload is a pointer, keeping the slot eight bytes wide.
    if let some (.word _) := rep then
      return if !ts.isEmpty && ts.all (· == .ptr) then .ptr else .word
    -- A tagged sum can overlay different lane shapes, widths or pointer
    -- payloads. Keep the widest bits and a separate provenance component.
    let mut bits := Ty.word
    let mut bytes := 0
    let mut ptr := false
    for t in ts do
      match t with
      | .ptr => ptr := true
      | .mixed n =>
        ptr := true
        bytes := max bytes n
      | _ =>
        bytes := max bytes t.size
        if t.size > bits.size then bits := t
    return if !ptr then bits else if bytes > 0 then .mixed bytes else .ptr

private def lower (p : Env) (v : V) : Option Ty :=
  match v with
  | .threadId .. => some .ptr
  | .packSlot k _ _ j .. => some (slotTy p p.packs.length k j)
  | _ => match lowerVal p v with
    | none => none
    | some .ptr => some .ptr
    | some (.bits (.vec s)) => some (.vec s)
    | some (.pack k j) => some (slotTy p p.packs.length k j)
    | _ => some .word

private def params (p : Env) (f : Func) := f.paramVals.filterMap (lower p ·.2)
private def results (p : Env) (f : Func) := f.retVals.filterMap (lower p)

-- YMM/ZMM calling conventions vary with target-features. Use a single
-- register ABI across feature boundaries, including indirect calls.
private def Ty.abi (t : Ty) : String :=
  match t with
  | .vec s => if s.byteSize > 16 then s!"[{s.byteSize/16} x <16 x i8>]" else t.ir
  | _ => t.ir

private def retTy : List Ty → String
  | [] => "void"
  | [t] => t.abi
  | ts => "{ " ++ csv (ts.map Ty.abi) ++ " }"

private def capFeat? : C → Option IsaFeat
  | .feat a => some a
  | _ => none

private def fnFeats (f : Func) : List IsaFeat :=
  f.paramCaps.filterMap (capFeat? ·.2)

-- Only parameter capabilities hold throughout a caller. A local brHasFeat
-- permits the call but cannot enable its ISA for the enclosing function.
private def callAttr (caller callee : List IsaFeat) : String :=
  if callee.all caller.contains then "" else " noinline"

private def targetFeatures (arch : TargetArch) (fs : List IsaFeat) : String :=
  let names := fs.eraseDups.filterMap fun f => match arch,f with
    | .x86_64,.cx16 => some "+cx16"
    | .x86_64,.ssse3 => some "+ssse3"
    | .x86_64,.pclmul => some "+pclmul"
    | .x86_64,.popcnt => some "+popcnt"
    | .x86_64,.avx2 => some "+avx2,+bmi,+bmi2"
    | .x86_64,.fma3 => some "+fma"
    | .x86_64,.vpclmul => some "+vpclmulqdq"
    | .x86_64,.avx512 => some "+avx512f,+avx512bw,+avx512vl"
    | .x86_64,.vnni => some "+avx512vnni"
    | .aarch64,.pclmul | .aarch64Darwin,.pclmul => some "+aes"
    | .aarch64,.vnni | .aarch64Darwin,.vnni => some "+dotprod"
    | .aarch64,.neon | .aarch64Darwin,.neon => some "+neon"
    | _,_ => none
  String.intercalate "," names

private structure Worker where
  path : List Nat
  args : List VReg
  forwarded : List (Option VReg)
  code : String

private structure Context where
  arch : TargetArch
  p : Env
  f : Func
  ff : FuncFacts
  values : Array (VReg × ValFact)
  feats : List IsaFeat
  certLive : CertLivePlan := []
  factsByRevPath : List (List Nat × CertFuncFacts) := []
  here : CertFuncFacts := {}
  wrappers : Table Worker := .nil

-- Keep interval endpoints symbolic while discovering a worker's free
-- inputs. A split whose suffix is never demanded need not capture the
-- original length. Moves and same-representation pack slots are aliases.
private inductive Operand where
  | text (x : String)
  | capture (r : VReg)
  | binary (op : String) (x y : Operand)
  | offset (base len : Operand) (stride : Nat)

private structure Out where
  code : Array String := #[]
  allocas : Array String := #[]
  names : Array (Option Operand) := #[]
  outlining : Bool := false
  captures : List VReg := []
  exits : List (Nat × List Operand) := []
  serial : Nat := 0
  workers : List FuncId := []
  decls : List String := []
  certified : Nat := 0
  -- SSA pointers into immutable byte ranges and vectors drawn from them.
  shufflePtrs : List VReg := []
  shuffleIndices : List VReg := []

private abbrev M := ReaderT Context (StateT Out (Except String))

private def need {α} (o : Option α) (what : String) : M α := do
  let some x := o | throw s!"missing {what}"
  return x

private def fact (r : Nat) : M ValFact := do
  let (k,z) ← need (← read).values[r]? s!"fact for v{r}"
  unless r == k do throw "non-dense fact table"
  return z

private def typeOfReg (r : Nat) : M (Option Ty) := do
  return lower (← read).p (← fact r).ty

private def ty (r : Nat) : M Ty := do need (← typeOfReg r) s!"runtime type for v{r}"

private def live (rs : List Nat) : M (List Nat) :=
  rs.filterM fun r => do return (← typeOfReg r).isSome

private def operand (r : Nat) : M Operand := do
  need (← get).names[r]?.join s!"operand v{r}"

private def bindOperand (r : Nat) (x : Operand) : M Unit :=
  modify fun s => {s with names := s.names.set! r (some x)}

private def bindReg (r : Nat) (x : String) := bindOperand r (.text x)

private def move (d r : Nat) : M Unit := do
  if (← typeOfReg d).isSome then bindOperand d (← operand r)

-- Splitting a byte interval or changing its element view cannot introduce
-- new bytes. Do not propagate this property through pointer joins.
private def shuffleView (r : VReg) (ds : List VReg) : M Unit := do
  if (← get).shufflePtrs.contains r then
    modify fun s => {s with shufflePtrs := ds ++ s.shufflePtrs}

private def markIndices (d : VReg) : M Unit :=
  modify fun s => {s with shuffleIndices := d :: s.shuffleIndices}

private def fresh (base : String) : M String := do
  let n := (← get).serial
  modify fun s => {s with serial := n+1}
  return base ++ toString n

private def line (x : String) : M Unit :=
  modify fun s => {s with code := s.code.push x}

private def instr (x : String) := line ("  " ++ x)

private def tmp (rhs : String) : M String := do
  let v ← fresh "%t"
  instr s!"{v} = {rhs}"
  return v

private def assign (d : Nat) (rhs : String) : M Unit := do bindReg d (← tmp rhs)

private def stack (t : String) (a : Nat := 8) : M String := do
  let v ← fresh "%slot"
  modify fun s => {s with allocas := s.allocas.push s!"  {v} = alloca {t}, align {a}"}
  return v

private def declare (decl : String) : M Unit := do
  unless (← get).decls.contains decl do modify fun s => {s with decls := decl :: s.decls}

private def gep (base off : String) := tmp s!"getelementptr inbounds i8, ptr {base}, i64 {off}"

private def materialize : Operand → M String
  | .text x => pure x
  | .capture r => do
    unless (← get).captures.contains r do modify fun s => {s with captures := r::s.captures}
    return s!"%env{r}"
  | .binary op x y => do tmp s!"{op} i64 {← materialize x}, {← materialize y}"
  | .offset p n stride => do
    let off ← tmp s!"mul i64 {stride}, {← materialize n}"
    gep (← materialize p) off

private def val (r : Nat) : M String := do materialize (← operand r)

private def interval (r : Nat) (x : Operand) : M Unit := do
  if (← get).outlining then bindOperand r x else bindReg r (← materialize x)

private def offset (base : String) (n : Nat) : M String := do
  if n == 0 then return base
  gep base (toString n)

private def narrowWord (t x : String) : M String := do
  if t == "i64" then return x
  tmp s!"trunc i64 {x} to {t}"

private def extend (t x : String) (signed := false) : M String := do
  if t == "i64" then return x
  let op := if signed then "sext" else "zext"
  tmp s!"{op} {t} {x} to i64"

private def unary (op : UnOp) (x : String) : M String := do
  let w := match op with | .sext w => w | _ => (op.resultWidth .w64)
  let t := intTy w
  let a ← narrowWord t x
  let v ← match op with
    | .trunc _ | .sext _ | .bswap .u8 => pure a
    | .bnot _ => tmp s!"xor {t} {a}, -1"
    | .clz _ | .ctz _ | .bswap _ | .popcnt _ => do
      let name := match op with
        | .clz _ => "ctlz" | .ctz _ => "cttz" | .popcnt _ => "ctpop" | _ => "bswap"
      let flag := name == "ctlz" || name == "cttz"
      let sig := if flag then t ++ ", i1" else t
      let arg := if flag then a ++ ", i1 false" else a
      declare s!"declare {t} @llvm.{name}.{t}({sig})"
      tmp s!"call {t} @llvm.{name}.{t}({t} {arg})"
  extend t v (match op with | .sext _ => true | _ => false)

private def alu (op : AluOp) (w : IntWidth) (dst : VReg) (x y : String) : M String := do
  let t := intTy w
  let flags := match (← read).here.noWrapSites.lookup dst with
    | some .nuw => " nuw"
    | some .nsw => " nsw"
    | some .both => " nuw nsw"
    | none => ""
  let a ← narrowWord t x
  let b ← narrowWord t y
  let z ← match op with
    | .umulhi | .smulhi => do
      let ext := if op == .umulhi then "zext" else "sext"
      let wide := s!"i{2*w.bitWidth}"
      let u ← tmp s!"{ext} {t} {a} to {wide}"
      let v ← tmp s!"{ext} {t} {b} to {wide}"
      let prod ← tmp s!"mul {wide} {u}, {v}"
      let hi ← tmp s!"lshr {wide} {prod}, {w.bitWidth}"
      tmp s!"trunc {wide} {hi} to {t}"
    | .shl | .shr | .sar => do
      let k ← tmp s!"and {t} {b}, {w.bitWidth-1}"
      let shift := match op with | .shl => "shl" ++ flags | .shr => "lshr" | _ => "ashr"
      tmp s!"{shift} {t} {a}, {k}"
    | .rol | .ror => do
      let rot := if op == .rol then "fshl" else "fshr"
      declare s!"declare {t} @llvm.{rot}.{t}({t}, {t}, {t})"
      tmp s!"call {t} @llvm.{rot}.{t}({t} {a}, {t} {a}, {t} {b})"
    | .eq | .lt | .le | .slt | .sle => do
      let pred := match op with
        | .eq => "eq" | .lt => "ult" | .le => "ule" | .slt => "slt" | _ => "sle"
      let c ← tmp s!"icmp {pred} {t} {a}, {b}"
      tmp s!"zext i1 {c} to {t}"
    | .add | .sub | .mul | .and | .or | .xor =>
      let name := match op with
        | .add => "add" ++ flags | .sub => "sub" ++ flags | .mul => "mul" ++ flags
        | .and => "and" | .or => "or" | _ => "xor"
      tmp s!"{name} {t} {a}, {b}"
  extend t z

private def divide (rem signed : Bool) (x y : String) : M String := do
  let op := (if signed then "s" else "u") ++ (if rem then "rem" else "div")
  if !signed then return ← tmp s!"{op} i64 {x}, {y}"
  -- Replacing -1 by +1 on overflow produces both the wrapped quotient and
  -- the zero remainder without ever executing an undefined division.
  let a ← tmp s!"icmp eq i64 {x}, -9223372036854775808"
  let b ← tmp s!"icmp eq i64 {y}, -1"
  let bad ← tmp s!"and i1 {a}, {b}"
  let safe ← tmp s!"select i1 {bad}, i64 1, i64 {y}"
  tmp s!"{op} i64 {x}, {safe}"

private def splat (s : SimdShape) (x : String) : M String := do
  let t := vectorTy s
  let e := intTy s.lane
  let a ← narrowWord e x
  let v ← tmp s!"insertelement {t} poison, {e} {a}, i32 0"
  tmp s!"shufflevector {t} {v}, {t} poison, <{s.laneCount} x i32> zeroinitializer"

private def shuffle (t x y : String) (indices : List Nat) : M String := do
  let mask := csv (indices.map fun i => s!"i32 {i}")
  tmp s!"shufflevector {t} {x}, {t} {y}, <{indices.length} x i32> <{mask}>"

private def slice (t x : String) (start n : Nat) :=
  shuffle t x "poison" ((List.range n).map (start + ·))

private def concat128 (lane : IntWidth) (parts : List String) : M String := do
  let n := 16 / lane.byteWidth
  let t := vectorTy ⟨.v128,lane⟩
  match parts with
  | [x] => return x
  | [x,y] => shuffle t x y (List.range (2*n))
  | [x,y,z,w] =>
    let lo ← shuffle t x y (List.range (2*n))
    let hi ← shuffle t z w (List.range (2*n))
    shuffle (vectorTy ⟨.v256,lane⟩) lo hi (List.range (4*n))
  | _ => throw "invalid SIMD slice count"

private def reinterpret (src dst x : String) : M String := do
  if src == dst then return x
  tmp s!"bitcast {src} {x} to {dst}"

private def toABI (t : Ty) (x : String) : M String := do
  let .vec s := t | return x
  if s.width == .v128 then return x
  let bytes := vectorTy ⟨s.width,.u8⟩
  let v ← reinterpret t.ir bytes x
  let mut acc := "poison"
  for i in [:s.byteSize/16] do
    let part ← slice bytes v (16*i) 16
    acc ← tmp s!"insertvalue {t.abi} {acc}, <16 x i8> {part}, {i}"
  return acc

private def fromABI (t : Ty) (x : String) : M String := do
  let .vec s := t | return x
  if s.width == .v128 then return x
  let parts ← (List.range (s.byteSize/16)).mapM fun i => tmp s!"extractvalue {t.abi} {x}, {i}"
  reinterpret (vectorTy ⟨s.width,.u8⟩) t.ir (← concat128 .u8 parts)

private def vecIntrinsic (name t x y : String) : M String := do
  declare s!"declare {t} @llvm.{name}({t}, {t})"
  tmp s!"call {t} @llvm.{name}({t} {x}, {t} {y})"

private def vecBin (op : SimdBinOp) (s : SimdShape) (x y : String) : M String := do
  let t := vectorTy s
  let n := s.laneCount
  match op with
  | .hadd =>
    let even ← shuffle t x y ((List.range n).map fun i => 2*i)
    let odd ← shuffle t x y ((List.range n).map fun i => 2*i+1)
    tmp s!"add {t} {even}, {odd}"
  | .andnot =>
    let inv ← tmp s!"xor {t} {x}, splat (i{s.laneBits} -1)"
    tmp s!"and {t} {inv}, {y}"
  | .uaddSat | .usubSat | .saddSat | .ssubSat =>
    let name := match op with
      | .uaddSat => "uadd" | .usubSat => "usub" | .saddSat => "sadd" | _ => "ssub"
    vecIntrinsic s!"{name}.sat.v{n}i{s.laneBits}" t x y
  | .umulhi | .smulhi =>
    let ext := if op == .umulhi then "zext" else "sext"
    let wide := s!"<{n} x i{2*s.laneBits}>"
    let a ← tmp s!"{ext} {t} {x} to {wide}"
    let b ← tmp s!"{ext} {t} {y} to {wide}"
    let prod ← tmp s!"mul {wide} {a}, {b}"
    let hi ← tmp s!"lshr {wide} {prod}, splat (i{2*s.laneBits} {s.laneBits})"
    tmp s!"trunc {wide} {hi} to {t}"
  | .eq | .lt | .slt | .umin | .umax | .smin | .smax =>
    let pred := match op with
      | .eq => "eq" | .lt | .umin => "ult" | .umax => "ugt" | .smax => "sgt" | _ => "slt"
    let test ← tmp s!"icmp {pred} {t} {x}, {y}"
    match op with
    | .eq | .lt | .slt => tmp s!"sext <{n} x i1> {test} to {t}"
    | _ => tmp s!"select <{n} x i1> {test}, {t} {x}, {t} {y}"
  | .add | .sub | .mul | .and | .or | .xor =>
    let name := match op with
      | .add => "add" | .sub => "sub" | .mul => "mul" | .and => "and" | .or => "or" | _ => "xor"
    tmp s!"{name} {t} {x}, {y}"

-- Each table contributes only at indices in its own 16-byte interval.
-- Subtraction in Z/256 wraps all smaller indices outside that interval.
private def tableLookup (arch : TargetArch) (n : Nat) (table idx : String)
    (direct : Bool := false) : M String := do
  let t := s!"<{n} x i8>"
  if arch.isAArch64 then
    return ← vecIntrinsic "aarch64.neon.tbl1.v16i8" t table idx
  let name := match n with
    | 16 => "x86.ssse3.pshuf.b.128"
    | 32 => "x86.avx2.pshuf.b"
    | _ => "x86.avx512.pshuf.b.512"
  if direct then return ← vecIntrinsic name t table idx
  let outside ← tmp s!"icmp uge {t} {idx}, splat (i8 16)"
  let eff ← tmp s!"select <{n} x i1> {outside}, {t} splat (i8 -128), {t} {idx}"
  vecIntrinsic name t table eff

private def permute (arch : TargetArch) (w : SimdWidth) (a idx : String) : M String := do
  let n := w.byteSize
  if n == 16 then return ← tableLookup arch 16 a idx
  let t := vectorTy ⟨w,.u8⟩
  let size := if arch.isAArch64 then 16 else n
  let mut parts := #[]
  for i in [:n/size] do
    let x ← if size == n then pure idx else slice t idx (size*i) size
    let mut acc := "zeroinitializer"
    for j in [:n/16] do
      let table ← shuffle t a "poison" ((List.range size).map fun k => 16*j + k%16)
      let off ← if j == 0 then pure x else tmp s!"sub <{size} x i8> {x}, splat (i8 {16*j})"
      let v ← tableLookup arch size table off
      acc ← if j == 0 then pure v else tmp s!"or <{size} x i8> {acc}, {v}"
    parts := parts.push acc
  if arch == .x86_64 then return ← need parts[0]? "permutation"
  concat128 .u8 parts.toList

private def clmul (arch : TargetArch) (w : SimdWidth) (imm : Nat) (a b : String) : M String := do
  let t := vectorTy ⟨w,.u64⟩
  if arch == .x86_64 then
    let suf := match w with | .v128 => "" | .v256 => ".256" | .v512 => ".512"
    let name := "@llvm.x86.pclmulqdq" ++ suf
    declare s!"declare {t} {name}({t}, {t}, i8 immarg)"
    return ← tmp s!"call {t} {name}({t} {a}, {t} {b}, i8 {imm &&& 17})"
  -- LLVM spells the 128-bit PMULL result as a byte vector.
  declare "declare <16 x i8> @llvm.aarch64.neon.pmull64(i64, i64)"
  let mut parts := #[]
  for i in [:w.byteSize/16] do
    let x ← tmp s!"extractelement {t} {a}, i32 {2*i + imm%2}"
    let y ← tmp s!"extractelement {t} {b}, i32 {2*i + (imm/16)%2}"
    let prod ← tmp s!"call <16 x i8> @llvm.aarch64.neon.pmull64(i64 {x}, i64 {y})"
    parts := parts.push (← reinterpret "<16 x i8>" "<2 x i64>" prod)
  concat128 .u64 parts.toList

private def specialized (arch : TargetArch) (op : SimdOp) (a b : String) : M String := do
  match op with
  | .permute w => permute arch w a b
  | .clmul w imm => clmul arch w imm a b
  | _ => throw "expected a target-specific operation"

-- Isolate intrinsics selected by a local capability from the baseline
-- function. Only function arguments justify enabling an ISA for its body.
private def outlined (op : SimdOp) (fs : List IsaFeat) (a b : String) : M String := do
  let arch := (← read).arch
  let t := Ty.vec op.inputShape
  let name := match op with
    | .clmul _ imm => s!"@__lambek_clmul_{t.size}_{imm &&& 17}"
    | _ => s!"@__lambek_permute_{t.size}"
  let sig := s!"define internal {t.abi} {name}({t.abi} %a, {t.abi} %b) noinline nounwind "
  unless (← get).decls.any (·.startsWith sig) do
    let outer ← get
    set ({decls := outer.decls} : Out)
    let attrs := targetFeatures arch fs
    line (sig ++ "\"target-features\"=\"" ++ attrs ++ "\" {")
    let x ← fromABI t "%a"
    let y ← fromABI t "%b"
    let v ← specialized arch op x y
    instr s!"ret {t.abi} {← toABI t v}"
    line "}"
    let helper ← get
    set {outer with decls := helper.decls}
    declare (String.intercalate "\n" helper.code.toList)
  let x ← toABI t a
  let y ← toABI t b
  tmp s!"call {t.abi} {name}({t.abi} {x}, {t.abi} {y})" >>= fromABI t

private def portablePermute (a idx : String) : M String := do
  let t := "<16 x i8>"
  let fast ← fresh "ssse3"
  let slow ← fresh "scalar"
  let done ← fresh "merge"
  let has ← tmp s!"call i64 @rt_has_feat(i64 {IsaFeat.ssse3.bit})"
  let ok ← tmp s!"icmp ne i64 {has}, 0"
  instr s!"br i1 {ok}, label %{fast}, label %{slow}"
  line (fast ++ ":")
  let v ← outlined (.permute .v128) [.ssse3] a idx
  instr s!"br label %{done}"
  line (slow ++ ":")
  let table ← stack t 16
  instr s!"store {t} {a}, ptr {table}, align 16"
  let mut out := "poison"
  for i in [:16] do
    let k ← tmp s!"extractelement {t} {idx}, i32 {i}"
    let valid ← tmp s!"icmp ult i8 {k}, 16"
    let low ← tmp s!"and i8 {k}, 15"
    let addr ← gep table (← extend "i8" low)
    let byte ← tmp s!"load i8, ptr {addr}, align 1"
    let r ← tmp s!"select i1 {valid}, i8 {byte}, i8 0"
    out ← tmp s!"insertelement {t} {out}, i8 {r}, i32 {i}"
  instr s!"br label %{done}"
  line (done ++ ":")
  tmp s!"phi {t} [ {v}, %{fast} ], [ {out}, %{slow} ]"

private def targetOp (op : SimdOp) (a b : String) : M String := do
  let c ← read
  let required := match c.arch,op with
    | .aarch64,.permute _ | .aarch64Darwin,.permute _ => []
    | .aarch64,.clmul .. | .aarch64Darwin,.clmul .. => [IsaFeat.pclmul]
    | .x86_64,.permute .v128 => [.ssse3]
    | _,_ => simdFeatures op
  if required.all c.feats.contains then return ← specialized c.arch op a b
  if op == .permute .v128 then return ← portablePermute a b
  if let .clmul .v256 imm := op then
    if c.arch == .x86_64 && c.feats.contains .pclmul then
      let t := vectorTy op.inputShape
      let parts ← [0,2].mapM fun i => do
        clmul c.arch .v128 imm (← slice t a i 2) (← slice t b i 2)
      return ← concat128 .u64 parts
  outlined op required a b

private def narrowLanes (w : SimdWidth) (lane : IntWidth) (sat : Option Bool)
    (a b : String) : M String := do
  let dst : SimdShape := ⟨w,lane.prevWidth⟩
  let n := dst.laneCount
  let t := s!"<{n} x i{lane.bitWidth}>"
  let ab ← shuffle (vectorTy ⟨w,lane⟩) a b (List.range n)
  let suffix := s!"v{n}i{lane.bitWidth}"
  let bound := 2 ^ dst.laneBits
  let clamped ← match sat with
    | none => pure ab
    | some false => vecIntrinsic ("umin." ++ suffix) t ab s!"splat ({intTy lane} {bound-1})"
    | some true => do
      let hi ← vecIntrinsic ("smin." ++ suffix) t ab s!"splat ({intTy lane} {bound/2-1})"
      vecIntrinsic ("smax." ++ suffix) t hi s!"splat ({intTy lane} -{bound/2})"
  tmp s!"trunc {t} {clamped} to {vectorTy dst}"

private def pmaddWd (w : SimdWidth) (a b : String) : M String := do
  let c ← read
  let run128 (x y : String) : M String := do
    declare "declare <4 x i32> @llvm.x86.sse2.pmadd.wd(<8 x i16>, <8 x i16>)"
    tmp s!"call <4 x i32> @llvm.x86.sse2.pmadd.wd(<8 x i16> {x}, <8 x i16> {y})"
  let run256 (x y : String) : M String := do
    if c.feats.contains .avx2 || c.feats.contains .avx512 then
      declare "declare <8 x i32> @llvm.x86.avx2.pmadd.wd(<16 x i16>, <16 x i16>)"
      tmp s!"call <8 x i32> @llvm.x86.avx2.pmadd.wd(<16 x i16> {x}, <16 x i16> {y})"
    else
      let parts ← [0,8].mapM fun i => do
        run128 (← slice "<16 x i16>" x i 8) (← slice "<16 x i16>" y i 8)
      concat128 .u32 parts
  match w with
  | .v128 => run128 a b
  | .v256 => run256 a b
  | .v512 =>
    if c.feats.contains .avx512 then
      declare "declare <16 x i32> @llvm.x86.avx512.pmaddw.d.512(<32 x i16>, <32 x i16>)"
      return ← tmp s!"call <16 x i32> @llvm.x86.avx512.pmaddw.d.512(<32 x i16> {a}, <32 x i16> {b})"
    let lo ← run256 (← slice "<32 x i16>" a 0 16) (← slice "<32 x i16>" b 0 16)
    let hi ← run256 (← slice "<32 x i16>" a 16 16) (← slice "<32 x i16>" b 16 16)
    shuffle "<8 x i32>" lo hi (List.range 16)

private def Context.nativeDot (c : Context) (signedB : Bool) : Bool :=
  c.feats.contains .vnni && (if c.arch.isAArch64 then !signedB else signedB && c.feats.contains .avx512)

private def dot4Chunk128 (signedB : Bool) (x y acc : String) : M String := do
  let c ← read
  if c.nativeDot signedB then
    declare "declare <4 x i32> @llvm.aarch64.neon.udot.v4i32.v16i8(<4 x i32>, <16 x i8>, <16 x i8>)"
    return ← tmp s!"call <4 x i32> @llvm.aarch64.neon.udot.v4i32.v16i8(<4 x i32> {acc}, <16 x i8> {x}, <16 x i8> {y})"
  let extB := if signedB then "sext" else "zext"
  let extP := if signedB then "sext" else "zext"
  let pairSum (off : Nat) : M String := do
    let ax ← slice "<16 x i8>" x off 8
    let by_ ← slice "<16 x i8>" y off 8
    let a16 ← tmp s!"zext <8 x i8> {ax} to <8 x i16>"
    let b16 ← tmp s!"{extB} <8 x i8> {by_} to <8 x i16>"
    let prod ← tmp s!"mul <8 x i16> {a16}, {b16}"
    let ev ← tmp s!"{extP} <4 x i16> {← shuffle "<8 x i16>" prod "poison" [0,2,4,6]} to <4 x i32>"
    let od ← tmp s!"{extP} <4 x i16> {← shuffle "<8 x i16>" prod "poison" [1,3,5,7]} to <4 x i32>"
    tmp s!"add <4 x i32> {ev}, {od}"
  let lo ← pairSum 0
  let hi ← pairSum 8
  let p0 ← shuffle "<4 x i32>" lo hi [0,2,4,6]
  let p1 ← shuffle "<4 x i32>" lo hi [1,3,5,7]
  tmp s!"add <4 x i32> {p0}, {p1}"

private def dot4 (w : SimdWidth) (signedB : Bool) (x y : String)
    (acc : Option String := none) : M String := do
  let c ← read
  if c.arch == .x86_64 then
    let t8 := vectorTy ⟨w,.u8⟩
    let t16 := vectorTy ⟨w,.u16⟩
    let dst := vectorTy ⟨w,.u32⟩
    if c.nativeDot signedB && (w != .v128 || acc.isSome) then
      let name := s!"@llvm.x86.avx512.vpdpbusd.{w.byteSize * 8}"
      declare s!"declare {dst} {name}({dst}, {t8}, {t8})"
      return ← tmp s!"call {dst} {name}({dst} {acc.getD "zeroinitializer"}, {t8} {x}, {t8} {y})"
    let xa ← reinterpret t8 t16 x
    let yb ← reinterpret t8 t16 y
    let aEven ← tmp s!"and {t16} {xa}, splat (i16 255)"
    let aOdd ← tmp s!"lshr {t16} {xa}, splat (i16 8)"
    let (bEven,bOdd) ← if signedB then
      let bSh ← tmp s!"shl {t16} {yb}, splat (i16 8)"
      pure (← tmp s!"ashr {t16} {bSh}, splat (i16 8)", ← tmp s!"ashr {t16} {yb}, splat (i16 8)")
    else
      pure (← tmp s!"and {t16} {yb}, splat (i16 255)", ← tmp s!"lshr {t16} {yb}, splat (i16 8)")
    let even ← pmaddWd w aEven bEven
    let odd ← pmaddWd w aOdd bOdd
    return ← tmp s!"add {dst} {even}, {odd}"
  let t8 := vectorTy ⟨w,.u8⟩
  let chunks := w.byteSize / 16
  let parts ← (List.range chunks).mapM fun k => do
    let cx ← if chunks == 1 then pure x else slice t8 x (16*k) 16
    let cy ← if chunks == 1 then pure y else slice t8 y (16*k) 16
    let ca ← match acc with
      | none => pure "zeroinitializer"
      | some a => if chunks == 1 then pure a else slice (vectorTy ⟨w,.u32⟩) a (4*k) 4
    dot4Chunk128 signedB cx cy ca
  concat128 .u32 parts


private def vectorOp (op : SimdOp) (args : List String) : M String := do
  match op,args with
  | .bin b s,[x,y] => vecBin b s x y
  | .bitcast src dst,[x] => reinterpret (vectorTy src) (vectorTy dst) x
  | .permute _,[a,b] | .clmul ..,[a,b] => targetOp op a b
  | .alignr w imm,[a,b] =>
    shuffle (vectorTy op.inputShape) a b ((List.range w.byteSize).map (imm + ·))
  | .bitmask sh,[a] =>
    let cmp ← tmp s!"icmp slt {vectorTy sh} {a}, zeroinitializer"
    let bits ← tmp s!"bitcast <{sh.laneCount} x i1> {cmp} to i{sh.laneCount}"
    extend s!"i{sh.laneCount}" bits
  | .widen w lane signed hi,[a] =>
    let dst : SimdShape := ⟨w,lane.nextWidth⟩
    let n := dst.laneCount
    let part ← slice (vectorTy op.inputShape) a (if hi then n else 0) n
    let ext := if signed then "sext" else "zext"
    tmp s!"{ext} <{n} x {intTy lane}> {part} to {vectorTy dst}"
  | .narrow w lane sat,[a,b] => narrowLanes w lane sat a b
  | .dot4 w signedB,[a,b] => dot4 w signedB a b
  | .select _,[m,a,b] =>
    let sh := op.inputShape
    let yes ← vecBin .and sh m a
    let no ← vecBin .andnot sh m b
    vecBin .or sh yes no
  | .shift b s,[x,y] =>
    let op := match b with | .shl => "shl" | .shr => "lshr" | .sar => "ashr"
    let k ← tmp s!"and i64 {y}, {s.laneBits-1}"
    let v ← splat s k
    tmp s!"{op} {vectorTy s} {x}, {v}"
  | .splat s,[x] => splat s x
  | .extract s i,[x] => extend (intTy s.lane) (← tmp s!"extractelement {vectorTy s} {x}, i32 {i}")
  | .insert s i,[x,y] =>
    let a ← narrowWord (intTy s.lane) y
    tmp s!"insertelement {vectorTy s} {x}, {intTy s.lane} {a}, i32 {i}"
  | .hsum s,[x] =>
    let name := s!"@llvm.vector.reduce.add.v{s.laneCount}i{s.laneBits}"
    let e := intTy s.lane
    declare s!"declare {e} {name}({vectorTy s})"
    extend e (← tmp s!"call {e} {name}({vectorTy s} {x})")
  | _,_ => throw "invalid SIMD operands"

private def compute (op : PureOp) (rs : List Nat) (dst : VReg) : M String := do
  match op,rs with
  | .const w v,[] => return toString (w.trunc64 v)
  | .toWord,[r] => val r
  | .unop u,[r] => unary u (← val r)
  | .select w,[c,a,b] =>
    let test ← tmp s!"icmp ne i64 {← val c}, 0"
    let x ← tmp s!"select i1 {test}, i64 {← val a}, i64 {← val b}"
    extend (intTy w) (← narrowWord (intTy w) x)
  | .alu a,[r,s] =>
    let .bits (.int w) := (← fact r).ty | throw "invalid ALU width"
    alu a w dst (← val r) (← val s)
  | .divNz rem sign,[r,s] => divide rem sign (← val r) (← val s)
  | .ptrAddr,[r] => tmp s!"ptrtoint ptr {← val r} to i64"
  | .ptrEq,[r,s] => extend "i1" (← tmp s!"icmp eq ptr {← val r}, {← val s}")
  | .simd (.permute .v128) _,[a,b] =>
    let c ← read
    if c.arch == .x86_64 && c.feats.contains .ssse3 && (← get).shuffleIndices.contains b then
      return ← tableLookup c.arch 16 (← val a) (← val b) true
    targetOp (.permute .v128) (← val a) (← val b)
  | .simd v _,_ => vectorOp v (← rs.mapM val)
  | _,_ => throw "invalid pure operands"

-- Opening a stored overlay of code and integer data can expose either
-- a function pointer or a nested slot containing only function pointers.
private def codeSignatures (p : Env) : Nat → {P : Type} → ValTy P → List FuncSig
  | _, _, .fnPtr sid => (p.sigIndex.get sid).toList
  | fuel+1, _, .packSlot k _ _ i .. =>
    match p.packIndex.get k with
    | none => []
    | some pd => pd.arms.flatMap fun a =>
      match a.valTypes[i]? with
      | some v => codeSignatures p fuel v
      | none => []
  | _, _, _ => []

private def codePointer (v : V) (addr : String) : M String := do
  let p := (← read).p
  let sigs := codeSignatures p p.packs.length v
  if sigs.isEmpty then throw "unexpected word in pointer slot"
  let mut result := "null"
  for f in p.funcs do
    unless f.cc == .fast && sigs.contains (signature f) do continue
    let eq ← tmp s!"icmp eq i64 {addr}, ptrtoint (ptr {fn f.id} to i64)"
    result ← tmp s!"select i1 {eq}, ptr {fn f.id}, ptr {result}"
  return result

-- Unused high bits are zero padding. Reinterpret the data component only,
-- so even nested heterogeneous sums retain the original LLVM pointer.
private def slotBits (t : Ty) := match t with
  | .mixed n => 8*n
  | _ => 8*t.size

private def convertSlot (dst src : Nat) : M Unit := do
  let a ← ty src
  let b ← ty dst
  if a == b then return ← move dst src
  let x ← val src
  match a,b with
  | .ptr,.word => assign dst s!"ptrtoint ptr {x} to i64"
  | .word,.ptr => bindReg dst (← codePointer (← fact dst).ty x)
  | .mixed _,.ptr => assign dst s!"extractvalue {a.ir} {x}, 0"
  | .ptr,.mixed _ => assign dst s!"insertvalue {b.ir} zeroinitializer, ptr {x}, 0"
  | .ptr,_ | _,.ptr => throw "invalid pack pointer conversion"
  | _,_ =>
    let m := slotBits a
    let n := slotBits b
    let mut bits ← match a with
      | .mixed _ => tmp s!"extractvalue {a.ir} {x}, 1"
      | .vec _ => tmp s!"bitcast {a.ir} {x} to i{m}"
      | _ => pure x
    if m != n then
      let cast := if m < n then "zext" else "trunc"
      bits ← tmp s!"{cast} i{m} {bits} to i{n}"
    match b with
    | .mixed _ =>
      let mut base := "zeroinitializer"
      if let .mixed _ := a then
        let ptr ← tmp s!"extractvalue {a.ir} {x}, 0"
        base ← tmp s!"insertvalue {b.ir} {base}, ptr {ptr}, 0"
      assign dst s!"insertvalue {b.ir} {base}, i{n} {bits}, 1"
    | .vec _ => assign dst s!"bitcast i{n} {bits} to {b.ir}"
    | _ => bindReg dst bits

private def unpack (ds rs : List Nat) : M Unit := do
  for d in ds, r in rs do convertSlot d r

private def invariant (r : Nat) : M String := do
  return if (← read).ff.staticLoadPtrs.contains r then ", !invariant.load !0" else ""

private def certifiedAlignment (r off base : Nat) : M Nat := do
  let a := max base (((← read).here.certAlignFacts.lookup r).getD 1)
  return min (2^32) (Nat.gcd a off)

private def alignment (r off : Nat) (natural : Nat) : M Nat := do
  -- The typed access already requires natural alignment. A weaker explicit
  -- witness must not turn a naturally aligned i128 atomic into a libcall.
  let a := max natural (((← read).ff.alignFacts.lookup r).getD 1)
  certifiedAlignment r off a

private def transfer (store : Bool) (r : Nat) (rs : List Nat) : M Unit := do
  let .ptr elem .. := (← fact r).ty | throw "expected a pointer"
  for (v,i) in rs.zipIdx do
    let off := i*8
    let addr ← offset (← val r) off
    let reg := (← ty v).ir
    let mem := match elem with
      | .bits (.vec _) _ => reg
      | .bits rep _ => s!"i{rep.byteSize*8}"
      | _ => reg
    let a ← match elem with
      | .bits _ true => certifiedAlignment r off 1
      | _ => alignment r off ((elem.align? .w64 []).getD 1)
    if store then
      let x ← if reg == mem then val v else narrowWord mem (← val v)
      instr s!"store {mem} {x}, ptr {addr}, align {a}"
    else
      let x ← tmp s!"load {mem}, ptr {addr}, align {a}{← invariant r}"
      bindReg v (← if reg == mem then pure x else extend mem x)

private def splitIndex (pre post : Nat) (i n : String) : M Unit := do
  bindReg pre i
  let next ← tmp s!"add i64 {i}, 1"
  assign post s!"sub i64 {n}, {next}"

private def layout (k : Nat) : M ContainerLayout := do
  need ((← read).p.layouts.get k) s!"layout {k}"

private def memory (op : MemOp) : M Unit := do
  match op with
  | .load r _ _ _ _ ds _ | .take r _ _ _ _ _ ds _ =>
    if let [d] := ds then
      if (← get).shufflePtrs.contains r && (← ty d) == .vec ⟨.v128,.u8⟩ then markIndices d
    transfer false r ds
  | .store r _ _ _ _ vs | .put r _ _ _ _ _ vs _ => transfer true r vs
  | .putTag tid i r .. =>
    let (off,n) := discRange .w64 (← layout tid).disc i
    if n > 0 then
      let addr ← offset (← val r) off
      instr s!"store i{8*n} {i}, ptr {addr}, align {← alignment r off n}"
  | .mkPack _ _ i _ _ tag ds _ rs .. =>
    if let some d := tag then bindReg d (toString i)
    for d in ds, r in rs do convertSlot d r
    for d in ds.drop rs.length do bindReg d (← ty d).zero
  | .openPack _ _ _ _ rs _ ds .. => unpack ds rs
  | .splitCut a b _ i n =>
    move a i
    interval b (.binary "sub" (← operand n) (← operand i))
  | .splitIdxPos a _ b _ _ i n =>
    move a i
    interval b (.binary "sub" (← operand n) (.binary "add" (← operand i) (.text "1")))
  -- Adjacent intervals of the same stride sum to at most the cell's extent.
  | .lenJoin d i j => interval d (.binary "add nuw" (← operand i) (← operand j))
  | .lenBytes d stride n => assign d s!"mul i64 {stride}, {← val n}"
  | .oneLen d _ => bindReg d "1"
  | .zeroLen d .. => bindReg d "0"
  | .ptrSplit a b stride r n _ =>
    shuffleView r [a,b]
    move a r
    interval b (.offset (← operand r) (← operand n) stride)
  | .ptrJoin d r _ | .mkClosure d _ _ r .. => move d r
  | .ptrField d _ tid i j r _ =>
    let arm ← need (← layout tid).arms[i]? "field arm"
    let field ← need arm.fields[j]? "field"
    bindReg d (← offset (← val r) field.off)
  | .pushStack n a _ _ _ _ len r _ .. =>
    unless a ≤ 2^32 do throw "stack alignment exceeds LLVM's limit"
    bindReg len (toString n)
    bindReg r (← stack s!"[{n} x i8]" a)
  | .popStack .. => pure ()
  | .freeCell r .. => instr s!"call void @rt_free_cell(ptr {← val r}, i64 0)"
  | .staticPtr r len _ _ id =>
    let p := (← read).p
    let st ← need (p.constants.get id) "static"
    let stride ← need (p.sizeOfElem st.elemTy) "static stride"
    -- PSHUFB zeroes indices with bit 7 set. Only 16..127 would alias
    -- an in-range byte. Relocations replace bytes after this inspection.
    if (← read).arch == .x86_64 && st.relocs.isEmpty && st.bytes.all (fun b => b < 16 || b ≥ 128) then
      modify fun s => {s with shufflePtrs := r :: s.shufflePtrs}
    bindReg r s!"@static_{id}"
    bindReg len (toString (st.bytes.length / stride))
  | .mkFnPtr d id _ => bindReg d (fn id)

private def ghost (op : GhostOp) : M Unit := do
  match op with
  | .castPosVal d _ r _ | .castMem _ d r .. | .uncastMem d r _ | .deposit d _ r .. => move d r
  | _ => pure ()


private abbrev Atom := AtomicTy PoolRef

private def atomTy : Atom → String
  | .ptr .. => "ptr"
  | .scalar w => intTy w
  | .pair128 _ => "i128"

private def orderName (o : SyncOrder) (dep := false) : String :=
  match o with
  | .relaxed => if dep then "acquire" else "monotonic"
  | .release => if dep then "acq_rel" else "release"
  | .acquire => "acquire"
  | .acqRel => "acq_rel"
  | .seqCst => "seq_cst"

private def dependent (ds : List Nat) : M Bool := do
  let ff := (← read).ff
  ds.anyM fun d => do return ff.depAtomicDsts.contains d || (← fact d).isDep

private def atomArg (t : Atom) (rs : List Nat) : M String := do
  match t,rs with
  | .scalar w,[x] => narrowWord (intTy w) (← val x)
  | .ptr ..,[r] => val r
  | .pair128 _,[a,b] =>
    let lo ← tmp s!"zext i64 {← val a} to i128"
    let hi ← tmp s!"zext i64 {← val b} to i128"
    let top ← tmp s!"shl i128 {hi}, 64"
    tmp s!"or i128 {lo}, {top}"
  | _,_ => throw "invalid atomic operands"

private def atomResult (t : Atom) (ds : List Nat) (x : String) : M Unit := do
  match t,ds with
  | .scalar w,[d] => bindReg d (← extend (intTy w) x)
  | .ptr ..,[d] => bindReg d x
  | .pair128 _,[a,b] =>
    assign a s!"trunc i128 {x} to i64"
    let hi ← tmp s!"lshr i128 {x}, 64"
    assign b s!"trunc i128 {hi} to i64"
  | _,_ => throw "invalid atomic destinations"

private def effect (op : EffectOp) : M Unit := do
  match op with
  | .ioEmit r _ => instr s!"call void @rt_io_emit(i64 {← val r})"
  | .mmioLoad d w r _ =>
    let x ← tmp s!"load volatile {intTy w}, ptr {← val r}, align 1"
    bindReg d (← extend (intTy w) x)
  | .mmioStore w r v _ =>
    let x ← narrowWord (intTy w) (← val v)
    instr s!"store volatile {intTy w} {x}, ptr {← val r}, align 1"
  | .atomicLoad t o _ r _ _ _ _ _ ds _ =>
    let ord := orderName o (← dependent ds)
    let a ← alignment r 0 (t.byteWidth .w64)
    atomResult t ds (← tmp s!"load atomic {atomTy t}, ptr {← val r} {ord}, align {a}")
  | .atomicStore t o _ r _ vs .. =>
    let a ← alignment r 0 (t.byteWidth .w64)
    let x ← atomArg t vs
    instr s!"store atomic {atomTy t} {x}, ptr {← val r} {orderName o}, align {a}"
  | .atomicRmw act w o _ r _ v d .. =>
    let name := match act with
      | .xchg => "xchg" | .add => "add" | .sub => "sub" | .and => "and" | .or => "or" | .xor => "xor"
    let x ← narrowWord (intTy w) (← val v)
    let a ← alignment r 0 w.byteWidth
    let old ← tmp s!"atomicrmw {name} ptr {← val r}, {intTy w} {x} {orderName o}, align {a}"
    if let some dst := d then atomResult (.scalar w) [dst] old
  | .atomicCas t weak succ fail _ r _ exp des ds ok .. =>
    let dep ← dependent ds
    let success := orderName succ dep
    let failure := orderName fail dep
    let expected ← atomArg t exp
    let desired ← atomArg t des
    let a ← alignment r 0 (t.byteWidth .w64)
    let m := atomTy t
    let op := if weak then "cmpxchg weak" else "cmpxchg"
    let pair ← tmp s!"{op} ptr {← val r}, {m} {expected}, {m} {desired} {success} {failure}, align {a}"
    let both := "{ " ++ m ++ ", i1 } " ++ pair
    atomResult t ds (← tmp s!"extractvalue {both}, 0")
    bindReg ok (← extend "i1" (← tmp s!"extractvalue {both}, 1"))
  | .fence kind _ rs ds =>
    match kind with
    | .compiler => instr "call void asm sideeffect \"\", \"~{memory}\"()"
    | .globalExpedited => instr "call void @rt_global_barrier()"
    | .mem k _ =>
      let name := match k with
        | .acquire => "acquire" | .release | .storeStore => "release"
        | .acqRel => "acq_rel" | .seqCst => "seq_cst"
      instr ("fence " ++ name)
    for d in ds, r in rs do move d r
  | .atomicWaitEq _ r _ exp .. =>
    let x ← narrowWord "i32" (← val exp)
    instr s!"call i64 @rt_futex_wait_eq(ptr {← val r}, i32 {x})"
  | .cpuRelax _ =>
    let op := if (← read).arch == .x86_64 then "pause" else "yield"
    instr ("call void asm sideeffect \"" ++ op ++ "\", \"~{memory}\"()")

-- Only contract independent feedback wires. Count every use in the pure
-- suffix, including the transfer, and follow lane reinterpretations only.
private structure DotAcc where
  dot : VReg
  add : VReg
  param : VReg

private def dotAccs (c : Context) (loopParams : List VReg) (e : Expr) : List DotAcc :=
  if c.feats.contains .vnni then scan [] [] e else []
where
  scan (defs : List (VReg × SimdOp × List VReg)) (uses : List VReg) : Expr → List DotAcc
    | .step (.pure (.simd op _) xs d) n => scan ((d,op,xs)::defs) (xs ++ uses) n
    | .step (.pure _ xs _) n => scan defs (xs ++ uses) n
    | .step (.ghost (.dupImm ..)) n | .step (.ghost (.dropImm ..)) n => scan defs uses n
    -- Rotation can interpose scalar exits between the add and feedback.
    -- Count their reads too, so no use of a contracted dot is lost.
    | .branch (.brSwitch r 1) [.jmp _ vs ..,n]
    | .branch (.brSwitch r 1) [n,.jmp _ vs ..] => scan defs (r::vs ++ uses) n
    | edge => Id.run do
      let (ps,vs) := match edge with
        | .contLoop vs .. => (loopParams,vs)
        | .tailCall (.direct f) vs .. =>
          if f == c.f.id then (c.f.paramVals.map Prod.fst,vs) else ([],[])
        | _ => ([],[])
      let reads := vs ++ uses
      let single (r : VReg) := reads.count r == 1
      -- Newest definition first, so one fold peels a whole bitcast chain.
      let source (r : VReg) (unique : Bool) := defs.foldl (fun x (d,op,args) =>
        match op,args with
        | .bitcast ..,[y] => if x == d && (!unique || single d) then y else x
        | _,_ => x) r
      let pairs := (ps.zip vs).filterMap fun (param,v) => do
        -- Exit edges can freely share the result, but every input-side
        -- bitcast between the dot and the add must still be single-use.
        let add := source v false
        let some (.bin .add ⟨_,.u32⟩,[x,y]) := defs.lookup add | none
        let arg ← if source x false == param then some y
                  else if source y false == param then some x else none
        let dot := source arg true
        let some (.dot4 _ sign,[_,_]) := defs.lookup dot | none
        guard (single add && single dot && c.nativeDot sign)
        return {dot,add,param : DotAcc}
      return if pairs.length ≥ 2 then pairs else []

private def stepInstr (i : Instr) (pairs : List DotAcc := []) : M Unit := do
  match i with
  | .pure op args d =>
    if let (.simd (.dot4 w sign) _,[x,y]) := (op,args) then
      if let some a := pairs.find? (·.dot == d) then
        let acc ← reinterpret (← ty a.param).ir (vectorTy ⟨w,.u32⟩) (← val a.param)
        return ← bindReg d (← dot4 w sign (← val x) (← val y) (some acc))
    if let some a := pairs.find? (·.add == d) then return ← move d a.dot
    bindReg d (← compute op args d)
  | .ghost op => ghost op
  | .mem op => memory op
  | .effect op => effect op

private def typed (ts : List Ty) (xs : List String) : M String := do
  let args ← (ts.zip xs).mapM fun (t,x) => do pure s!"{t.abi} {← toABI t x}"
  return csv args

private def callResult (ts : List Ty) (rhs : String) : M (List String) := do
  if ts.isEmpty then instr rhs; return []
  let x ← tmp rhs
  if let [t] := ts then return [← fromABI t x]
  ts.zipIdx.mapM fun (t,i) => do fromABI t (← tmp s!"extractvalue {retTy ts} {x}, {i}")

private def bindResults (ds : List Nat) (xs : List String) : M Unit := do
  unless ds.length == xs.length do throw "return arity mismatch"
  for d in ds, x in xs do bindReg d x

private def ret (ts : List Ty) (xs : List String) : M Unit := do
  match ts,xs with
  | [],[] => instr "ret void"
  | [t],[x] => instr s!"ret {t.abi} {← toABI t x}"
  | _,_ =>
    let mut acc := "poison"
    for ((t,x),i) in (ts.zip xs).zipIdx do
      acc ← tmp s!"insertvalue {retTy ts} {acc}, {t.abi} {← toABI t x}, {i}"
    instr s!"ret {retTy ts} {acc}"

private def packetSize (ts : List Ty) := (ts.map Ty.size).sum

private def packet (ts : List Ty) : M String := do
  let n := packetSize ts
  if n == 0 then return "null"
  if n > maxSpawnPacketBytes then throw "packet exceeds runtime limit"
  stack s!"[{n} x i8]"

private def loadPacket (pkt : String) (ts : List Ty) : M (List String) := do
  let mut off := 0
  let mut xs := #[]
  for t in ts do
    let addr ← offset pkt off
    xs := xs.push (← tmp s!"load {t.ir}, ptr {addr}, align 8")
    off := off + t.size
  return xs.toList

private def storePacket (pkt : String) (ts : List Ty) (xs : List String) : M Unit := do
  let mut off := 0
  for t in ts, x in xs do
    let addr ← offset pkt off
    instr s!"store {t.ir} {x}, ptr {addr}, align 8"
    off := off + t.size

private def thunkName (k : Nat) := s!"@__lambek_thunk_{k}"

private def thunk (p : Env) (f : Func) : M Unit := do
  let ins := params p f
  let outs := results p f
  line (s!"define internal void {thunkName f.id}(ptr %pkt) nounwind " ++ "{")
  let args ← typed ins (← loadPacket "%pkt" ins)
  let xs ← callResult outs s!"call {cc f.cc}{retTy outs} {fn f.id}({args}){callAttr [] (fnFeats f)}"
  storePacket "%pkt" outs xs
  instr "ret void"
  line "}"

private def spawnWorker (k : Nat) (rs : List Nat) (d : Nat) : M String := do
  let p := (← read).p
  let f ← need (p.functions.get k) "worker"
  let ins := params p f
  if packetSize (results p f) > maxSpawnPacketBytes then throw "worker result exceeds runtime limit"
  let pkt ← packet ins
  storePacket pkt ins (← (← live rs).mapM val)
  unless (← get).workers.contains k do modify fun s => {s with workers := k :: s.workers}
  let h ← tmp s!"call ptr @rt_spawn(ptr {thunkName k}, ptr {pkt}, i64 {packetSize ins})"
  bindReg d h
  tmp s!"icmp ne ptr {h}, null"

private def joinWorker (r : Nat) (ds : List Nat) : M Unit := do
  let ds ← live ds
  let ts ← ds.mapM ty
  let pkt ← packet ts
  instr s!"call void @rt_join(ptr {← val r}, ptr {pkt}, i64 {packetSize ts})"
  bindResults ds (← loadPacket pkt ts)


private def branch2 (labels : List String) (test : String) : M Unit := do
  let [yes,no] := labels | throw "expected two arms"
  instr s!"br i1 {test}, label %{yes}, label %{no}"

private def switch (labels : List String) (x : String) : M Unit := do
  let some last := labels.getLast? | throw "empty switch"
  instr s!"switch i64 {x}, label %{last} ["
  for (label,i) in labels.dropLast.zipIdx do instr s!"  i64 {i}, label %{label}"
  instr "]"

private def aligned (r a : Nat) : M String := do
  if a == 1 then return "true"
  let addr ← tmp s!"ptrtoint ptr {← val r} to i64"
  let mask ← tmp s!"and i64 {addr}, {min (2^64) a - 1}"
  tmp s!"icmp eq i64 {mask}, 0"

private def divisible (len stride d : Nat) : M String := do
  let n ← val len
  if stride ≥ 2^64 then
    bindReg d "0"
    return ← tmp s!"icmp eq i64 {n}, 0"
  let rem ← tmp s!"urem i64 {n}, {stride}"
  assign d s!"udiv i64 {n}, {stride}"
  tmp s!"icmp eq i64 {rem}, 0"

private def matchValue (tid r : Nat) : M String := do
  let disc := (← layout tid).disc
  let (off,n) := discRange .w64 disc 0
  if n == 0 then return "0"
  let addr ← offset (← val r) off
  let t := s!"i{8*n}"
  let x ← tmp s!"load {t}, ptr {addr}, align {← alignment r off n}{← invariant r}"
  if let .nicheZero _ := disc then return ← extend "i1" (← tmp s!"icmp ne i64 {x}, 0")
  extend t x

private def packValue (k : Nat) (tag : Option Nat) (rs : List Nat) : M String := do
  let pd ← need ((← read).p.packIndex.get k) "pack"
  match pd.disc with
  | .unit => return "0"
  | .tag => val (← need tag "pack tag")
  | .nicheZero i | .nicheNull i =>
    let r ← need rs[i]? "niche"
    let t ← ty r
    extend "i1" (← tmp s!"icmp ne {t.ir} {← val r}, {t.zero}")

private def branch (cond : NarrowCond) (ls : List String) : M Unit := do
  match cond with
  | .brHasFeat f _ =>
    let has ← tmp s!"call i64 @rt_has_feat(i64 {f.bit})"
    branch2 ls (← tmp s!"icmp ne i64 {has}, 0")
  | .brSwitch r _ => switch ls (← val r)
  | .brNz r d =>
    move d r
    branch2 ls (← tmp s!"icmp ne i64 {← val r}, 0")
  | .brLt r n d | .brLe r n d =>
    move d r
    let pred := match cond with | .brLt .. => "ult" | _ => "ule"
    branch2 ls (← tmp s!"icmp {pred} i64 {← val r}, {← val n}")
  | .brUnconsLen n _ _ _ d =>
    assign d s!"sub i64 {← val n}, 1"
    branch2 ls (← tmp s!"icmp eq i64 {← val n}, 0")
  | .brTakeBytes n k _ _ d =>
    if k ≥ 2^64 then
      bindReg d "0"
      return ← branch2 ls "false"
    let ok ← tmp s!"icmp uge i64 {← val n}, {k}"
    assign d s!"sub i64 {← val n}, {k}"
    branch2 ls ok
  | .brLtIdx i j n _ _ pre _ post rem =>
    let x ← val i
    let y ← val j
    let lt ← tmp s!"icmp ult i64 {x}, {y}"
    let eq ← tmp s!"icmp eq i64 {x}, {y}"
    let lo ← tmp s!"select i1 {lt}, i64 {x}, i64 {y}"
    let hi ← tmp s!"select i1 {lt}, i64 {y}, i64 {x}"
    splitIndex pre post lo (← val n)
    let diff ← tmp s!"sub i64 {hi}, {lo}"
    assign rem s!"sub i64 {diff}, 1"
    let ge ← tmp s!"select i1 {eq}, i64 1, i64 2"
    switch ls (← tmp s!"select i1 {lt}, i64 0, i64 {ge}")
  | .brAdj a n b _ =>
    let endPtr ← gep (← val a) (← val n)
    branch2 ls (← tmp s!"icmp eq ptr {endPtr}, {← val b}")
  | .brAligned r a _ => branch2 ls (← aligned r a)
  | .brDivLen n stride d => branch2 ls (← divisible n stride d)
  | .brPoolCastPod elem r len d n =>
    let p := (← read).p
    let stride ← need (p.sizeOfElem elem) "stride"
    let a ← need (p.alignOfElem elem) "alignment"
    shuffleView r [d]
    move d r
    let ok ← divisible len stride n
    if a == 1 then return ← branch2 ls ok
    branch2 ls (← tmp s!"and i1 {ok}, {← aligned r a}")
  | .brAllocCell size ar minA _ _ _ len r _ .. =>
    move len size
    let a ← val ar
    let valid ← if minA ≥ 2^64 then pure "false" else tmp s!"icmp uge i64 {a}, {minA}"
    -- Invalid alignments take the failure edge without allocating a cell.
    let align ← tmp s!"select i1 {valid}, i64 {a}, i64 0"
    assign r s!"call ptr @rt_alloc_aligned(i64 {← val size}, i64 {align})"
    branch2 ls (← tmp s!"icmp ne ptr {← val r}, null")
  | .brMatch tid r .. => switch ls (← matchValue tid r)
  | .brOpenPack k _ _ tag rs .. => switch ls (← packValue k tag rs)
  | .brSpawn k rs _ _ _ d .. => branch2 ls (← spawnWorker k rs d)

private def armBindings (cond : NarrowCond) (i : Nat) : M Unit := do
  match cond with
  | .brMatch tid r _ _ (.pool arms) =>
    let ds ← need arms[i]? "match arm"
    let arm ← need (← layout tid).arms[i]? "layout arm"
    for (d,_) in ds, f in arm.fields do bindReg d (← offset (← val r) f.off)
  | .brOpenPack _ _ _ _ rs _ arms =>
    let spec ← need arms[i]? "open arm"
    unpack spec.valDsts rs
  | _ => pure ()

/-- Straight-line data movement for a certified live arm, matching `LambekProof.DeadBranch.erasedNarrow`. -/
private def erasedBranch (cond : NarrowCond) (live : Nat) : M Unit := do
  match cond, live with
  | .brNz r d, 0 =>
    if (← typeOfReg d).isSome then move d r
  | .brLt r _ d, 0 | .brLe r _ d, 0 => move d r
  | .brTakeBytes n k _ _ d, 0 =>
    if k ≥ 2^64 then throw "impossible certified brTakeBytes"
    interval d (.binary "sub" (← operand n) (.text (toString k)))
  | .brUnconsLen .., 0 | .brAligned .., 0 | .brAdj .., 0
  | .brHasFeat .., 0 | .brHasFeat .., 1 | .brSwitch .., _ => pure ()
  | .brUnconsLen n _ _ _ d, 1 =>
    assign d s!"sub i64 {← val n}, 1"
  | .brDivLen n stride d, 0 =>
    if stride ≥ 2^64 then bindReg d "0"
    else assign d s!"udiv i64 {← val n}, {stride}"
  | .brPoolCastPod elem r len d n, 0 =>
    let stride ← need ((← read).p.sizeOfElem elem) "stride"
    shuffleView r [d]
    move d r
    if stride ≥ 2^64 then bindReg n "0"
    else assign n s!"udiv i64 {← val len}, {stride}"
  | .brMatch .., i | .brOpenPack .., i => armBindings cond i
  | .brLtIdx i j n _ _ pre _ post rem, 0 =>
    let lo ← val i; let hi ← val j
    splitIndex pre post lo (← val n)
    let diff ← tmp s!"sub i64 {hi}, {lo}"
    assign rem s!"sub i64 {diff}, 1"
  | .brLtIdx i _ n _ _ pre _ post _, 1 =>
    splitIndex pre post (← val i) (← val n)
  | .brLtIdx i j n _ _ pre _ post rem, 2 =>
    let lo ← val j; let hi ← val i
    splitIndex pre post lo (← val n)
    let diff ← tmp s!"sub i64 {hi}, {lo}"
    assign rem s!"sub i64 {diff}, 1"
  | _, _ => throw "non-erasable certified branch arm"

-- The runtime has a closed C ABI. Do not interpolate arbitrary external
-- symbol names or allow mismatched prototypes through opaque pointers.
private def runtimeName (name : String) (ins outs : List Ty) : M String := do
  let name := match name with
    | "readFd" => "rt_read_fd" | "writeFd" => "rt_write_fd"
    | "monoNanos" => "rt_mono_nanos" | "futexWaitEq" => "rt_futex_wait_eq"
    | x => x
  let expected := match name with
    | "rt_read_fd" | "rt_write_fd" => some [Ty.word,.ptr,.word]
    | "rt_mono_nanos" | "rt_argc" => some []
    | "rt_argv" => some [.word,.ptr,.word]
    | "rt_getenv" => some [.ptr,.word,.ptr,.word]
    | "rt_mmap_ro" | "rt_munmap" => some [.ptr,.word]
    | "rt_futex_wait_eq" => some [.ptr,.word]
    | _ => none
  let result := if name == "rt_mmap_ro" then [Ty.ptr,.word] else [.word]
  unless expected == some ins && outs == result do throw s!"unsupported external ABI: {name}"
  return "@" ++ name

-- All implementations share the signature's capabilities, even if LLVM
-- later resolves a function pointer or closure to a direct call.
private def indirectFeats (r : Nat) : M (List IsaFeat) := do
  let sid ← match (← fact r).ty with
    | .fnPtr sid | .closure _ sid .. => pure sid
    | _ => throw "invalid indirect call target"
  let sig ← need ((← read).p.sigIndex.get sid) "indirect call signature"
  return sig.paramCaps.filterMap capFeat?

private def call (target : CallTarget) (rs : List Nat) (dst : Option (List Nat)) : M Unit := do
  let c ← read
  let args ← live rs
  let ins ← args.mapM ty
  let xs ← args.mapM val
  let ds ← live (dst.getD [])
  let outs ← if dst.isSome then ds.mapM ty else pure (results c.p c.f)
  let (name,conv,argv,exactSig,calleeFeats) ← match target with
    | .direct k => do
      let g ← need (c.p.functions.get k) "callee"
      let same := c.ff.sigMatchTailCalls.contains k && cc c.f.cc == cc g.cc &&
        params c.p c.f == params c.p g && results c.p c.f == results c.p g
      let feats := if (c.wrappers.get k).isSome then [] else fnFeats g
      pure (fn k,cc g.cc,← typed ins xs,same,feats)
    | .indirect r => pure (← val r,cc .fast,← typed ins xs,false,← indirectFeats r)
    | .closure r => do
      let self ← val r
      let code ← tmp s!"load ptr, ptr {self}, align 1"
      pure (code,cc .fast,← typed (.ptr::ins) (self::xs),false,← indirectFeats r)
    | .extern k => do
      let e ← need (c.p.foreign.get k) "external"
      let sym ← runtimeName e.name ins outs
      if sym == "@rt_futex_wait_eq" then
        let [r,x] := xs | throw "invalid futex call"
        pure (sym,"",s!"ptr {r}, i32 {← narrowWord "i32" x}",false,[])
      else pure (sym,"",← typed ins xs,false,[])
  let t := retTy outs
  let rhs := s!"call {conv}{t} {name}({argv}){callAttr c.feats calleeFeats}"
  if dst.isSome then return ← bindResults ds (← callResult outs rhs)
  let text := (if exactSig then "musttail " else "tail ") ++ rhs
  if outs.isEmpty then
    instr text
    instr "ret void"
  else
    let result ← tmp text
    instr s!"ret {t} {result}"

private structure Block where
  label : String
  slots : List (Nat × String)

private def block (vs : ValPorts) : M Block := do
  let ds ← live (vs.map Prod.fst)
  let slots ← ds.mapM fun d => do pure (d,← stack (← ty d).ir)
  return ⟨← fresh "bb",slots⟩

private def jump (b : Block) (rs : List Nat) : M Unit := do
  let xs ← live rs
  unless b.slots.length == xs.length do throw "jump arity mismatch"
  for (d,slot) in b.slots, r in xs do
    let known := (← get).shuffleIndices
    if known.contains d && !known.contains r then
      modify fun s => {s with shuffleIndices := known.erase d}
    instr s!"store {(← ty d).ir} {← val r}, ptr {slot}, align 8"
  instr s!"br label %{b.label}"

private def enter (b : Block) : M Unit := do
  line (b.label ++ ":")
  for (d,slot) in b.slots do assign d s!"load {(← ty d).ir}, ptr {slot}, align 8"

private def Context.width (c : Context) (r : VReg) : IntWidth :=
  match c.values[r]? with
  | some (_, {ty := .bits (.int w), ..}) => w
  | _ => .u64

private def invoke (w : Worker) : M Unit := do
  let c ← read
  let ts := results c.p c.f
  let outs := (ts.zip w.forwarded).filterMap fun (t,r) => if r.isNone then some t else none
  let args ← typed (← w.args.mapM ty) (← w.args.mapM val)
  let mut ys ← callResult outs s!"call fastcc {retTy outs} {fn c.f.id}_loop({args})"
  let mut xs := #[]
  for r in w.forwarded do
    match r with
    | some v => xs := xs.push (← val v)
    | none =>
      xs := xs.push (← need ys.head? "worker result")
      ys := ys.tail
  ret ts xs.toList

private structure Control where
  ranges : Passes.BitRange.Facts := {}
  worker : Option Worker := none
  feedback : List Bool := []
  joins : List (JoinId × Block) := []
  loop : Option Block := none
  loopParams : List VReg := []
  dots : Option (List DotAcc) := none
  revPath : List Nat := []

private def Control.step (ctl : Control) (i : Nat) : Control :=
  { ctl with revPath := i :: ctl.revPath, dots := none }

private def certifiedArm (ctl : Control) : M (Option Nat) := do
  let c ← read
  if c.certLive.isEmpty then return none
  let path := ctl.revPath.reverse
  return (c.certLive.find? fun (id, p, _) => id == c.f.id && p == path).map (·.2.2)

-- A register can have different facts in sibling arms. Scope the row to
-- this instruction alone, even when a certified branch elides its test.
private def atSite (ctl : Control) (emit : M Unit) : M Unit := do
  let some here := (← read).factsByRevPath.lookup ctl.revPath | return ← emit
  withReader (fun c => {c with here}) emit

mutual
private def expr (ctl : Control) (e : Expr) : M Unit := do
  match e with
  | .step i n =>
    let next := {ctl.step 0 with ranges := ctl.ranges.step (← read).width i}
    if let .pure (.simd (.splat ⟨.v128,.u8⟩) _) [r] d := i then
      if ctl.ranges.maxVal (ctl.ranges.root r) < 16 then markIndices d
    match i with
    | .pure .. | .ghost (.dupImm ..) | .ghost (.dropImm ..) =>
      let dots ← ctl.dots.getDM do return dotAccs (← read) ctl.loopParams e
      atSite ctl (stepInstr i dots)
      expr { next with dots := some dots } n
    | _ => atSite ctl (stepInstr i); expr next n
  | .call t vs _ ds _ _ _ n => call t vs (some ds); expr (ctl.step 0) n
  | .threadJoin r _ ds _ _ n => joinWorker r ds; expr (ctl.step 0) n
  | .jp j vs _ _ body cont =>
    let b ← block vs
    -- A nonrecursive join is emitted after all its incoming jumps. Meet
    -- their index guarantees by intersection, including zero-fill edges.
    for (d,t) in vs do
      if t == .bits (.vec ⟨.v128,.u8⟩) then markIndices d
    expr { ctl.step 1 with joins := (j,b)::ctl.joins } cont
    enter b
    expr {ctl.step 0 with ranges := ctl.ranges.join (← read).width j vs cont} body
  | .loop vs _ _ ds _ _ body =>
    if let some w := ctl.worker then
      if w.path == ctl.revPath then return ← invoke w
    let (ranges,_) := ctl.ranges.loop (← read).width vs ds body
    let b ← block ds
    jump b vs
    enter b
    expr { ctl.step 0 with loop := some b, loopParams := ds.map Prod.fst, ranges, feedback := [] } body
  | .branch cond es =>
    if (← read).certLive.isEmpty then
      if let some arm := ctl.ranges.selectedArm cond then
        erasedBranch cond arm
        return ← liveArmExpr {ctl with ranges := ctl.ranges.arm cond arm} arm 0 es
    if let some liveArm ← certifiedArm ctl then
      erasedBranch cond liveArm
      modify fun s => { s with certified := s.certified + 1 }
      liveArmExpr ctl liveArm 0 es
    else
      let labels ← es.mapM fun _ => fresh "bb"
      atSite ctl (branch cond labels)
      arms ctl cond 0 labels es
  | .jmp j vs .. => jump (← need (ctl.joins.lookup j) "join") vs
  | .contLoop vs .. =>
    let vs := if ctl.feedback.isEmpty then vs else Passes.StructOpt.retain ctl.feedback vs
    jump (← need ctl.loop "loop") vs
  | .tailCall t vs .. =>
    if (← get).outlining then throw "worker tail transfer"
    call t vs none
  | .ret vs .. =>
    let rs ← live vs
    if (← get).outlining then
      let xs ← rs.mapM operand
      modify fun s => {s with exits := (s.code.size,xs)::s.exits}
      line ""
    else ret (← rs.mapM ty) (← rs.mapM val)
  | .exit r _ =>
    instr s!"call void @rt_exit(i64 {← val r})"
    instr "unreachable"
  | .trap _ =>
    instr "call void @llvm.trap()"
    instr "unreachable"

private def liveArmExpr (ctl : Control) (live i : Nat) : List Expr → M Unit
  | [] => throw "certified arm out of range"
  | e :: es =>
    if i == live then expr (ctl.step live) e
    else liveArmExpr ctl live (i + 1) es

private def arms (ctl : Control) (cond : NarrowCond) (i : Nat) (ls : List String) :
    List Expr → M Unit
  | [] => pure ()
  | e::es => do
    let l::ls := ls | throw "missing branch label"
    line (l ++ ":")
    armBindings cond i
    expr {ctl.step i with ranges := ctl.ranges.arm cond i} e
    arms ctl cond (i+1) ls es
end

-- Both .ptr and .optPtr lower to LLVM ptr. Only the original port's facts
-- can establish nonnull, independently of its aliasing and access mode.
private def ptrParamAttrs (ff : FuncFacts) (i : Nat) : String :=
  (if ff.noaliasParams.contains i then " noalias" else "") ++
  (if ff.readonlyPoolParams.contains i then " readonly" else "") ++
  (if ff.nonnullParams.contains i then " nonnull" else "")

-- Only a single top-level trace, with one shared non-recursive exit,
-- can use this calling convention. A tail transfer must retain its ABI.
private structure LoopSite where
  exitId : JoinId
  exitParams : ValPorts
  exitBody : Expr
  outer : Control
  header : Control
  initial : List VReg
  ports : ValPorts
  body : Expr

private def findTrace (c : Context) (ctl : Control) :
    Expr → Option (Control × List VReg × ValPorts × Expr)
  | .step i e => findTrace c {ctl.step 0 with ranges := ctl.ranges.step c.width i} e
  | .branch k [a,b] => do
    let l := Passes.StructOpt.hasLoop a
    guard (l != Passes.StructOpt.hasLoop b)
    if l then findTrace c {ctl.step 0 with ranges := ctl.ranges.arm k 0} a
    else findTrace c {ctl.step 1 with ranges := ctl.ranges.arm k 1} b
  | .loop vs _ _ ps _ _ body => some (ctl,vs,ps,body)
  | _ => none

private def findSite (c : Context) (ctl : Control) : Expr → Option LoopSite
  | .step i e => findSite c {ctl.step 0 with ranges := ctl.ranges.step c.width i} e
  | .jp j ps _ _ out inner => do
    guard (!Passes.StructOpt.hasLoop out)
    let (h,vs,ds,b) ← findTrace c (ctl.step 1) inner
    return ⟨j,ps,out,ctl.step 0,h,vs,ds,b⟩
  | _ => none

private def shouldNoInline (f : Func) :=
  Passes.StructOpt.hasLoop f.body && Passes.StructOpt.cost f.body > 80

private def Operand.outer : Operand → Option VReg
  | .capture r => some r
  | _ => none

-- Return only the columns that differ between exits or are computed
-- locally. Remaining columns are the same outer SSA wire on every exit.
private def finishExits (ts : List Ty) : M (List (Option VReg) × List Ty) := do
  let exits := (← get).exits
  let (_,first)::_ := exits | throw "no returning exit"
  let forwarded := first.zipIdx.map fun (x,i) =>
    if exits.all (fun (_,xs) => (xs[i]? >>= Operand.outer) == x.outer) then x.outer else none
  let mask := forwarded.map Option.isSome
  let outs := Passes.StructOpt.retain mask ts
  for (index,xs) in exits do
    let code := (← get).code
    modify fun s => {s with code := #[]}
    ret outs (← (Passes.StructOpt.retain mask xs).mapM materialize)
    let lines := String.intercalate "\n" (← get).code.toList
    modify fun s => {s with code := code.set! index lines}
  return (forwarded,outs)

private def scalarABI (ts : List Ty) := ts.all fun t => t == .word || t == .ptr

private def outline (site : LoopSite) (group : String) : M Worker := do
  let c ← read
  let h := site.header
  let ts := results c.p c.f
  let (ranges,fixed) := h.ranges.loop c.width site.initial site.ports site.body
  let ps := Passes.StructOpt.retain fixed site.ports
  let ds ← live (ps.map Prod.fst)
  let vs ← live (Passes.StructOpt.retain fixed site.initial)
  unless scalarABI ts && scalarABI (← ds.mapM ty) do throw "non-scalar worker ABI"
  -- Start a separate SSA namespace. Literals are closed terms, and only
  -- materializing a free operand adds it to the capture list.
  let names := c.values.map fun (r,_) =>
    match h.ranges.defs.get r with
    | some (.literal n) => some (Operand.text (toString n))
    | _ => some (Operand.capture r)
  modify fun s => {s with names,outlining := true}
  for ((d,_),v) in site.ports.zip site.initial, ok in fixed do
    if ok then move d v
  let out ← block site.exitParams
  let loopBlock ← block ps
  for (d,slot) in loopBlock.slots do
    instr s!"store {(← ty d).ir} %arg{d}, ptr {slot}, align 8"
  instr s!"br label %{loopBlock.label}"
  enter loopBlock
  expr {h.step 0 with
    ranges, loop := some loopBlock, feedback := fixed
    loopParams := site.ports.map Prod.fst, joins := [(site.exitId,out)]} site.body
  enter out
  expr site.outer site.exitBody
  let (forwarded,outs) ← finishExits ts
  let caps := (← get).captures.reverse
  let args := vs ++ caps
  unless args.length < (params c.p c.f).length || outs.length < ts.length do
    throw "unchanged worker ABI"
  unless scalarABI (← caps.mapM ty) do throw "non-scalar capture"
  let formals ← ds.mapM fun d => do pure s!"{(← ty d).ir} %arg{d}"
  let env ← caps.mapM fun d => do pure s!"{(← ty d).ir} %env{d}"
  let sig := s!"private fastcc {retTy outs} {fn c.f.id}_loop({csv (formals ++ env)})"
  let s ← get
  let code := String.intercalate "\n"
    (["define " ++ sig ++ " unnamed_addr noinline nounwind" ++ group ++ " {","entry:"] ++
      s.allocas.toList ++ s.code.toList ++ ["}\n"])
  return ⟨h.revPath,args,forwarded,code⟩

-- Only a capability-independent wrapper may inline into a caller with
-- fewer ISA features. The private worker keeps the full feature group.
private def scalarWrapper : Expr → Bool
  | .step (.pure (.simd ..) ..) _ => false
  | .step (.pure ..) e | .step (.mem (.mkPack ..)) e | .step (.mem (.openPack ..)) e
  | .step (.ghost (.dupImm ..)) e | .step (.ghost (.dropImm ..)) e => scalarWrapper e
  | .jp _ _ _ _ b e => scalarWrapper b && scalarWrapper e
  | .branch (.brSwitch ..) [a,b] | .branch (.brLe ..) [a,b]
  | .branch (.brLt ..) [a,b] | .branch (.brNz ..) [a,b] => scalarWrapper a && scalarWrapper b
  | .loop .. | .jmp .. | .ret .. => true
  | _ => false

private def tryOutline (group : String) : M (Option Worker) := do
  let c ← read
  unless c.certLive.isEmpty && c.factsByRevPath.isEmpty && shouldNoInline c.f do return none
  let some site := findSite c {} c.f.body | return none
  unless scalarWrapper c.f.body do return none
  -- Speculative emission owns its declarations, slots and temporary
  -- names. A failed eligibility check leaves ordinary emission untouched.
  match ((outline site group).run c).run {} with
  | .error _ => return none
  | .ok (worker,s) =>
    for decl in s.decls do declare decl
    modify fun t => {t with workers := (s.workers ++ t.workers).eraseDups}
    return some worker

private def functionBody (index : Nat) : M String := do
  let c ← read
  let mut args := #[]
  for ((r,v),i) in c.f.paramVals.zipIdx do
    if let some t := lower c.p v then
      let x := s!"%v{r}"
      bindReg r (← fromABI t x)
      let attr := if t == .ptr then ptrParamAttrs c.ff i else ""
      args := args.push s!"{t.abi}{attr} {x}"
  let feats := targetFeatures c.arch c.feats
  let group := if feats.isEmpty then "" else s!" #{index}"
  let worker := c.wrappers.get c.f.id
  expr {worker} c.f.body
  let s ← get
  unless s.certified == c.certLive.length do
    throw s!"certified plan mismatch in function {c.f.id}: applied {s.certified} of {c.certLive.length}"
  let sig := s!"{cc c.f.cc}{retTy (results c.p c.f)} {fn c.f.id}({csv args.toList})"
  unless feats.isEmpty do
    declare ("attributes" ++ group ++ " = { \"target-features\"=\"" ++ feats ++ "\" }")
  let s ← get
  let attrs := if worker.isSome then " alwaysinline" else group
  return (worker.map Worker.code).getD "" ++ String.intercalate "\n"
    (["define internal " ++ sig ++ " nounwind" ++ attrs ++ " {","entry:"] ++
    s.allocas.toList ++ s.code.toList ++ ["}\n"])

private def entry (p : Env) (f : Func) : M Unit := do
  unless (params p f).isEmpty do throw "lambek_entry requires nullary main"
  let outs := results p f
  line (entrySignature ++ " {")
  let xs ← callResult outs s!"call {cc f.cc}{retTy outs} {fn f.id}(){callAttr [] (fnFeats f)}"
  let code := ((outs.zip xs).find? fun (t,_) => t == .word).map Prod.snd
  instr s!"ret i64 {code.getD "0"}"
  line "}"

private def byteField (bs : List UInt8) : String × String :=
  let t := s!"[{bs.length} x i8]"
  (t,t ++ " [" ++ csv (bs.map fun b => s!"i8 {b}") ++ "]")

private def staticGlobal (arch : TargetArch) (s : StaticDecl) : Except String String := do
  unless s.align ≤ 2^32 do throw "static alignment exceeds LLVM's limit"
  let mut fields := #[]
  let mut pos := 0
  let mut rest := s.bytes
  for r in s.relocs.mergeSort (fun a b => atReloc a ≤ atReloc b) do
    let gap := atReloc r - pos
    if gap > 0 then fields := fields.push (byteField (rest.take gap))
    let x := match r with
      | .fnPtr _ k => fn k
      | .staticPtr _ id off => s!"getelementptr inbounds (i8, ptr @static_{id}, i64 {off})"
    fields := fields.push ("ptr","ptr " ++ x)
    pos := atReloc r + 8
    rest := rest.drop (gap+8)
  if !rest.isEmpty || fields.isEmpty then fields := fields.push (byteField rest)
  let types := csv (fields.toList.map Prod.fst)
  let values := csv (fields.toList.map Prod.snd)
  let sec := if arch.isDarwin then
    (if s.relocs.isEmpty then "__TEXT,__const" else "__DATA_CONST,__const") else ".rodata"
  return s!"@static_{s.id} = private constant " ++ "<{ " ++ types ++ " }> <{ " ++ values ++
    s!" }>, section \"{sec}\", align {s.align}"

private def emit (p : Env) (facts : ProgFacts) (arch : TargetArch)
    (certLive : CertLivePlan := []) (certFacts : CertProgFacts := []) : Except String String := do
  unless certLive.all (fun t => (p.functions.get t.1).isSome) do
    throw "unknown certified function"
  let some main := p.functions.get p.main | throw "missing main"
  let some mf := facts.lookupFunc? p.main | throw "missing main facts"
  let header := s!"target datalayout = \"{arch.dataLayout}\"\ntarget triple = \"{arch.triple}\"\n"
  let mut parts := #[header,runtimeDecls,"declare void @llvm.trap()",
    "declare i64 @rt_argc() nounwind",
    "declare i64 @rt_argv(i64, ptr, i64) nounwind",
    "declare i64 @rt_getenv(ptr, i64, ptr, i64) nounwind",
    "declare { ptr, i64 } @rt_mmap_ro(ptr, i64) nounwind",
    "declare i64 @rt_munmap(ptr, i64) nounwind"]
  for s in p.statics do parts := parts.push (← staticGlobal arch s)
  let mut state : Out := {}
  let mut wrappers : Table Worker := .nil
  let mut contexts := #[]
  -- Decide every worker before setting feature barriers at direct calls.
  for f in p.funcs, i in [:p.funcs.length] do
    let some ff := facts.lookupFunc? f.id | throw s!"missing facts for function {f.id}"
    let fnCert := certLive.filter (fun t => t.1 == f.id)
    let rows := certFacts.filterMap fun (id,row) =>
      if id == f.id then some (row.path.reverse,row) else none
    let ctx := Context.mk arch p f ff ff.valFacts.toArray (fnFeats f) fnCert rows {} .nil
    contexts := contexts.push ctx
    let group := if (targetFeatures arch ctx.feats).isEmpty then "" else s!" #{i}"
    let (plan,s) ← ((tryOutline group).run ctx).run state
    if let some w := plan then wrappers := wrappers.put f.id w
    state := s
  for c in contexts, i in [:contexts.size] do
    let ctx := {c with wrappers}
    let f := ctx.f
    let (body,s) ← ((functionBody i).run ctx).run {state with names := Array.replicate f.numVals none, certified := 0}
    parts := parts.push body
    state := {workers := s.workers, decls := s.decls}
  let ctx := Context.mk arch p main mf mf.valFacts.toArray (fnFeats main) [] [] {} wrappers
  for id in state.workers do
    let some f := p.functions.get id | throw "missing worker"
    let (_,s) ← ((thunk p f).run ctx).run {}
    parts := parts ++ s.code
  let (_,s) ← ((entry p main).run ctx).run {}
  return String.intercalate "\n" (parts.toList ++ s.code.toList ++ state.decls ++ ["!0 = !{}\n"])

end LLVM

def emitLLVM (p : Prog) (arch : TargetArch) (certLive : CertLivePlan := [])
    (certFacts : CertProgFacts := []) : Except String String := do
  unless p.wordWidth == .w64 do throw "emitLLVM requires 64-bit words"
  verifyProg p
  let some facts := RichFacts.extractProgFacts p | throw "fact extraction failed"
  let some env := Verify.index p | throw "invalid declaration index"
  LLVM.emit env facts arch certLive certFacts

end LambekEmit
