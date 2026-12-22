import LambekBackend.Native.MSSASem

/-! Scalar translation validation before register allocation. -/
namespace LambekBackend
open LambekSpec

/-- For B = 2^64 and t = 2^shift, the multiplier B + magic rounds B*t/n
up, with error at most t/n. The bound is inclusive since |x| < B.
Check the shift before forming the power on untrusted input. -/
def validDivConst (d magic shift : UInt64) (signed : Bool) : Bool :=
  let n := ISel.magnitude .w64 signed d
  d != 0 && shift.toNat ≤ 64 && decide (
    let t := 2 ^ shift.toNat
    let prod := (2^64 + magic.toNat) * n
    0 < n ∧ (shift.toNat = 0 → n = 1) ∧
    2^64 * t ≤ prod ∧ prod ≤ 2^64 * t + t ∧ prod < 2^64 * t + n)

abbrev evalDivNzExact := evalDivNz .w64

namespace ValMach

theorem reciprocal {a n b t m : Nat} (ha : a < b) (ht : 0 < t) (hn : 0 < n)
    (lo : b*t ≤ m*n) (hi : m*n ≤ b*t+t) : a*m / (b*t) = a/n := by
  apply Nat.div_eq_of_lt_le
  · apply Nat.le_of_mul_le_mul_right _ hn
    calc
      _ = a/n*n * (b*t) := Nat.mul_right_comm ..
      _ ≤ a * (b*t) := Nat.mul_le_mul_right _ (Nat.div_mul_le_self ..)
      _ ≤ a * (m*n) := Nat.mul_le_mul_left _ lo
      _ = _ := (Nat.mul_assoc ..).symm
  · apply Nat.lt_of_mul_lt_mul_right (a := n)
    have h := Nat.lt_mul_div_succ a hn
    rw [Nat.mul_comm n] at h
    calc
      _ = a * (m*n) := Nat.mul_assoc ..
      _ ≤ a * (b*t+t) := Nat.mul_le_mul_left _ hi
      _ = a*(b*t) + a*t := Nat.mul_add ..
      _ < a*(b*t) + b*t := Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_right ha ht) _
      _ = (a+1)*(b*t) := (Nat.succ_mul ..).symm
      _ ≤ (a/n+1)*n*(b*t) := Nat.mul_le_mul_right _ h
      _ = _ := Nat.mul_right_comm ..

theorem magnitude_lt (s : Bool) (x : UInt64) : ISel.magnitude .w64 s x < 2^64 := by
  have hx := x.toNat_lt
  unfold ISel.magnitude
  split
  · rename_i h
    have := (Bool.and_eq_true _ _).mp h |>.2
    have h' : x.toNat ≥ 2^63 := of_decide_eq_true this
    change 2^64 - x.toNat < 2^64
    omega
  · exact hx

theorem high {a : Nat} (ha : a < 2^64) (m : UInt64) :
    (evalAluOp .umulhi .u64 (UInt64.ofNat a) m).toNat = a*m.toNat / 2^64 ∧
    a*m.toNat / 2^64 ≤ a := by
  have h : a*m.toNat / 2^64 ≤ a := by
    apply Nat.le_of_lt_succ
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), Nat.succ_mul]
    exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.le_of_lt m.toNat_lt))
      (Nat.lt_add_of_pos_right (Nat.two_pow_pos _))
  refine ⟨?_,h⟩
  change (UInt64.ofNat ((((UInt64.ofNat a).toNat % 2^64) * (m.toNat % 2^64) / 2^64) %
    2^64)).toNat = _
  rw [uint64_toNat_ofNat_lt ha, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt m.toNat_lt,
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt h ha), uint64_toNat_ofNat_lt (Nat.lt_of_le_of_lt h ha)]

theorem quotient {a n k : Nat} (ha : a < 2^64) (m : UInt64) (hn : 0 < n)
    (one : k = 0 → n = 1) (lo : 2^64 * 2^k ≤ (2^64+m.toNat)*n)
    (hi : (2^64+m.toNat)*n ≤ 2^64 * 2^k + 2^k) :
    (let h := (evalAluOp .umulhi .u64 (UInt64.ofNat a) m).toNat
     if k == 0 then a else ((a-h)/2+h) >>> (k-1)) = a/n := by
  obtain ⟨hh,le⟩ := high ha m
  cases k with
  | zero => simp [one rfl]
  | succ k =>
    have avg : (a-a*m.toNat/2^64)/2 + a*m.toNat/2^64 = (a+a*m.toNat/2^64)/2 := by omega
    have add : a+a*m.toNat/2^64 = a*(2^64+m.toNat)/2^64 := by
      rw [Nat.mul_add, Nat.mul_comm a (2^64), Nat.mul_add_div (Nat.two_pow_pos _)]
    simp only [Nat.succ_ne_zero, beq_iff_eq, ↓reduceIte, Nat.add_sub_cancel, hh, avg,
      Nat.shiftRight_eq_div_pow, add]
    rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, ← Nat.pow_succ']
    exact reciprocal ha (Nat.two_pow_pos _) hn lo hi

end ValMach

theorem magicDiv_eq {d magic shift : UInt64} {rem signed : Bool}
    (ok : validDivConst d magic shift signed = true) (x : UInt64) :
    ISel.evalDivConst .w64 d magic shift rem signed x =
      evalDivNzExact rem signed x d := by
  simp only [validDivConst, Bool.and_eq_true, decide_eq_true_iff] at ok
  obtain ⟨_,hn,one,lo,hi,_⟩ := ok
  have h := ValMach.quotient (ValMach.magnitude_lt signed x) magic hn one lo hi
  unfold ISel.evalDivConst
  dsimp only [WordWidth.intWidth] at h ⊢
  rw [h, ← Nat.mod_eq_sub_div_mul]
  cases signed with
  | false =>
    have h₁ := Nat.lt_of_le_of_lt (Nat.div_le_self x.toNat d.toNat) x.toNat_lt
    have h₂ := Nat.lt_of_le_of_lt (Nat.mod_le x.toNat d.toNat) x.toNat_lt
    cases rem <;> simp [evalDivNzExact, evalDivNz, ISel.magnitude,
      show WordWidth.w64.maxAddr = 2^64 from rfl, Nat.mod_eq_of_lt h₁, Nat.mod_eq_of_lt h₂]
  | true =>
    unfold evalDivNzExact evalDivNz
    by_cases edge : x.toNat = WordWidth.w64.halfAddr ∧ d.toNat = WordWidth.w64.maxAddr - 1
    · cases rem <;> rw [ISel.magnitude, ISel.magnitude, edge.1, edge.2] <;> decide
    · cases rem <;> simp [ISel.magnitude, edge]

namespace ValMach
open Verify (Table)

def ports (ps : ValPorts) : MPorts :=
  ps.filterMap fun (r,t) => if t.isZeroSlot then none else some (r,.gpr)

def classes (ts : List (ValTy PoolRef)) : List VClass :=
  (ts.filter (!·.isZeroSlot)).map fun _ => .gpr

/-- Lexical facts survive control boundaries. The pending equations and
effect list describe just the straight-line block being checked. -/
structure Ctx where
  p : Prog
  ft : RawFuncTypes
  abi : CallABI
  fid : FuncId
  plan : CertLivePlan
  path : BranchPath := []
  aliases : Table MVReg := .nil
  facts : Table MSSAInstr := .nil
  ready : Table Unit := .nil
  pending : Table (Nat × MSSAInstr) := .nil
  effects : List MSSAInstr := []
  epoch : Nat := 0
  frames : Array VReg := #[]
  -- The ordered allocation roots distinguish reuse of a stack colour.
  joinFrames : Table (Array VReg) := .nil
  loopFrames : Option (Array VReg) := none
  aligns : List (VReg × Nat)
  immutable : Table Unit

/-- Thread only fresh temporary names and the count of consumed certificates
across siblings. No sibling inherits another arm's equations. -/
structure Cursor where
  tmp : Nat
  used : Nat := 0

namespace Ctx

def child (c : Ctx) (i := 0) := if c.plan.isEmpty then c else { c with path := i::c.path }
def reg (c : Ctx) (r : Nat) := (c.aliases.get r).getD r
def dep (c : Ctx) (r : Nat) := (c.ft.valTy r).any ValTy.isDep
def runtime (c : Ctx) (r : Nat) := (c.ft.valTy r).any (!·.isZeroSlot)
def live (c : Ctx) (xs : List Nat) := (xs.filter c.runtime).map c.reg
def available (c : Ctx) (xs : List Nat) := xs.all fun x => (c.ready.get x).isSome
def bind (c : Ctx) (ds : List Nat) := { c with ready := ds.foldl (·.put · ()) c.ready }
def literal (c : Ctx) (r : Nat) : Option UInt64 :=
  match c.facts.get r with | some (.movImm v _) => some v | _ => none

def boolean (c : Ctx) (r : Nat) : Bool :=
  match c.facts.get r with
  | some (.ptrEq ..) => true
  | some (.alu op ..) => MachCond.isComparison op
  | _ => false

def fact (c : Ctx) (i : MSSAInstr) : MSSAInstr :=
  match i with
  -- Record the allocation's SSA name. A subsequent push can reuse its colour.
  | .leaAddr (.stackSlot k off) d => .leaAddr (.baseDisp (c.frames[k]?.getD d) off) d
  | .movReg r _ | .slotCast r _ => (c.facts.get r).getD i
  | .unop (.trunc _) r _ => if c.boolean r then (c.facts.get r).getD i else i
  | .alu .mul .u64 a b d =>
    match c.literal a,c.literal b with
    | some x,some y => .movImm (x*y) d
    | _,_ => i
  | .aluImm .mul .u64 (.ofNat k) r d =>
    ((c.literal r).map fun v => MSSAInstr.movImm (v * UInt64.ofNat k) d).getD i
  | _ => i

def barrier : MSSAInstr → Bool
  | .load .. | .store .. | .divNz .. | .divConst .. => false
  | i => !i.pureRemovable

def requireOp (c : Ctx) (i : MSSAInstr) : Ctx :=
  { c with effects := i::c.effects, epoch := c.epoch + (barrier i).toNat }

def add (c : Ctx) (i : MSSAInstr) : Ctx :=
  let xs := i.uses.filter c.dep
  let chain := !xs.isEmpty || i.defs.any c.dep
  let c := match i.defs with
    | [d] => { c with facts := c.facts.put d (c.fact i) }
    | _ => c
  let c := match i.defs with
    | [d] => if i.pureRemovable && !chain then
        { c with pending := c.pending.put d (c.epoch,i) }
      else c.requireOp i
    | _ => c.requireOp i
  if chain then c.requireOp (.depPreserve (if xs.isEmpty then i.uses else xs) i.defs) else c

def identity (c : Ctx) (r d : Nat) (nz := false) : Ctx :=
  if !c.runtime d then c else
  if c.dep r || c.dep d || (nz && c.boolean (c.reg r)) ||
      (c.ft.valTy r).any (fun t => match t with | .bits (.int w) => w != .u64 | _ => false)
  then c.add (.movReg (c.reg r) d) else { c with aliases := c.aliases.put d (c.reg r) }

def commutes : AluOp → Bool
  | .add | .mul | .and | .or | .xor | .eq => true
  | _ => false

def immediate (c : Ctx) (op : AluOp) (a b x n : Nat) : Bool :=
  (x == a && (c.literal b).any (·.toNat == n)) ||
  (commutes op && x == b && (c.literal a).any (·.toNat == n))

/-- Check the target's choice of operand form. The two unused multiplier
fields of a constant-divisor obligation carry no evidence. -/
def accepts (c : Ctx) (src dst : MSSAInstr) : Bool :=
  match src,dst with
  | .alu op w a b d, .aluImm q v (.ofNat n) x z =>
    op == q && w == v && d == z && c.immediate op a b x n
  | .unop (.trunc _) a d, .movReg x z => a == x && d == z && c.boolean x
  | .movReg a d, .slotCast x z => a == x && d == z
  | .divNz r s a b d, .divConst n m k u v x z =>
    r == u && s == v && a == x && d == z && c.literal b == some n && validDivConst n m k s
  | .divConst b _ _ r s a d, .divConst n m k u v x z =>
    r == u && s == v && a == x && d == z && b == n && validDivConst n m k s
  | _,_ => src == dst

/-- Loads commute with reads. Preserve write order and never commute an
access through a write. Division has no footprint but must be accounted for. -/
def exchange (i j : MSSAInstr) : Bool :=
  match i,j with
  | .load _ _ _ _ false _, .load _ _ _ _ false _ => true
  | .divNz .., _ | .divConst .., _ => !barrier j
  | _, .divNz .. | _, .divConst .. => !barrier i
  | _,_ => false

def consume (c : Ctx) (i : MSSAInstr) : List MSSAInstr → Option (List MSSAInstr)
  | [] => none
  | j::js => if c.accepts j i then some js
    else if exchange i j then (c.consume i js).map (j::·) else none

-- A push can trap or encounter an invalid explicit placement. Validate
-- the entire prefix independently of equations after that point.
def stopsBlock : MSSAInstr → Bool
  | .stackAlloc .. | .allocCell .. | .freeCell .. => true
  | _ => false

/-- Read the machine block in execution order. Freshness and availability
check the topological order, including address uses. An unmaterialized
equation can only be used through a separately justified fold. -/
def scan (c : Ctx) (todo : List MSSAInstr) (epoch : Nat) : MSSAExpr → Option (Ctx × MSSAExpr)
  | .step i n => do
    if stopsBlock i then
      guard todo.isEmpty
      return ({ c with pending := .nil, effects := [], epoch := 0 },.step i n)
    guard (c.available i.uses && i.defs.all fun d => (c.ready.get d).isNone)
    if let [d] := i.defs then
      if let some (k,j) := c.pending.get d then
        guard (epoch == k && c.accepts j i)
        return ← (c.bind [d]).scan todo epoch n
    let rest ← c.consume i todo
    (c.bind i.defs).scan rest (epoch + (barrier i).toNat) n
  | e => if todo.isEmpty then some ({ c with pending := .nil, effects := [], epoch := 0 },e)
         else none

def flush (c : Ctx) := c.scan c.effects.reverse 0

def pureStep (c : Ctx) (d : Nat) (op : PureOp) (rs : List Nat) : Option Ctx := do
  let i ← match op,rs with
    | .const w v, [] => some (MSSAInstr.movImm (w.trunc64 v) d)
    | .unop u, [r] => some (.unop u (c.reg r) d)
    | .toWord, [r] | .ptrAddr, [r] => some (.movReg (c.reg r) d)
    | .ptrEq, [r,s] => some (.ptrEq (c.reg r) (c.reg s) d)
    | .select w, [b,r,s] => some (.select w (c.reg b) (c.reg r) (c.reg s) d)
    | .alu a, [r,s] => do
      let .bits (.int w) ← c.ft.valTy r | none
      pure (MSSAInstr.alu a w (c.reg r) (c.reg s) d)
    | .divNz rem sign, [r,s] => some (.divNz rem sign (c.reg r) (c.reg s) d)
    | _,_ => none
  return c.add i

def base (c : Ctx) (x : Nat) (off : Int) : AddrMode :=
  match c.facts.get x with
  | some (.stackAlloc k _ _ root) =>
    if c.frames[k]? == some root then .stackSlot k off else .baseDisp x off
  | _ => .baseDisp x off

def addr (c : Ctx) (p : Nat) (off := 0) : AddrMode :=
  let b := c.reg p
  let n := Int.ofNat off
  if c.dep p then .baseDisp b n else
  match c.facts.get b with
  | some (.leaAddr a _) => match a with
    | .baseDisp x d => c.base x (d+n)
    | .sib x y s d => .sib x y s (d+n)
    | .ripStatic id d => .ripStatic id (d+n)
    | .stackSlot .. => .baseDisp b n
  | _ => c.base b n

def info (c : Ctx) (p off : Nat) : AccessInfo :=
  let natural := match c.ft.valTy p with
    | some (.ptr t ..) => (t.align? .w64 c.p.schema).getD 1
    | _ => 1
  let a := max natural ((c.aligns.lookup p).getD 1)
  ⟨p,if off == 0 then a else Nat.gcd a off,.system,false⟩

def readOnly (c : Ctx) (p k : Nat) : Bool :=
  match c.ft.valTy p,c.ft.capTy k with
  | some (.ptr _ (.cell i) ..),some (.mem _ j ..) => i == j && (c.immutable.get i).isSome
  | some (.ptr _ (.pool .static _) ..),some (.poolCap .static ..) => true
  | some (.ptr _ (.pool (.var i) _) ..),some (.poolCap (.var j) _ (.ro _)) => i == j
  | _,_ => false

def load (c : Ctx) (p k off d : Nat) (w : IntWidth) :=
  c.add (.load w (c.addr p off) d (c.readOnly p k) (c.dep p || c.dep d) (c.info p off))

def transfer (c : Ctx) (write : Bool) (p k : Nat) (rs : List Nat) : Option Ctx := do
  let .ptr ty .. ← c.ft.valTy p | none
  let ws ← match ty with
    | .bits (.int w) _ => some [w]
    | .pack _ _ reps => some (List.replicate reps.length IntWidth.u64)
    | _ => none
  guard (ws.length == rs.length)
  return (rs.zip ws).zipIdx.foldl (fun t ((r,w),i) =>
    if write then t.add (.store w (c.addr p (8*i)) (c.reg r) (c.info p (8*i)))
    else t.load p k (8*i) r w) c

def moves (c : Ctx) (xs ds : List Nat) :=
  (xs.zip ds).foldl (fun t (x,d) => t.add (.movReg (c.reg x) d)) c

def split (c : Ctx) (tmp i n post : Nat) :=
  (c.add (.alu .sub .u64 n i tmp)).add (.aluImm .sub .u64 1 tmp post)

def offset (c : Ctx) (u : Cursor) (p idx stride d : Nat) : Ctx × Cursor :=
  let i := c.reg idx
  if let some v := c.literal i then (c.add (.leaAddr (c.addr p (stride*v.toNat)) d),u)
  else
    let (x,s) := match c.facts.get i with
      | some (.aluImm .mul .u64 (.ofNat k) r _) => (r,k*stride)
      | some (.alu .mul .u64 a b _) => match c.literal b,c.literal a with
        | some k,_ => (a,k.toNat*stride)
        | _,some k => (b,k.toNat*stride)
        | _,_ => (i,stride)
      | _ => (i,stride)
    if [1,2,4,8].contains s then (c.add (.leaAddr (.sib (c.reg p) x s 0) d),u)
    else ((c.add (.aluImm .mul .u64 (.ofNat stride) i u.tmp)).add
      (.alu .add .u64 (c.reg p) u.tmp d),{ u with tmp := u.tmp+1 })

def step (c : Ctx) (u : Cursor) (i : Instr) : Option (Ctx × Cursor) := do
  let v := { u with tmp := u.tmp+1 }
  match i with
  | .pure op xs d => return (← c.pureStep d op xs,u)
  | .effect (.ioEmit r _) => return (c.add (.ioEmit (c.reg r)),u)
  | .effect .. | .ghost (.promoteAtomic ..) | .ghost (.demoteAtomic ..) => none
  | .ghost (.castPosVal d _ r _) | .ghost (.castMem _ d r ..)
  | .ghost (.uncastMem d r _) | .ghost (.deposit d _ r ..) =>
    return (if c.runtime d then c.add (.movReg (c.reg r) d) else c,u)
  | .ghost _ => return (c,u)
  | .mem m => match m with
    | .load p _ k _ _ ds _ | .take p _ k _ _ _ ds _ => return (← c.transfer false p k ds,u)
    | .store p _ k _ _ xs | .put p _ k _ _ _ xs _ => return (← c.transfer true p k xs,u)
    | .putTag tid a p .. =>
      let cl ← c.p.schema.lookup? tid
      let (off,w) ← match cl.disc with
        | .unit => return (c,u)
        | .nicheZero off => if a != 0 then return (c,u) else pure (off,IntWidth.u64)
        | .tag off w => pure (off,w)
      return ((c.add (.movImm (UInt64.ofNat a) u.tmp)).add
        (.store w (c.addr p off) u.tmp (c.info p off)),v)
    | .mkPack _ _ a _ _ tag ds _ xs .. =>
      let t := tag.toList.foldl (fun t d => t.add (.movImm (UInt64.ofNat a) d)) c
      return ((ds.drop xs.length).foldl (fun t d => t.add (.movImm 0 d)) (t.moves xs ds),u)
    | .openPack _ _ _ _ xs _ ds .. => return (c.moves xs ds,u)
    | .splitCut a b _ i n =>
      return ((c.identity i a).add (.alu .sub .u64 (c.reg n) (c.reg i) b),u)
    | .splitIdxPos a _ b _ _ i n =>
      return ((c.identity i a).split u.tmp (c.reg i) (c.reg n) b,v)
    | .lenJoin d x y => return (c.add (.alu .add .u64 (c.reg x) (c.reg y) d),u)
    | .lenBytes d s x => return (c.add (.aluImm .mul .u64 (.ofNat s) (c.reg x) d),u)
    | .oneLen d _ => return (c.add (.movImm 1 d),u)
    | .zeroLen d .. => return (c.add (.movImm 0 d),u)
    | .ptrSplit lo hi s p n _ => return (c.add (.movReg (c.reg p) lo)).offset u p n s hi
    | .ptrJoin d p _ | .mkClosure d _ _ p .. => return (c.add (.movReg (c.reg p) d),u)
    | .ptrField d _ tid a j p _ =>
      let f ← (← (← c.p.schema.lookup? tid).arms[a]?).fields[j]?
      return (c.add (.leaAddr (c.addr p f.off) d),u)
    | .pushStack .. => none  -- checked at the block boundary
    | .popStack .. =>
      guard (!c.frames.isEmpty)
      return ({ c.add (.stackFree (c.frames.size-1)) with frames := c.frames.pop },u)
    | .freeCell .. => none  -- consumes a live allocation at the boundary
    | .staticPtr p len _ _ id =>
      let st ← c.p.lookupStatic? id
      let size ← st.elemTy.byteSize? .w64 c.p.schema
      return ((c.add (.leaAddr (.ripStatic id 0) p)).add
        (.movImm (UInt64.ofNat (st.bytes.length / size)) len),u)
    | .mkFnPtr d fn _ => return (c.add (.fnAddr fn d),u)

def divide (c : Ctx) (n s d : Nat) :=
  c.add (if s ≥ 2^64 then .movImm 0 d else .divConst (UInt64.ofNat s) 0 0 false false (c.reg n) d)

-- The equality arm has no remainder. Its machine subtraction may
-- have been speculated in the common prefix. Keep the result out of
-- the arm's register domain and the equations available for fusion.
def clearAt {α} (k : Nat) : Nat → Table α → Table α
  | _, .nil => .nil
  | 0, .node _ l r => .node none l r
  | n+1, .node a l r =>
    if k.testBit n then .node a l (clearAt k n r) else .node a (clearAt k n l) r

def clear {α} (t : Table α) (j : Nat) := clearAt (j+1) (j+1).log2 t

def independent (j : Nat) : Table MSSAInstr → Table MSSAInstr
  | .nil => .nil
  | .node i l r => .node (i.filter fun op => !op.defs.contains j && !op.uses.contains j)
      (independent j l) (independent j r)

def forget (c : Ctx) (j : Nat) :=
  { c with ready := clear c.ready j, facts := independent j (clear c.facts j) }

def entry (c : Ctx) (u : Cursor) (q : NarrowCond) (i : Nat) (erased : Bool) :
    Option (Ctx × Cursor) := do
  if erased then
    match q with
    | .brAllocCell .. | .brSpawn .. => none
    | .brLtIdx .. | .brMatch .. | .brOpenPack .. | .brSwitch .. | .brUnconsLen .. | .brHasFeat .. => pure ()
    | _ => guard (i == 0)
  match q with
  | .brNz r d => return (if i == 0 then c.identity r d true else c,u)
  | .brLt r _ d | .brLe r _ d => return (if i == 0 then c.identity r d else c,u)
  | .brUnconsLen n _ _ _ d => return (if i == 1 then c.add (.aluImm .sub .u64 1 (c.reg n) d) else c,u)
  | .brTakeBytes n k _ _ d =>
    return (if i == 0 then c.add (.aluImm .sub .u64 (.ofNat k) (c.reg n) d) else c,u)
  | .brDivLen n s d => return (if i == 0 then c.divide n s d else c,u)
  | .brPoolCastPod t p n d dl =>
    if i != 0 then return (c,u)
    return ((c.add (.movReg (c.reg p) d)).divide n (← t.byteSize? .w64 c.p.schema) dl,u)
  | .brAllocCell n _ _ _ _ _ len ptr .. =>
    return (if i == 0 then (c.bind [ptr]).add (.movReg (c.reg n) len) else c,u)
  | .brOpenPack _ _ _ _ xs _ ss => return (c.moves xs (← ss[i]?).valDsts,u)
  | .brMatch tid p _ _ (.pool ss) =>
    let arm ← (← c.p.schema.lookup? tid).arms[i]?
    return (((← ss[i]?).zip arm.fields).foldl
      (fun t ((d,_),f) => t.add (.leaAddr (c.addr p f.off) d)) c,u)
  | .brLtIdx a b n _ _ pre _ post rem =>
    if !erased then return (if i == 1 then c.forget rem else c,u)
    let (lo,hi) := if i == 2 then (c.reg b,c.reg a) else (c.reg a,c.reg b)
    let t := (c.add (.movReg lo pre)).split u.tmp lo (c.reg n) post
    if i == 1 then return (t,{ u with tmp := u.tmp+1 })
    return (t.split (u.tmp+1) lo hi rem,{ u with tmp := u.tmp+2 })
  | .brSpawn .. => none
  | _ => return (c,u)

-- A layout hint alone does not exhibit a dominating witness. For
-- elimination of a test demand a checked allocation equation. Pool
-- pointers have no cell alignment witness.
def aligned (c : Ctx) (p a : Nat) :=
  a == 1 || ((c.aligns.lookup p).any (· % a == 0) &&
    match c.facts.get (c.reg p) with
    | some (.stackAlloc _ _ n _) => n % a == 0
    | _ => false)

def test (c : Ctx) (u : Cursor) (q : NarrowCond) (last : Nat) :
    Option (Ctx × Cursor × MachCond) := do
  let k := u.tmp
  let v := { u with tmp := k+1 }
  match q with
  | .brSwitch x n => return (c,u,.switch (c.reg x) n)
  | .brNz x _ => return (c,u,.testNz (c.reg x))
  | .brLt x y _ => return (c,u,.cmpReg .lt (c.reg x) (c.reg y))
  | .brLe x y _ => return (c,u,.cmpReg .le (c.reg x) (c.reg y))
  | .brUnconsLen n .. => return (c,u,.cmpImm .eq (c.reg n) 0)
  | .brTakeBytes n s .. => return (c,u,.atLeast (c.reg n) s)
  | .brDivLen n s _ => return (c,u,.divisible (c.reg n) s)
  | .brAligned x a _ => return (c,u,if c.aligned x a then .always else .aligned (c.reg x) a)
  | .brPoolCastPod t p n .. =>
    let a ← t.align? .w64 c.p.schema
    let s ← t.byteSize? .w64 c.p.schema
    let ok := s == 1 || (c.literal (c.reg n)).any (·.toNat % s == 0)
    return (c,u,if a == 1 then (if ok then .always else .divisible (c.reg n) s)
      else if ok then .aligned (c.reg p) a else .pod (c.reg p) (c.reg n) a s)
  | .brAllocCell .. => none  -- the result is scoped to the success arm
  | .brAdj x n y _ =>
    return (c.add (.alu .add .u64 (c.reg x) (c.reg n) k),v,.cmpReg .eq k (c.reg y))
  | .brLtIdx a b n _ _ pre _ post rem =>
    let x := c.reg a
    let y := c.reg b
    let t := ((c.add (.alu .lt .u64 x y k)).add (.select .u64 k x y pre)).add (.select .u64 k y x (k+1))
    return ((t.split (k+2) pre (c.reg n) post).split (k+3) pre (k+1) rem,
      { u with tmp := k+4 },.compare3 x y)
  | .brHasFeat f _ => return (c.add (.hasFeat f k),v,.hasFeat f k)
  | .brMatch tid p _ cap _ =>
    match (← c.p.schema.lookup? tid).disc with
    | .unit => return (c,u,.always)
    | .tag off w => return (c.load p cap off k w,v,.switch k last)
    | .nicheZero off => return (c.load p cap off k .u64,v,.cmpImm .eq k 0)
  | .brOpenPack pid _ _ tag xs .. =>
    match (← c.p.packs.lookup? pid).disc with
    | .unit => return (c,u,.always)
    | .tag => return (c,u,.switch (c.reg (← tag)) last)
    | .nicheZero j | .nicheNull j => return (c,u,.cmpImm .eq (c.reg (← xs[j]?)) 0)
  | .brSpawn .. => none

def mask (c : Ctx) (r : Nat) (w : IntWidth) (q : MachCond) : Bool := Id.run do
  let some (.alu .and v a b _) := c.facts.get r | return false
  let (x,m) ← match q with
    | .testMask x m => pure (x,m)
    | .testBit x k => if k < 64 then pure (x,2^k) else return false
    | _ => return false
  let eq := fun y => (c.literal y).any fun n => n.toNat % 2^w.bitWidth == m
  return v == w && ((x == a && eq b) || (x == b && eq a))

/-- The returned bit permutes *target* children only. A switch on a
comparison puts false first, whereas testNz puts true first. -/
def permutation (c : Ctx) (expected actual : MachCond) : Option Bool := do
  guard (c.available actual.uses)
  if actual == expected then return false
  let (r,swap) ← match expected with
    | .testNz x => pure (x,false)
    | .switch x 1 => pure (x,true)
    | .cmpImm .eq x 0 w false => guard (c.mask x w actual); return false
    | _ => none
  let fact ← c.facts.get r
  let [d] := fact.defs | none
  if c.boolean r && actual == (if swap then MachCond.switch d 1 else .testNz d) then return false
  let .alu op w a b _ := fact | none
  guard (MachCond.isComparison op)
  match actual with
  | .cmpReg q x y v neg =>
    guard (op == q && w == v && a == x && b == y)
    return swap != neg
  | .cmpImm q x n v neg =>
    guard (op == q && w == v && c.immediate op a b x n)
    return swap != neg
  | _ =>
    guard (op == .eq && ((c.literal b == some 0 && c.mask a w actual) ||
      (c.literal a == some 0 && c.mask b w actual)))
    return swap

def callOK (c : Ctx) (k : CallTarget) (xs : List Nat) (target : MCallTarget)
    (args : List Nat) (abi : CallABI) : Bool := Option.isSome do
  let (cc,hidden,sig) ← match k with
    | .direct id => do
      let f ← c.p.lookupFunc? id
      pure (f.cc,[],Verify.signature f)
    | .indirect r => do
      let .fnPtr i ← c.ft.valTy r | none
      pure (CallConv.fast,[],← c.p.sigs.lookup? i)
    | .closure r => do
      let .closure _ i .. ← c.ft.valTy r | none
      pure (CallConv.fast,[r],← c.p.sigs.lookup? i)
    | .extern _ => none
  let ps := hidden.map (fun _ => VClass.gpr) ++ classes sig.paramVals
  guard (target == k && args == hidden ++ c.live xs && c.available (RegAlloc.targetRegs k ++ args)
    && abi == callABI .x86_64 cc ps (classes sig.retVals))

def certified (c : Ctx) : Option Nat := do
  guard (!c.plan.isEmpty)
  let path := c.path.reverse
  let (_,_,i) ← c.plan.find? fun (f,p,_) => f == c.fid && p == path
  return i
end Ctx

def atLoop (ps : MPorts) : MSSAExpr → Bool
  | .step _ n => atLoop ps n
  | .loop _ ds _ => ds == ps
  | _ => false

def Ctx.pushed (c : Ctx) (n a len ptr : Nat) : Ctx :=
  let alloc := MSSAInstr.stackAlloc c.frames.size n a ptr
  let t := { c.bind [ptr] with facts := c.facts.put ptr alloc, frames := c.frames.push ptr }
  t.add (.movImm (UInt64.ofNat n) len)

mutual
def checkExpr (c : Ctx) (u : Cursor) (e : Expr) (me : MSSAExpr) : Option Cursor := do
  match e with
  | .step i n =>
    if let .mem (.pushStack size a _ _ _ _ len ptr ..) := i then
      let (t,.step alloc rest) ← c.flush me | none
      guard (alloc == .stackAlloc t.frames.size size a ptr && (t.ready.get ptr).isNone && !t.dep ptr)
      return ← checkExpr (t.pushed size a len ptr).child u n rest
    -- Releasing a cell observes pointer identity as well as address
    -- bits. Validate the register in the lifetime that owns the cell.
    if let .mem (.freeCell ptr ..) := i then
      let (t,.step release rest) ← c.flush me | none
      guard (release == .freeCell (t.reg ptr) && t.available [t.reg ptr])
      return ← checkExpr t.child u n rest
    let (t,v) ← c.step u i
    checkExpr t.child v n me
  | .branch q es =>
    if let some i := c.certified then
      checkArms c { u with used := u.used+1 } q 0 es [me] (some i)
    else
      -- Consume the placement choice at this boundary. Only the test can
      -- read the result unconditionally. The pointer is bound by entry.
      if let .brAllocCell n a minA _ _ _ _ ptr .. := q then
        let (t,.step alloc (.branch pred arms)) ← c.flush me | none
        let ins := MSSAInstr.allocCell (t.reg n) (t.reg a) minA ptr
        guard (alloc == ins && t.available ins.uses && (t.ready.get ptr).isNone &&
          pred == .testNz ptr)
        return ← checkArms t u q 0 es arms none
      let (t,v,cond) ← c.test u q (es.length-1)
      let (t,.branch actual arms) ← t.flush me | none
      let swap ← t.permutation cond actual
      guard (!swap || es.length == 2)
      checkArms t v q 0 es (if swap then arms.reverse else arms) none
  | .loop xs _ _ ps _ _ b =>
    let ds := ports ps
    if atLoop ds me then
      let (t,.loop ys zs n) ← c.flush me | none
      guard (t.live xs == ys && t.available ys && ds == zs)
      checkExpr { (t.bind (zs.map Prod.fst)).child with loopFrames := some t.frames } u b n
    else
      -- A contLoop referring to the removed binder must fail, even inside a join.
      let t := c.moves (xs.filter c.runtime) (ds.map Prod.fst)
      checkExpr { t.child with loopFrames := none } u b me
  | .jp j ps _ _ b n =>
    let (t,.jp k ds a z) ← c.flush me | none
    guard (j == k && ports ps == ds)
    -- Both machines restore the defining loop on a jump. Check the body
    -- in that lexical context, extending only the continuation with j.
    let v ← checkExpr (t.bind (ds.map Prod.fst)).child u b a
    checkExpr { t.child 1 with joinFrames := t.joinFrames.put j t.frames } v n z
  | .call k xs _ ds _ _ _ n =>
    let (t,.call h ys rs abi z) ← c.flush me | none
    guard (t.callOK k xs h ys abi && t.live ds == rs)
    checkExpr (t.bind rs).child u n z
  | _ =>
    let (t,z) ← c.flush me
    guard (show Bool from match e,z with
      | .jmp j xs ..,.jmp k ys =>
        t.joinFrames.get j == some t.frames && j == k && t.live xs == ys && t.available ys
      | .contLoop xs ..,.contLoop ys =>
        t.loopFrames == some t.frames && t.live xs == ys && t.available ys
      | .tailCall k xs ..,.tailCall h ys a => t.frames.isEmpty && t.callOK k xs h ys a
      | .ret xs ..,.ret ys a => t.frames.isEmpty && t.abi == a && t.live xs == ys && t.available ys
      | .exit x _,.exit y => t.reg x == y && t.available [y]
      | .trap _,.trap => true
      | _,_ => false)
    return u

def checkArms (c : Ctx) (u : Cursor) (q : NarrowCond) (i : Nat) :
    List Expr → List MSSAExpr → Option Nat → Option Cursor
  | [], [], none => some u
  | e::es, m::ms, live => do
    if live.any (· != i) then return ← checkArms c u q (i+1) es (m::ms) live
    let (t,v) ← c.entry u q i live.isSome
    let z ← checkExpr (t.child i) v e m
    if live.isSome then return z
    checkArms c z q (i+1) es ms none
  | _,_,_ => none
end

def scalar : ValTy PoolRef → Bool
  | .bits (.vec _) | .bits (.float _) | .mmioPtr _ | .threadId _ => false
  | _ => true

def checkFunc (env : Verify.Env) (plan : CertLivePlan) (f : Func) (m : MSSAFunc) : Bool :=
  Option.isSome do
    let ft ← RawFuncTypes.build env f
    let ps := ports f.paramVals
    let abi := callABI .x86_64 f.cc (ps.map Prod.snd) (classes f.retVals)
    let deps := (List.range ft.vs.size).filter fun r => (ft.valTy r).any ValTy.isDep
    guard (f.id == m.id && f.cc == m.cc && f.numVals == m.numVals && m.params == ps &&
      abi == m.abi && deps == m.depRegs && ft.vs.all scalar && f.retVals.all scalar)
    let types : FuncTypes := ⟨ft.vs,ft.cs⟩
    -- Cell-use analysis constrains metadata only. Every load must still
    -- be matched at its original memory state, even for an immutable cell.
    let immutable := (ISel.CellUses.scan types {} f.body).immutableCells types
    let aligns := (RichFacts.funcFacts env f types).alignFacts
    let sites := plan.filter (·.1 == f.id)
    let c : Ctx := { p := env.toProg, ft, abi, fid := f.id, plan := sites, aligns, immutable }
    let z ← checkExpr (c.bind (ps.map Prod.fst)) ⟨f.numVals,0⟩ f.body m.body
    let cs := ft.vs.map fun t => if t.isZeroSlot then none else some VClass.gpr
    guard (z.used == sites.length && m.classes == cs ++ Array.replicate (z.tmp-f.numVals) (some .gpr))
end ValMach

def checkMach (p : Prog) (m : MSSAProg) (plan : List (FuncId × BranchPath × Nat) := []) : Bool :=
  m.arch == .x86_64 && p.wordWidth == .w64 && !p.usesThreads && !p.usesAtomics &&
  !p.hasExtern && p.externs.isEmpty && m.externs.isEmpty && m.statics == p.statics &&
  m.main == p.main && m.deadArms.isEmpty && p.funcs.length == m.funcs.length &&
  (Verify.index p).any fun env =>
    plan.all (fun s => (env.functions.get s.1).isSome) &&
    (Verify.Table.make (m.funcs.map fun g => (g.id,g))).any fun targets =>
      p.funcs.all fun f => (targets.get f.id).any (ValMach.checkFunc env plan f)

namespace ValMach.Tests

private def selected (p : Prog) (plan : CertLivePlan := []) : Option MSSAProg := do
  return eraseProg (scheduleProg (← (selectProg .x86_64 p [] plan).toOption) false)

private def divProg (d : UInt64) (rem signed : Bool) : Prog :=
  let f : Func := {
    id := 0, paramVals := [], paramCaps := [], retVals := [.bits (.int .u64)], retCaps := []
    numVals := 4, numCaps := 1, numPacks := 0
    body := .step (.pure (.const .u64 0x8000000000000000) [] 0) <|
      .step (.pure (.const .u64 d) [] 1) <|
      .branch (.brNz 1 2) [.step (.pure (.divNz rem signed) [0,2] 3) (.ret [3] [] {}),
                            .ret [1] [] {}] }
  { schema := [], packs := [], sigs := [], statics := [], externs := [], funcs := [f], main := 0 }

#guard ([1,2,3,5,6,7,9,10,11,16,100,1000,0x7fffffffffffffff,0x8000000000000000,
    0x8000000000000001,-3,-7,-1] : List UInt64).all fun d =>
  [false,true].all fun s => [false,true].all fun r =>
    let p := divProg d r s
    match ISel.constantDiv .w64 d r s 0 3 with
    | .divConst n m k .. => validDivConst n m k s && (selected p).any (checkMach p · [])
    | _ => false
#guard !validDivConst 0 0 0 false && !validDivConst 1 0 (-1) true

-- The continuation pops colour 1 before jumping. A second free of 1 in
-- the join body gets stuck, whereas the source pops the remaining frame.
private def crossJoin : Prog :=
  let f : Func := {
    id := 0, paramVals := [], paramCaps := [], retVals := [.bits (.int .u64)], retCaps := []
    numVals := 7, numCaps := 12, numPacks := 0
    body := .step (.pure (.const .u64 42) [] 0) <|
      .step (.mem (.pushStack 7 8 0 0 1 1 1 2 3 0 1 2 3)) <|
      .step (.mem (.pushStack 32 32 1 2 3 2 4 5 6 1 4 5 6)) <|
      .jp 0 [] [(7,.stackTop 1 1), (8,.stackFrame 0 (.var 0) (.var 1) 0 8 8 0 1),
          (9,.mem Verify.byte 0 (.var 0) (.var 1) .uninit)] {}
        (.step (.mem (.popStack 2 7 8 9 10)) (.ret [0] [] {}))
        (.step (.mem (.popStack 5 4 5 6 11)) (.jmp 0 [] [11,2,3] {})) }
  { schema := [], packs := [], sigs := [], statics := [], externs := [], funcs := [f], main := 0 }

private def crossJoinMach : MSSAProg :=
  let abi := callABI .x86_64 .fast [] [.gpr]
  let body := MSSAExpr.step (.movImm 42 0) <|
    .step (.stackAlloc 0 7 8 2) <| .step (.stackAlloc 1 32 32 5) <|
    .jp 0 [] (.step (.stackFree 1) (.ret [0] abi)) (.step (.stackFree 1) (.jmp 0 []))
  let f : MSSAFunc := {
    id := 0, cc := .fast, abi, params := [], numVals := 7, depRegs := [], body
    classes := #[some .gpr,some .gpr,some .gpr,none,some .gpr,some .gpr,none]
    spilledExpr := body, roRemat := [] }
  { arch := .x86_64, funcs := [f], statics := [], externs := [], main := 0 }

#guard (verifyProg crossJoin).isOk && !checkMach crossJoin crossJoinMach

mutual
def edit (f : MSSAInstr → Option MSSAInstr) : MSSAExpr → MSSAExpr
  | .step i n => let t := edit f n; ((f i).map (.step · t)).getD t
  | .loop xs ps b => .loop xs ps (edit f b)
  | .branch q es => .branch q (editArms f es)
  | e => e
private def editArms (f : MSSAInstr → Option MSSAInstr) : List MSSAExpr → List MSSAExpr
  | [] => []
  | e::es => edit f e :: editArms f es
end

private def rejects (p : Prog) (change : MSSAExpr → MSSAExpr) : Bool :=
  (selected p).any fun m => checkMach p m &&
    !checkMach p { m with funcs := m.funcs.map fun g => { g with body := change g.body } }

#guard rejects (divProg 7 true true) (edit fun
  | .divConst d m k r s x z => some (.divConst d (m+1) k r s x z)
  | i => some i)

end ValMach.Tests
end LambekBackend
