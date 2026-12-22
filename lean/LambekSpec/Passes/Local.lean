import LambekSpec.Passes.Renumber
import LambekSpec.SoundnessMemPack

/-! Local propagation uses lexical scope. Only integer literals and their pure
images enter the table. The backward traversal accounts for all reads of the
surviving code, including reads in join bodies and zero-slot operands. -/
namespace LambekSpec.Passes

abbrev Constants := Verify.Table (IntWidth × UInt64)

def foldCandidate (ww : WordWidth) (k : Constants) : PureOp → List VReg → Option (IntWidth × UInt64)
  | .const w v, [] => some (w,w.trunc64 v)
  | .toWord, [a] => do
    let x := (← k.get a).2
    if x.toNat < ww.maxAddr then some (ww.intWidth,x) else none
  | .unop u, [a] => do return (u.resultWidth ww,evalUnOp ww u (← k.get a).2)
  | .alu op, [a,b] => do
    let (w,x) ← k.get a
    let (_,y) ← k.get b
    return (w,evalAluOp op w x y)
  | .select w, [c,a,b] => do
    let (_,cond) ← k.get c
    let (_,x) ← k.get a
    let (_,y) ← k.get b
    return (w,evalSelect w cond x y)
  | _, _ => none

def foldValue (ww : WordWidth) (k : Constants) (op : PureOp) (args : List VReg) :
    Option (IntWidth × UInt64) := do
  let (w,v) ← foldCandidate ww k op args
  guard (ww.admitsInt w)
  return (w,v)

theorem foldValue_inv {ww k op args w v} (h : foldValue ww k op args = some (w,v)) :
    foldCandidate ww k op args = some (w,v) ∧ ww.admitsInt w = true := by
  obtain ⟨⟨a,b⟩,get,rest⟩ := option_bind_some h
  obtain ⟨_,check,eq⟩ := option_bind_some rest
  cases eq
  refine ⟨get,?_⟩
  cases e : ww.admitsInt w <;> first | rfl | (rw [e] at check; cases check)

/-- Only witness-free alternatives. The second operand of brLt and brLe
has type len, which cannot be the result of an integer literal. -/
def selected (k : Constants) : NarrowCond → Option Nat
  | .brSwitch r n => do return min (← k.get r).2.toNat n
  | .brNz r _ => do
    guard ((← k.get r).2.toNat == 0)
    return 1
  | _ => none

mutual
def pureProp (ww : WordWidth) (k : Constants) : Expr → Expr
  | .step (.pure op args d) next =>
    match foldValue ww k op args with
    | some (w,v) =>
      .step (.pure (.const w v) [] d) (pureProp ww (k.put d (w,v)) next)
    | none => .step (.pure op args d) (pureProp ww k next)
  | .step i next => .step i (pureProp ww k next)
  | .branch c es =>
    let arms := pureArms ww k es
    match selected k c >>= fun i => listGet arms i with
    | some e => e
    | none => .branch c arms
  | .call t vs cs ds ts σ q e => .call t vs cs ds ts σ q (pureProp ww k e)
  | .threadJoin r c vs cs q e => .threadJoin r c vs cs q (pureProp ww k e)
  | .jp j vs cs q b e => .jp j vs cs q (pureProp ww k b) (pureProp ww k e)
  | .loop vs cs w ds ts q e => .loop vs cs w ds ts q (pureProp ww k e)
  | e => e
def pureArms (ww : WordWidth) (k : Constants) : List Expr → List Expr
  | [] => []
  | e::es => pureProp ww k e :: pureArms ww k es
end

abbrev Registers := Verify.Table Unit

def mark (s : Registers) (rs : List VReg) : Registers :=
  rs.foldl (fun t r => t.put r ()) s

def targetReads : CallTarget → List VReg
  | .indirect r | .closure r => [r]
  | _ => []

/-- A pure result can still inherit a dynamic dependency from a load. Use
positive evidence of dependency-free origins and retain address observations. -/
def removable (clean : Registers) (op : PureOp) (args : List VReg) : Bool :=
  match op with
  | .ptrAddr | .ptrEq => false
  | _ => args.all fun r => (clean.get r).isSome

mutual
def deadPureDCE (clean live : Registers) : Expr → Expr × Registers
  | .step (.pure op args d) next =>
    let safe := removable clean op args
    let (e,s) := deadPureDCE (if safe then clean.put d () else clean) live next
    if safe && (s.get d).isNone then (e,s)
    else (.step (.pure op args d) e, mark s args)
  | .step i next =>
    let (e,s) := deadPureDCE clean live next
    (.step i e,mark s (Ports.instr i).reads)
  | .call t vs cs ds ts σ q next =>
    let (e,s) := deadPureDCE clean live next
    (.call t vs cs ds ts σ q e,mark (mark s vs) (targetReads t))
  | .threadJoin r c vs cs q next =>
    let (e,s) := deadPureDCE clean live next
    (.threadJoin r c vs cs q e,s.put r ())
  | .jp j vs cs q body next =>
    let (b,s) := deadPureDCE clean live body
    let (e,s) := deadPureDCE clean s next
    (.jp j vs cs q b e,s)
  | .loop vs cs w ds ts q body =>
    let (b,s) := deadPureDCE clean live body
    (.loop vs cs w ds ts q b,mark s vs)
  | .branch c es =>
    let (arms,s) := deadArms clean live es
    (.branch c arms,mark s (Ports.narrow c).reads)
  | .jmp j rs cs w => (.jmp j rs cs w,mark live rs)
  | .contLoop rs cs w => (.contLoop rs cs w,mark live rs)
  | .tailCall k rs cs σ w => (.tailCall k rs cs σ w,mark (mark live rs) (targetReads k))
  | .ret rs cs w => (.ret rs cs w,mark live rs)
  | .exit r c => (.exit r c,live.put r ())
  | .trap c => (.trap c,live)
def deadArms (clean live : Registers) : List Expr → List Expr × Registers
  | [] => ([],live)
  | e::es =>
    let (b,s) := deadPureDCE clean live e
    let (bs,s) := deadArms clean s es
    (b::bs,s)
end

def localPass (ww : WordWidth) (f : Func) : Func :=
  {f with body := (deadPureDCE .nil .nil (pureProp ww .nil f.body)).1}

/-- The constant environment also certifies absence of a dynamic dependency. -/
def ConstantsAgree (k : Constants) (ft : FuncTypes) (t : ThreadState) : Prop :=
  ∀ r w v, k.get r = some (w,v) →
    ft.valTy r = some (.bits (.int w)) ∧ t.regs.find? r = some (.word v) ∧ t.deps.get r = .empty

private theorem alu_trunc (op : AluOp) (w : IntWidth) (x y : UInt64) :
    w.trunc64 (evalAluOp op w x y) = evalAluOp op w x y := by
  have trunc (n : Nat) : w.trunc64 (UInt64.ofNat (n % 256 ^ w.byteWidth)) =
      UInt64.ofNat (n % 256 ^ w.byteWidth) := by
    have lt := Nat.mod_lt n (show 0 < 256 ^ w.byteWidth by cases w <;> decide)
    have le : 256 ^ w.byteWidth ≤ 2 ^ 64 := by cases w <;> decide
    rw [IntWidth.trunc64,uint64_toNat_ofNat_lt (Nat.lt_of_lt_of_le lt le),Nat.mod_eq_of_lt lt]
  unfold evalAluOp
  exact trunc _

private theorem readWord {t : ThreadState} {r v} (h : t.regs.find? r = some (.word v)) :
    t.word r = some v := by
  rw [ThreadState.word,h]
  rfl

theorem foldValue_sound {ww : WordWidth} {k : Constants} {ft : FuncTypes} {t : ThreadState}
    (ok : ConstantsAgree k ft t) {op args w v} (h : foldValue ww k op args = some (w,v))
    (heap : RawHeap) :
    Conc.evalPure ww ft heap t args op = some (.word v) ∧
    w.trunc64 v = v ∧ t.deps.joinDeps args = .empty := by
  have h := (foldValue_inv h).1
  unfold foldCandidate at h
  split at h
  · cases h
    exact ⟨rfl,evalUnOp_trunc_idempotent ww _ _,rfl⟩
  · obtain ⟨⟨a,x⟩,get,out⟩ := option_bind_some h
    dsimp only at out
    split at out <;> try contradiction
    rename_i bound
    cases out
    obtain ⟨_,reg,dep⟩ := ok _ _ _ get
    refine ⟨?_,WordWidth.trunc64_word bound,?_⟩
    · rw [Conc.evalPure,readWord reg]; rfl
    · rw [RegDep.joinDeps,dep,View.empty_join]; rfl
  · obtain ⟨⟨a,x⟩,get,out⟩ := option_bind_some h
    cases out
    obtain ⟨_,reg,dep⟩ := ok _ _ _ get
    refine ⟨?_,evalUnOp_truncated ww _ _,?_⟩
    · rw [Conc.evalPure,readWord reg]; rfl
    · rw [RegDep.joinDeps,dep,View.empty_join]; rfl
  · obtain ⟨⟨a,x⟩,ga,h⟩ := option_bind_some h
    obtain ⟨⟨b,y⟩,gb,out⟩ := option_bind_some h
    cases out
    obtain ⟨ty,ra,da⟩ := ok _ _ _ ga
    obtain ⟨_,rb,db⟩ := ok _ _ _ gb
    refine ⟨?_,alu_trunc _ _ _ _,?_⟩
    · rw [Conc.evalPure,ty,Option.bind_eq_bind,Option.bind_some]
      dsimp only
      rw [readWord ra,Option.bind_eq_bind,Option.bind_some,readWord rb]; rfl
    · rw [RegDep.joinDeps,da,View.empty_join,RegDep.joinDeps,db,View.empty_join]; rfl
  · obtain ⟨⟨_,_⟩,gc,h⟩ := option_bind_some h
    obtain ⟨⟨_,_⟩,ga,h⟩ := option_bind_some h
    obtain ⟨⟨_,_⟩,gb,out⟩ := option_bind_some h
    cases out
    obtain ⟨_,rc,dc⟩ := ok _ _ _ gc
    obtain ⟨_,ra,da⟩ := ok _ _ _ ga
    obtain ⟨_,rb,db⟩ := ok _ _ _ gb
    refine ⟨?_,evalUnOp_trunc_idempotent ww _ _,?_⟩
    · rw [Conc.evalPure,readWord rc,readWord ra,readWord rb]; rfl
    · rw [RegDep.joinDeps,dc,View.empty_join,RegDep.joinDeps,da,View.empty_join,
        RegDep.joinDeps,db,View.empty_join]; rfl
  · cases h

theorem selected_sound {k : Constants} {ft : FuncTypes} {t : ThreadState}
    (ok : ConstantsAgree k ft t) {cond i} (h : selected k cond = some i)
    (p : Prog) (c : SchedChoice) (s : ConcState) :
    Conc.narrow p ft c s t cond = some (i,s,t,.branch i) := by
  unfold selected at h
  split at h
  · obtain ⟨⟨w,v⟩,get,out⟩ := option_bind_some h
    cases out
    obtain ⟨_,reg,_⟩ := ok _ _ _ get
    rw [Conc.narrow,ThreadState.nat,readWord reg]; rfl
  · obtain ⟨⟨w,v⟩,get,h⟩ := option_bind_some h
    obtain ⟨_,g,out⟩ := option_bind_some h
    cases out
    obtain ⟨ty,reg,_⟩ := ok _ _ _ get
    have zero : (v.toNat == 0) = true := by
      cases z : (v.toNat == 0)
      · change guard ((v.toNat == 0) = true) = _ at g
        rw [z] at g
        cases g
      · rfl
    rw [Conc.narrow,ThreadState.nat,readWord reg,Option.map_some,Option.bind_eq_bind,
      Option.bind_some,ty,Option.bind_eq_bind,Option.bind_some]
    dsimp only
    rw [SoundnessMemPack.moveOne _ reg,Nat.eq_of_beq_eq_true zero]
    rfl
  · cases h

/- A successful brLt binds an index. Unlike 'selected', this decision
must be consumed where the success edge can still introduce that wire.
Facts are lexical in the original dense SSA names. -/
namespace BitRange

-- Bit inclusion is essential here. Numerical upper bounds alone do not
-- compose through OR (for instance 1 ≤ 2 but 1 ||| 2 > 2 ||| 2).
def Covers (m x : Nat) := ∀ i, x.testBit i = true → m.testBit i = true

theorem Covers.le {m x} (h : Covers m x) : x ≤ m := Nat.le_of_testBit h

theorem Covers.inter {a b x y} (ha : Covers a x) (hb : Covers b y) :
    Covers (a &&& b) (x &&& y) := by
  intro i h
  rw [Nat.testBit_and, Bool.and_eq_true] at h ⊢
  exact ⟨ha i h.1,hb i h.2⟩

theorem Covers.union {a b x y} (ha : Covers a x) (hb : Covers b y) :
    Covers (a ||| b) (x ||| y) := by
  intro i h
  rw [Nat.testBit_or, Bool.or_eq_true] at h ⊢
  exact h.imp (ha i) (hb i)

theorem Covers.shr {a x} (ha : Covers a x) (k : Nat) : Covers (a >>> k) (x >>> k) := by
  intro i h
  rw [Nat.testBit_shiftRight] at h ⊢
  exact ha _ h

theorem Covers.shl {a x} (ha : Covers a x) (k : Nat) : Covers (a <<< k) (x <<< k) := by
  intro i h
  rw [Nat.testBit_shiftLeft, Bool.and_eq_true] at h ⊢
  exact ⟨h.1, ha _ h.2⟩

theorem shl_le {x u m k : Nat} (hx : x ≤ u) (hu : u ≤ m >>> k) :
    x <<< k ≤ u <<< k ∧ u <<< k ≤ m := by
  rw [Nat.shiftRight_eq_div_pow, Nat.le_div_iff_mul_le (Nat.two_pow_pos k)] at hu
  rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq]
  exact ⟨Nat.mul_le_mul_right _ hx, hu⟩

theorem mul_bounds {l x u m k : Nat} (hl : l ≤ x) (hx : x ≤ u)
    (hk : 0 < k) (hu : u ≤ m / k) :
    l * k ≤ x * k ∧ x * k ≤ u * k ∧ u * k ≤ m :=
  ⟨Nat.mul_le_mul_right _ hl, Nat.mul_le_mul_right _ hx, (Nat.le_div_iff_mul_le hk).mp hu⟩

theorem sum_le {a b x y} (ha : x ≤ a) (hb : y ≤ b) (modulus : Nat) :
    (x + y) % modulus ≤ a + b := Nat.le_trans (Nat.mod_le ..) (Nat.add_le_add ha hb)

inductive Fact where
  | literal (v : Nat)
  | mask (m : Nat)
  | bound (n : Nat)
  | compare (op : AluOp) (x y : VReg)
  | copy (r : VReg)
  | subConst (base : VReg) (k : Nat)

structure Facts where
  defs : Verify.Table Fact := .nil
  lower : Verify.Table Nat := .nil
  upper : Verify.Table Nat := .nil
  -- A row under hi records lo + k ≤ hi. Keep the strongest such k.
  gaps : Verify.Table (List (VReg × Nat)) := .nil
  highs : List VReg := []
  switches : Verify.Table Nat := .nil

def Facts.root (s : Facts) (x : VReg) :=
  match s.defs.get x with
  | some (.copy r) => r
  | _ => x

def Facts.mask (s : Facts) (x : VReg) (w : IntWidth) :=
  match s.defs.get x with
  | some (.literal m) | some (.mask m) => m
  | _ => w.mask.toNat

private def Facts.directMax (s : Facts) (x : VReg) :=
  let u := (s.upper.get x).getD IntWidth.u64.mask.toNat
  match s.defs.get x with
  | some (.literal n) | some (.mask n) | some (.bound n) => min n u
  | _ => u

-- Offsets are normalized at definition time. Each subtraction was
-- checked against the lower endpoint before it entered this domain.
def Facts.offset? (s : Facts) (x : VReg) : Option (VReg × Nat) :=
  match s.defs.get x with
  | some (.subConst a k) => some (a,k)
  | _ => none

def Facts.maxVal (s : Facts) (x : VReg) :=
  match s.offset? x with
  | some (a,k) => min (s.directMax x) (s.directMax a - k)
  | none => s.directMax x

def Facts.minVal (s : Facts) (x : VReg) :=
  match s.defs.get x with
  | some (.literal n) => n
  | _ => (s.lower.get x).getD 0

private def Facts.directGap? (s : Facts) (hi lo : VReg) :=
  if hi == lo then some 0 else (s.gaps.get hi).bind (·.lookup lo)

-- Translation by a common non-wrapping offset preserves the gap.
def Facts.gap? (s : Facts) (hi lo : VReg) : Option Nat :=
  s.directGap? hi lo <|> do
    let (a,k) ← s.offset? hi
    let (b,n) ← s.offset? lo
    guard (k == n)
    s.directGap? a b

def Facts.atLeast (s : Facts) (r m : Nat) : Facts :=
  if m ≤ s.minVal r || m ≥ 2^64 then s else {s with lower := s.lower.put r m}

-- Numerical refinement must preserve the defining mask, comparison or offset.
def Facts.atMost (s : Facts) (r m : Nat) : Facts :=
  if s.maxVal r ≤ m then s else {s with upper := s.upper.put r m}

theorem gap_upper {x y k u : Nat} (h : x + k ≤ y) (hu : y ≤ u) : x ≤ u - k :=
  Nat.le_sub_of_add_le (Nat.le_trans h hu)

def Facts.gap (s : Facts) (hi lo k : Nat) : Facts :=
  let u := s.maxVal hi
  let s := if u < IntWidth.u64.mask.toNat then s.atMost lo (u-k) else s
  let s := s.atLeast hi (s.minVal lo + k)
  if (s.gap? hi lo).any (k ≤ ·) then s else
  let row := (s.gaps.get hi).getD []
  {s with gaps := s.gaps.put hi ((lo,k)::row)
          highs := if row.isEmpty then hi::s.highs else s.highs}

def Facts.order (s : Facts) (hi lo k : Nat) : Facts :=
  let t := s.gap hi lo k
  -- Strengthening the low endpoint also raises every known high endpoint.
  let t := if t.minVal hi == s.minVal hi then t else s.highs.foldl (fun u r =>
    match s.directGap? r hi with
    | some n => u.atLeast r (t.minVal hi + n)
    | none => u) t
  -- Dually, push a tightened upper endpoint down its incoming gaps.
  let t := if t.maxVal lo == s.maxVal lo then t else
    ((s.gaps.get lo).getD []).foldl (fun u (r,n) => u.atMost r (t.maxVal lo - n)) t
  match s.defs.get hi with
  | some (.subConst a n) => t.gap a lo (k+n)
  | _ => t

def Facts.define (s : Facts) (r : VReg) (f : Fact) := {s with defs := s.defs.put r f}

private def Facts.subConst (s : Facts) (d a : VReg) (k : Nat) : Facts :=
  let (base,n) := (s.offset? a).getD (a,0)
  let t := (s.gap a d k).atLeast d (s.minVal a - k)
  if s.minVal a == s.maxVal a then t.define d (.literal (s.minVal a - k))
  else t.define d (.subConst base (n+k))

-- A split and a non-wrapping machine subtraction have the same residual.
private def Facts.difference (s : Facts) (d a b : VReg) : Facts :=
  let lo := s.minVal b
  let hi := s.maxVal b
  let t := if lo == hi then s.subConst d a lo else s.gap a d lo
  t.atLeast d (max ((s.gap? a b).getD 0) (s.minVal a - hi))

-- Both inclusions into a non-wrapping sum preserve lower gaps.
private def Facts.sum (s : Facts) (d x y : VReg) : Facts :=
  let extend := fun (t : Facts) a b =>
    ((s.gaps.get a).getD []).foldl (fun u (r,k) => u.gap d r (k+s.minVal b))
      (t.gap d a (s.minVal b))
  let t := extend (extend s x y) y x
  if s.maxVal x == 0 then t.define d (.copy y)
  else if s.maxVal y == 0 then t.define d (.copy x)
  else if s.minVal x == s.maxVal x && s.minVal y == s.maxVal y then
    t.define d (.literal (s.minVal x + s.minVal y))
  else t

private def Facts.mulConst (s : Facts) (w : IntWidth) (x : VReg) (k : Nat) : Option Fact := do
  if k == 0 then return .literal 0
  let u := s.maxVal x
  if u == 0 then return .literal 0
  guard (s.minVal x ≤ u && u ≤ w.mask.toNat / k)
  return .bound (u * k)

def Facts.alu (s : Facts) (w : IntWidth) (op : AluOp) (x y : VReg) : Option Fact := do
  let a := s.root x
  let b := s.root y
  match op with
  | .and => return .mask (s.mask a w &&& s.mask b w)
  | .or => return .mask (s.mask a w ||| s.mask b w)
  | .shr =>
    let .literal k ← s.defs.get b | none
    return .mask (s.mask a w >>> (k % w.bitWidth))
  | .shl =>
    let .literal k ← s.defs.get b | none
    let sh := k % w.bitWidth
    let u := s.maxVal a
    -- Check before shifting so the analysis itself stays word-sized.
    -- A numerical endpoint need not cover every bit of its interval.
    guard (u ≤ w.mask.toNat >>> sh)
    if s.mask a w == u then return .mask (u <<< sh)
    else return .bound (u <<< sh)
  | .mul =>
    match s.defs.get a, s.defs.get b with
    | _, some (.literal k) => s.mulConst w a k
    | some (.literal k), _ => s.mulConst w b k
    | _, _ => none
  | .add =>
    let u := s.maxVal a
    let v := s.maxVal b
    guard (u < w.mask.toNat && v ≤ w.mask.toNat - u)
    return .bound (u + v)
  | .eq | .lt | .le => return .compare op a b
  | _ => none

def Facts.observe (s : Facts) (w : IntWidth) (op : PureOp) (xs : List VReg) (d : VReg) : Facts :=
  let fact := match op,xs with
    | .const k n,[] => some (Fact.literal (k.trunc64 n).toNat)
    | .toWord,[x] => some (.copy (s.root x))
    | .unop (.trunc _),[x] =>
      -- A Boolean survives every nonempty truncation.
      match s.defs.get (s.root x) with
      | some (.compare op a b) => some (.compare op a b)
      | _ => none
    | .alu k,[x,y] => s.alu w k x y
    | _,_ => none
  let t := fact.elim s (s.define d)
  match op,xs with
  | .alu .sub,[x,y] =>
    let a := s.root x
    let b := s.root y
    if (s.gap? a b).isSome || s.maxVal b ≤ s.minVal a then t.difference d a b else t
  | .alu .add,[x,y] =>
    if fact matches some (.bound _) then t.sum d (s.root x) (s.root y) else t
  | .alu .mul,[x,y] =>
    if fact matches some (.bound _) then
      t.atLeast d (s.minVal (s.root x) * s.minVal (s.root y))
    else t
  | _,_ => t

-- A verified length is an interval in one cell. Its byte extent and
-- the sum of adjacent intervals are representable without wrapping.
def Facts.memory (s : Facts) : MemOp → Facts
  | .oneLen d _ => s.define d (.literal 1)
  | .zeroLen d .. => s.define d (.literal 0)
  | .splitCut lo hi _ cut len =>
    let x := s.root cut
    let n := s.root len
    (s.define lo (.copy x)).difference hi n x
  | .lenBytes d stride n =>
    let n := s.root n
    let m := s.minVal n * stride
    if m < 2^64 && s.minVal n == s.maxVal n then s.define d (.literal m)
    else s.atLeast d m
  | .lenJoin d i j => s.sum d (s.root i) (s.root j)
  | _ => s

def Facts.step (s : Facts) (width : VReg → IntWidth) : Instr → Facts
  | .pure op args d => s.observe (width (args.headD d)) op args d
  | .mem m => s.memory m
  | _ => s

def Facts.assume (s : Facts) (op : AluOp) (x y : VReg) (taken : Bool) : Facts :=
  match op,taken with
  | .lt,true => s.order y x 1
  | .lt,false => s.order x y 0
  | .le,true => s.order y x 0
  | .le,false => s.order x y 1
  | .eq,true => (s.order x y 0).order y x 0
  | _,_ => s

def Facts.arm (s : Facts) (c : NarrowCond) (i : Nat) : Facts :=
  match c with
  | .brLt x y d | .brLe x y d =>
    let op := if c matches .brLt .. then AluOp.lt else .le
    let t := s.assume op (s.root x) (s.root y) (i == 0)
    if i == 0 then t.define d (.copy (s.root x)) else t
  | .brTakeBytes n k _ _ tail =>
    let r := s.root n
    if i == 0 then (s.atLeast r k).subConst tail r k
    else s
  | .brSwitch r 1 | .brNz r _ =>
    let switch := c matches .brSwitch ..
    let t := if switch then {s with switches := s.switches.put r i} else s
    match s.defs.get (s.root r) with
    | some (.compare op x y) => t.assume op x y (if switch then i == 1 else i == 0)
    | _ => t
  | _ => s

def Facts.inBounds (s : Facts) (x n : VReg) : Bool :=
  decide (s.maxVal (s.root x) < s.minVal (s.root n))

def Facts.inBoundsLt (s : Facts) (x n : VReg) :=
  s.inBounds x n || (s.gap? (s.root n) (s.root x)).any (0 < ·)

def Facts.inBoundsLe (s : Facts) (x n : VReg) :=
  decide (s.maxVal (s.root x) ≤ s.minVal (s.root n)) || (s.gap? (s.root n) (s.root x)).isSome

def Facts.hasBytes (s : Facts) (n k : Nat) := decide (k ≤ s.minVal (s.root n))

def Facts.selectedArm (s : Facts) : NarrowCond → Option Nat
  | .brSwitch r 1 =>
    s.switches.get r <|> match s.defs.get (s.root r) with
      | some (.compare .le x y) => if s.inBoundsLe x y then some 1 else none
      | some (.compare .lt x y) => if s.inBoundsLt x y then some 1 else none
      | _ => none
  | .brLt x n _ => if s.inBoundsLt x n then some 0 else none
  | .brLe x n _ => if s.inBoundsLe x n then some 0 else none
  | .brTakeBytes n k .. => if s.hasBytes n k then some 0 else none
  | _ => none

-- An edge carries the interval hull and both polarities of difference
-- constraints. A peer names an argument position, not a local SSA value.
structure Input where
  wire : Option VReg
  lower : Nat
  upper : Nat
  bounds : List (VReg × Nat)
  lowers : List (VReg × Nat)
  offset : Option (VReg × Nat)
  peers : List (Nat × Nat) := []

def Facts.input (s : Facts) (v : VReg) : Input :=
  let r := s.root v
  { wire := some v, lower := s.minVal r, upper := s.maxVal r
    bounds := s.highs.filterMap fun hi => (s.gap? hi r).map (hi,·)
    lowers := (s.gaps.get r).getD [], offset := s.offset? r }

private def meetGaps (row : List (Nat × Nat)) (get : Nat → Option Nat) :=
  row.filterMap fun (r,k) => (get r).map fun n => (r,min k n)

def Input.meet (i : Input) (s : Facts) (v : VReg) (vs : List VReg := []) : Input :=
  let r := s.root v
  { wire := i.wire.filter (· == v), lower := min i.lower (s.minVal r)
    upper := max i.upper (s.maxVal r)
    bounds := meetGaps i.bounds (s.gap? · r)
    lowers := meetGaps i.lowers (s.gap? r)
    offset := i.offset.filter (fun o => s.offset? r == some o)
    peers := meetGaps i.peers fun j => vs[j]?.bind fun x => s.gap? r (s.root x) }

def meetInputs (s : Facts) (acc : Option (List Input)) (vs : List VReg) :=
  match acc with
  | none => vs.map s.input
  | some ins => ins.zipWith (fun i v => Input.meet i s v vs) vs

-- In preorder-dense SSA every free wire of a continuation precedes
-- the parameter block. Discard local names before entering the body.
def Facts.bindInputs (s : Facts) (ps : ValPorts) (ins : List Input) : Facts :=
  let first := (ps.head?.map Prod.fst).getD 0
  let pairs := ps.zip ins
  let t := pairs.foldl (fun u ((d,_),i) =>
    let u := u.atLeast d i.lower
    match i.offset with
    | some (r,k) => if r < first then (u.define d (.subConst r k)).atMost d i.upper else u.define d (.bound i.upper)
    | none => if i.upper < IntWidth.u64.mask.toNat then u.define d (.bound i.upper) else u) s
  pairs.foldl (fun u ((d,_),i) =>
    let u := i.bounds.foldl (fun t (r,k) => if r < first then t.gap r d k else t) u
    let u := i.lowers.foldl (fun t (r,k) => if r < first then t.gap d r k else t) u
    i.peers.foldl (fun t (j,k) =>
      match ps[j]? with
      | some (r,_) => t.gap d r k
      | none => t) u) t

-- Collect jumps in lexical scope. Visiting the continuation first lets
-- the scan cross nested joins without recursively rescanning each suffix.
private structure Edges where
  joins : List (JoinId × Option (List Input)) := []
  feedback : Option (List Input) := none

private def recordJump (s : Facts) (j : JoinId) (vs : List VReg) :
    List (JoinId × Option (List Input)) → List (JoinId × Option (List Input))
  | [] => []
  | (k,ins)::js =>
    if j == k then (k,some (meetInputs s ins vs))::js else (k,ins)::recordJump s j vs js

mutual
private def meetEdges (width : VReg → IntWidth) (s : Facts) (acc : Edges) : Expr → Edges
  | .step i e => meetEdges width (s.step width i) acc e
  | .call _ _ _ _ _ _ _ e | .threadJoin _ _ _ _ _ e => meetEdges width s acc e
  | .jp k ps _ _ b e =>
    let t := meetEdges width s {acc with joins := (k,none)::acc.joins} e
    let ins := t.joins.head?.bind Prod.snd
    let t := {t with joins := t.joins.drop 1}
    match ins with
    | none => t
    | some xs => meetEdges width (s.bindInputs ps xs) t b
  | .loop _ _ _ _ _ _ e =>
    if acc.joins.isEmpty then acc else
    let t := meetEdges width s {acc with feedback := none} e
    {t with feedback := acc.feedback}
  | .branch c es =>
    -- Every address is congruent to zero modulo one. Ignore that
    -- impossible edge in the meet, leaving alignment lowering intact.
    let live := if c matches .brAligned _ 1 _ then some 0 else s.selectedArm c
    meetArms width s acc c live 0 es
  | .contLoop vs .. =>
    {acc with feedback := acc.feedback.map fun ins => meetInputs s (some ins) vs}
  | .jmp k vs .. => {acc with joins := recordJump s k vs acc.joins}
  | _ => acc
private def meetArms (width : VReg → IntWidth) (s : Facts) (acc : Edges)
    (c : NarrowCond) (live : Option Nat) (i : Nat) : List Expr → Edges
  | [] => acc
  | e::es =>
    let t := if live.any (· != i) then acc else meetEdges width (s.arm c i) acc e
    meetArms width s t c live (i+1) es
end

-- Reindex relations between evolving arguments along the feedback tuple.
-- The first scan is unconditional. A second scan can assume the remaining
-- candidate gaps only if all of them are preserved simultaneously.
private def Facts.loopInputs (s : Facts) (vs : List VReg) :=
  vs.map fun v =>
    let r := s.root v
    let i := s.input v
    if i.lowers.isEmpty then i else
    let peers := vs.zipIdx.filterMap fun (x,j) =>
      let lo := s.root x
      if lo == r then none else (s.gap? r lo).map (j,·)
    {i with peers}

private def Input.hypotheses (i : Input) (vs : List VReg) : Input :=
  { i with lower := 0, upper := IntWidth.u64.mask.toNat, offset := none
           lowers := i.lowers.filter fun (r,_) => !vs.contains r
           bounds := i.bounds.filter fun (r,_) => !vs.contains r }

private def Input.preserved (i result : Input) :=
  let entails := fun (a b : List (Nat × Nat)) =>
    a.all fun (r,k) => (b.lookup r).any (k ≤ ·)
  entails i.lowers result.lowers && entails i.bounds result.bounds && entails i.peers result.peers

def Facts.loop (s : Facts) (width : VReg → IntWidth) (vs : List VReg) (ps : ValPorts)
    (b : Expr) : Facts × List Bool :=
  let entry := s.loopInputs vs
  let scan := fun t => (meetEdges width t {feedback := some entry} b).feedback.getD []
  let base := scan s
  let hyps := entry.map (·.hypotheses vs)
  let valid := fun xs => List.length xs == hyps.length && (hyps.zip xs).all fun (i,r) => i.preserved r
  let ins := if valid base then base else
    let step := scan ((s.bindInputs ps base).bindInputs ps hyps)
    if valid step then step else base
  let t := s.bindInputs ps ins
  let fixed := (ps.zip ins).map fun ((_,ty),i) => i.wire.isSome && !ty.isDep
  ((ps.zip (ins.zip fixed)).foldl (fun u ((d,_),i,ok) =>
    if ok then u.define d (.copy (s.root (i.wire.getD d))) else u) t,fixed)

def Facts.join (s : Facts) (width : VReg → IntWidth) (j : JoinId) (ps : ValPorts) (e : Expr) :=
  if ps.isEmpty then s else
  let t := meetEdges width s {joins := [(j,none)]} e
  s.bindInputs ps ((t.joins.lookup j).join.getD [])

theorem meet_upper {x a b : Nat} (h : x ≤ a ∨ x ≤ b) : x ≤ max a b := by omega

theorem translate_gap {lo hi c g : Nat} (safe : c ≤ lo) (h : lo + g ≤ hi) :
    lo - c + g ≤ hi - c := by omega

theorem subConst_chain (x a b : Nat) : x - a - b = x - (a+b) := by omega

theorem subConst_gap {x a k n : Nat} (safe : k ≤ a) (bound : x + n ≤ a - k) :
    x + (n + k) ≤ a := by omega

theorem splitCut_gap {x a k : Nat} (gap : x + k ≤ a) : k ≤ a - x := by omega

theorem sub_gap {a b k : Nat} (safe : b ≤ a) (lo : k ≤ b) : a - b + k ≤ a := by omega

theorem join_gap {x a b k n : Nat} (gap : x + k ≤ a) (lo : n ≤ b) :
    x + (k + n) ≤ a + b := by omega

theorem meet_gap {x a k n : Nat} (h : x + k ≤ a ∨ x + n ≤ a) :
    x + min k n ≤ a := by omega

-- The lexical interpreter supplies the interval and difference
-- hypotheses. These lemmas justify the three successful-arm decisions.
def GapHolds (s : Facts) (x n : VReg) (a b : Nat) : Prop :=
  ∀ k, s.gap? (s.root n) (s.root x) = some k → a + k ≤ b

theorem inBoundsLt_sound {s : Facts} {x n : VReg} {a b : Nat}
    (hi : a ≤ s.maxVal (s.root x)) (lo : s.minVal (s.root n) ≤ b)
    (gap : GapHolds s x n a b) (h : s.inBoundsLt x n = true) : a < b := by
  rcases Bool.or_eq_true_iff.mp h with h | h
  · exact Nat.lt_of_le_of_lt hi (Nat.lt_of_lt_of_le (of_decide_eq_true h) lo)
  cases eq : s.gap? (s.root n) (s.root x) with
  | none => simp [eq] at h
  | some k =>
    have := gap k eq
    simp [eq] at h
    omega

theorem inBoundsLe_sound {s : Facts} {x n : VReg} {a b : Nat}
    (hi : a ≤ s.maxVal (s.root x)) (lo : s.minVal (s.root n) ≤ b)
    (gap : GapHolds s x n a b) (h : s.inBoundsLe x n = true) : a ≤ b := by
  rcases Bool.or_eq_true_iff.mp h with h | h
  · exact Nat.le_trans hi (Nat.le_trans (of_decide_eq_true h) lo)
  cases eq : s.gap? (s.root n) (s.root x) with
  | none => simp [eq] at h
  | some k => exact Nat.le_trans (Nat.le_add_right a k) (gap k eq)

theorem hasBytes_sound {s : Facts} {n k b : Nat} (lo : s.minVal (s.root n) ≤ b)
    (h : s.hasBytes n k = true) : k ≤ b := Nat.le_trans (of_decide_eq_true h) lo

theorem inBounds_sound {s : Facts} {x n : VReg} {a b : UInt64}
    (hi : a.toNat ≤ s.maxVal (s.root x)) (lo : s.minVal (s.root n) ≤ b.toNat)
    (h : s.inBounds x n = true) {t : ThreadState}
    (rx : t.regs.find? x = some (.word a)) (rn : t.regs.find? n = some (.word b))
    (p : Prog) (ft : FuncTypes) (c : SchedChoice) (st : ConcState) (d : VReg) :
    Conc.narrow p ft c st t (.brLt x n d) =
      some (0,st,SoundnessMemPack.attach t d (.word a) (t.deps.get x) (t.deps.get_le x),.branch 0) := by
  have lt := Nat.lt_of_le_of_lt hi (Nat.lt_of_lt_of_le (of_decide_eq_true h) lo)
  rw [Conc.narrow,ThreadState.nat,readWord rx,ThreadState.nat,readWord rn,
    SoundnessMemPack.moveOne _ rx]
  simp [lt]

end BitRange
end LambekSpec.Passes
