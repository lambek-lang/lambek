import LambekProof.ArithVC
import LambekProof.CallWP
import LambekProof.DeadBranch

namespace LambekProof
open LambekSpec RawMachine

namespace VCGen

/-! A cell has a physical extent and a readable prefix. The latter is a
lower bound, so a write at the frontier can advance it by one. -/

private theorem takeLeft {α} (xs ys : List α) {i : Nat} (le : i ≤ xs.length) :
    (xs ++ ys).take i = xs.take i := by
  induction i generalizing xs with
  | zero => rfl
  | succ i ih =>
    cases xs with
    | nil => exact False.elim (Nat.not_succ_le_zero _ le)
    | cons x xs => exact congrArg (x :: ·) (ih xs (Nat.le_of_succ_le_succ le))

private theorem patchOther (bs : List (Option UInt8)) (xs : List UInt8)
    {i j : Nat} (ne : i ≠ j) (fits : j * xs.length + xs.length ≤ bs.length) :
    ((RawHeap.patch bs (j * xs.length) xs).drop (i * xs.length)).take xs.length =
      (bs.drop (i * xs.length)).take xs.length := by
  have pre := List.length_take_of_le (l := bs)
    (Nat.le_trans (Nat.le_add_right _ _) fits)
  unfold RawHeap.patch
  rcases Nat.lt_or_gt_of_ne ne with lt | gt
  · have le := Nat.mul_le_mul_right xs.length lt
    rw [Nat.succ_mul] at le
    rw [List.take_drop, takeLeft _ _ (by rw [pre]; exact le), List.take_take,
      Nat.min_eq_left le,List.take_drop]
  · have le := Nat.mul_le_mul_right xs.length gt
    rw [Nat.succ_mul] at le
    rw [← List.append_assoc]
    have len : (bs.take (j * xs.length) ++ xs.map some).length = j * xs.length + xs.length := by
      rw [List.length_append,pre,List.length_map]
    generalize h : i * xs.length = n
    rw [h] at le
    rw [← Nat.add_sub_of_le le,← List.drop_drop, List.drop_left' len, List.drop_drop,
      Nat.add_sub_of_le le]

structure Cell (w : IntWidth) (h : RawHeap) (l : Loc) (buf : AbsBuf) (n : Nat) : Prop where
  block : ∃ b, h.getBlock l = some b ∧ b.alive = true ∧ b.isStatic = false ∧
    b.isStack = false ∧ b.size = buf.len * w.byteWidth ∧ b.bytes.length = b.size
  bound : n ≤ buf.len
  read : ∀ i < n, ∃ bs, h.readBytes l (i * w.byteWidth) w.byteWidth = some bs ∧
    bs.length = w.byteWidth ∧ decodeBytesNat bs = buf.get i

namespace Cell
variable {w : IntWidth} {h g : RawHeap} {l n : Nat} {b : AbsBuf}

theorem frame (cell : Cell w h l b n) (keep : Preserves (· = l) h g) :
    Cell w g l b n := by
  obtain ⟨blk,get,rest⟩ := cell.block
  refine ⟨⟨blk,keep.block rfl get,rest⟩,cell.bound,?_⟩
  intro i lt
  obtain ⟨bs,rd,ok⟩ := cell.read i lt
  exact ⟨bs,keep.readBytes rfl rd,ok⟩

theorem fresh {addr : Nat} (a : h.allocBlock ww addr (b.len * w.byteWidth) align false = some (l,g)) :
    Cell w g l b 0 :=
  ⟨⟨_,(RawHeap.alloc_fresh a).2.2.2,rfl,rfl,rfl,rfl,List.length_replicate⟩,
    Nat.zero_le _,fun _ lt => False.elim (Nat.not_lt_zero _ lt)⟩

theorem write (cell : Cell w h l b n) (x : UInt64) {i k : Nat} (lt : i < b.len)
    (next : k ≤ b.len) (cover : ∀ j < k, j ≠ i → j < n) :
    ∃ g, h.writeBytes l (i * w.byteWidth) (encodeWidth w x) = some g ∧
      Cell w g l (b.set i (x.toNat % (256 ^ w.byteWidth))) k := by
  obtain ⟨blk,get,alive,dyn,stack,size,len⟩ := cell.block
  let xs := encodeWidth w x
  have width : xs.length = w.byteWidth := encodeWidth_length w x
  have fits : i * w.byteWidth + xs.length ≤ blk.size := by
    rw [width,size,← Nat.succ_mul]
    exact Nat.mul_le_mul_right _ lt
  let changed := {blk with bytes := RawHeap.patch blk.bytes (i * w.byteWidth) xs}
  let out := {h with blocks := RawHeap.replace changed h.blocks}
  have hw : h.writeBytes l (i * w.byteWidth) xs = some out := by
    rw [RawHeap.writeBytes,get]
    dsimp only
    rw [ite_eq_left ⟨alive,dyn,fits,len⟩]
  have atOut : out.getBlock l = some changed :=
    RawHeap.find_replace get changed (RawHeap.loc_of_find (a := blk) get)
  have length : changed.bytes.length = blk.size := by
    have le : i * w.byteWidth ≤ blk.bytes.length :=
      Nat.le_trans (Nat.le_add_right _ _) (len.symm ▸ fits)
    dsimp only [changed,RawHeap.patch]
    rw [List.length_append,List.length_append,List.length_take_of_le le,List.length_map,
      List.length_drop,len,← Nat.add_assoc,Nat.add_sub_of_le fits]
  refine ⟨out,hw,⟨changed,atOut,alive,dyn,stack,size,length⟩,next,?_⟩
  intro j hj
  by_cases same : j = i
  · subst j
    have rd := RawHeap.readBytes_writeBytes hw
    rw [width] at rd
    exact ⟨xs,rd,width,by rw [AbsBuf.get_set_same]; exact decodeBytesNat_encodeBytesNat ..⟩
  · obtain ⟨bs,rd,sz,dec⟩ := cell.read j (cover j hj same)
    refine ⟨bs,?_,sz,by rw [AbsBuf.get_set_ne _ _ same]; exact dec⟩
    have fits' : j * w.byteWidth + w.byteWidth ≤ blk.size := by
      rw [size,← Nat.succ_mul]
      exact Nat.mul_le_mul_right _ (Nat.lt_of_lt_of_le hj next)
    rw [RawHeap.readBytes,get] at rd
    dsimp only at rd
    rw [ite_eq_left ⟨alive,fits',len⟩] at rd
    rw [RawHeap.readBytes,atOut]
    dsimp only [changed]
    rw [ite_eq_left ⟨alive,fits',length⟩]
    have eq := patchOther blk.bytes xs same (by rw [len,width]; rw [width] at fits; exact fits)
    rw [width] at eq
    exact (congrArg RawHeap.collect eq).trans rd

end Cell

/-! Simultaneous substitution through bounded quantifiers. The algebra is
indexed by the current binder context. Its semantic law is pointwise, so
it works for functional buffers without extensional equality. -/
structure Algebra (α : Type) where
  val : α → Nat → AExpr
  len : α → Nat → AExpr
  read : α → Nat → AExpr → AExpr
  name : α → Nat → Nat
  push : α → Nat → α

namespace Algebra
variable {α : Type} (a : Algebra α)
mutual
def term (s : α) : AExpr → AExpr
  | .var n => a.val s n
  | .const n => .const n
  | .add x y => .add (term s x) (term s y)
  | .sub x y => .sub (term s x) (term s y)
  | .mul x y => .mul (term s x) (term s y)
  | .divConst x k => .divConst (term s x) k
  | .modConst x k => .modConst (term s x) k
  | .u32Trunc x => .u32Trunc (term s x)
  | .u64Trunc x => .u64Trunc (term s x)
  | .ite p x y => .ite (pred s p) (term s x) (term s y)
  | .bufLen n => a.len s n
  | .bufGet n x => a.read s n (term s x)
def pred (s : α) : APred → APred
  | .tt => .tt
  | .ff => .ff
  | .lt x y => .lt (term s x) (term s y)
  | .le x y => .le (term s x) (term s y)
  | .eq x y => .eq (term s x) (term s y)
  | .ne x y => .ne (term s x) (term s y)
  | .and p q => .and (pred s p) (pred s q)
  | .or p q => .or (pred s p) (pred s q)
  | .not p => .not (pred s p)
  | .imp p q => .imp (pred s p) (pred s q)
  | .allRange n x p => .allRange (a.name s n) (term s x) (pred (a.push s n) p)
end

structure Law (R : α → AbsEnv → AbsEnv → Prop) : Prop where
  val : ∀ {s e f}, R s e f → ∀ n, (a.val s n).eval e = f.vals n
  len : ∀ {s e f}, R s e f → ∀ n, (a.len s n).eval e = (f.bufs n).len
  read : ∀ {s e f}, R s e f → ∀ n i, (a.read s n i).eval e = (f.bufs n).get (i.eval e)
  push : ∀ {s e f}, R s e f → ∀ n x, R (a.push s n) (e.bind (a.name s n) x) (f.bind n x)

variable {a} {R : α → AbsEnv → AbsEnv → Prop} (law : a.Law R)
include law
mutual
theorem term_eq (x : AExpr) {s e f} (h : R s e f) :
    (a.term s x).eval e = x.eval f := by
  cases x with
  | var n => exact law.val h n
  | const => rfl
  | bufLen n => exact law.len h n
  | bufGet n i => rw [term,law.read h,term_eq i h]; rfl
  | add x y | sub x y | mul x y =>
    rw [term,AExpr.eval,term_eq x h,term_eq y h]; rfl
  | modConst x _ | divConst x _ | u32Trunc x | u64Trunc x =>
    rw [term,AExpr.eval,term_eq x h]; rfl
  | ite p x y =>
    rw [term,AExpr.eval_ite,AExpr.eval_ite,term_eq x h,term_eq y h]
    split
    · rename_i yes
      exact (ite_eq_left ((pred_eq p h).mp yes)).symm
    · rename_i no
      exact (ite_eq_right (fun v => no ((pred_eq p h).mpr v))).symm
theorem pred_eq (p : APred) {s e f} (h : R s e f) :
    (a.pred s p).eval e ↔ p.eval f := by
  cases p with
  | tt | ff => exact Iff.rfl
  | lt x y => change ((a.term s x).eval e < (a.term s y).eval e) ↔ _; rw [term_eq x h,term_eq y h]; exact Iff.rfl
  | le x y => change ((a.term s x).eval e ≤ (a.term s y).eval e) ↔ _; rw [term_eq x h,term_eq y h]; exact Iff.rfl
  | eq x y => change ((a.term s x).eval e = (a.term s y).eval e) ↔ _; rw [term_eq x h,term_eq y h]; exact Iff.rfl
  | ne x y => change ((a.term s x).eval e ≠ (a.term s y).eval e) ↔ _; rw [term_eq x h,term_eq y h]; exact Iff.rfl
  | and p q => exact and_congr (pred_eq p h) (pred_eq q h)
  | or p q => exact or_congr (pred_eq p h) (pred_eq q h)
  | not p => exact not_congr (pred_eq p h)
  | imp p q => exact imp_congr (pred_eq p h) (pred_eq q h)
  | allRange n x p =>
    rw [pred,APred.eval_allRange,APred.eval_allRange,term_eq x h]
    exact forall_congr' fun i => forall_congr' fun _ => pred_eq p (law.push h n i)
end
end Algebra

mutual
def need : AExpr → Nat
  | .var n => n+1
  | .const _ | .bufLen _ => 0
  | .add x y | .sub x y | .mul x y => max (need x) (need y)
  | .divConst x _ | .modConst x _ | .u32Trunc x | .u64Trunc x | .bufGet _ x => need x
  | .ite p x y => max (uses p) (max (need x) (need y))
def uses : APred → Nat
  | .tt | .ff => 0
  | .lt x y | .le x y | .eq x y | .ne x y => max (need x) (need y)
  | .and p q | .or p q | .imp p q => max (uses p) (uses q)
  | .not p => uses p
  | .allRange _ x p => max (need x) (uses p)
end

structure Agree (k : Nat) (e f : AbsEnv) : Prop where
  vals : ∀ i < k, e.vals i = f.vals i
  bufs : ∀ i, e.bufs i = f.bufs i

section
variable {k : Nat} {e f : AbsEnv}

theorem Agree.bind (h : Agree k e f) (n v : Nat) : Agree k (e.bind n v) (f.bind n v) := by
  refine ⟨fun i lt => ?_,h.bufs⟩
  dsimp only [AbsEnv.bind]
  rw [h.vals i lt]

theorem Agree.fresh (e : AbsEnv) (k v : Nat) : Agree k (e.bind k v) e :=
  ⟨fun _ lt => ite_eq_right (Nat.ne_of_lt lt),fun _ => rfl⟩

mutual
theorem stable (x : AExpr) {e f : AbsEnv} (h : Agree k e f) (le : need x ≤ k) :
    x.eval e = x.eval f := by
  cases x with
  | var n => exact h.vals n le
  | const => rfl
  | bufLen i => rw [AExpr.eval,h.bufs]; rfl
  | bufGet i j => rw [AExpr.eval,h.bufs,stable j h le]; rfl
  | modConst x _ | divConst x _ | u32Trunc x | u64Trunc x =>
    rw [AExpr.eval,stable x h le]; rfl
  | add x y | sub x y | mul x y =>
    rw [need,Nat.max_le] at le
    rw [AExpr.eval,stable x h le.1,stable y h le.2]; rfl
  | ite p x y =>
    rw [need,Nat.max_le,Nat.max_le] at le
    rw [AExpr.eval_ite,AExpr.eval_ite,stable x h le.2.1,stable y h le.2.2]
    split
    · rename_i yes
      exact (ite_eq_left ((stableP p h le.1).mp yes)).symm
    · rename_i no
      exact (ite_eq_right (fun v => no ((stableP p h le.1).mpr v))).symm
theorem stableP (p : APred) {e f : AbsEnv} (h : Agree k e f) (le : uses p ≤ k) :
    p.eval e ↔ p.eval f := by
  cases p <;> try rw [uses,Nat.max_le] at le
  case tt | ff => exact Iff.rfl
  case and p q => exact and_congr (stableP p h le.1) (stableP q h le.2)
  case or p q => exact or_congr (stableP p h le.1) (stableP q h le.2)
  case imp p q => exact imp_congr (stableP p h le.1) (stableP q h le.2)
  case not p => exact not_congr (stableP p h le)
  case allRange n x p =>
    rw [APred.eval_allRange,APred.eval_allRange,stable x h le.1]
    exact forall_congr' fun i => forall_congr' fun _ => stableP p (h.bind n i) le.2
  case lt x y => change (x.eval e < y.eval e) ↔ _; rw [stable x h le.1,stable y h le.2]; exact Iff.rfl
  case le x y => change (x.eval e ≤ y.eval e) ↔ _; rw [stable x h le.1,stable y h le.2]; exact Iff.rfl
  case eq x y => change (x.eval e = y.eval e) ↔ _; rw [stable x h le.1,stable y h le.2]; exact Iff.rfl
  case ne x y => change (x.eval e ≠ y.eval e) ↔ _; rw [stable x h le.1,stable y h le.2]; exact Iff.rfl
end

inductive View where
  | input (id : Nat)
  | zero (len : AExpr)
  | store (base : View) (index value : AExpr)

namespace View
def eval (e : AbsEnv) : View → AbsBuf
  | input i => e.bufs i
  | zero n => ⟨n.eval e,fun _ => 0⟩
  | store b i v => (b.eval e).set (i.eval e) (v.eval e)

def len : View → AExpr
  | input i => .bufLen i
  | zero n => n
  | store b .. => b.len

def read (x : AExpr) : View → AExpr
  | input i => .bufGet i x
  | zero _ => .const 0
  | store b i v => .ite (.eq x i) v (b.read x)

def bound : View → Nat
  | input _ => 0
  | zero n => need n
  | store b i v => max b.bound (max (need i) (need v))

theorem stable_eval (b : View) (h : Agree k e f) (le : b.bound ≤ k) : b.eval e = b.eval f := by
  induction b with
  | input i => exact h.bufs i
  | zero n => rw [eval,stable n h le]; rfl
  | store b i v ih =>
    rw [bound,Nat.max_le,Nat.max_le] at le
    rw [eval,ih le.1,stable i h le.2.1,stable v h le.2.2]; rfl

theorem len_eval (b : View) (e : AbsEnv) : b.len.eval e = (b.eval e).len := by
  induction b with
  | input | zero => rfl
  | store _ _ _ ih => exact ih

theorem read_eval (b : View) (x : AExpr) (e : AbsEnv) :
    (b.read x).eval e = (b.eval e).get (x.eval e) := by
  induction b with
  | input | zero => rfl
  | store _ _ _ ih => rw [read,AExpr.eval_ite,ih]; rfl
end View
end

variable {e : AbsEnv}


structure Sub where
  vals : Nat → AExpr
  bufs : Nat → View
  fresh : Nat

namespace Sub

def apply : Algebra Sub where
  val := vals
  len σ i := (σ.bufs i).len
  read σ i x := (σ.bufs i).read x
  name σ _ := σ.fresh
  push σ n := ⟨fun i => if i = n then .var σ.fresh else σ.vals i,σ.bufs,σ.fresh+1⟩

def eval (σ : Sub) (e : AbsEnv) : AbsEnv :=
  ⟨fun i => (σ.vals i).eval e,fun i => (σ.bufs i).eval e⟩

def Good (σ : Sub) := ∀ i, need (σ.vals i) ≤ σ.fresh ∧ (σ.bufs i).bound ≤ σ.fresh

def Rel (σ : Sub) (e f : AbsEnv) : Prop :=
  (∀ i, (σ.vals i).eval e = f.vals i) ∧ (∀ i, (σ.bufs i).eval e = f.bufs i) ∧ σ.Good

theorem law : apply.Law Rel := by
  constructor
  · exact fun h => h.1
  · intro s e f h i
    exact ((s.bufs i).len_eval e).trans (congrArg AbsBuf.len (h.2.1 i))
  · intro s e f h i x
    exact ((s.bufs i).read_eval x e).trans (congrArg (fun b => b.get (x.eval e)) (h.2.1 i))
  · intro s e f h n v
    have same := Agree.fresh e s.fresh v
    refine ⟨?_,?_,?_⟩
    · intro i
      dsimp only [apply,AbsEnv.bind]
      by_cases eq : i = n
      · rw [ite_eq_left eq,ite_eq_left eq]
        exact ite_eq_left rfl
      · rw [ite_eq_right eq,ite_eq_right eq]
        exact (stable _ same (h.2.2 i).1).trans (h.1 i)
    · intro i
      exact ((s.bufs i).stable_eval same (h.2.2 i).2).trans (h.2.1 i)
    · intro i
      refine ⟨?_,Nat.le_succ_of_le (h.2.2 i).2⟩
      dsimp only [apply]
      split
      · exact Nat.le_refl _
      · exact Nat.le_succ_of_le (h.2.2 i).1

def inst (σ : Sub) := apply.pred σ

theorem inst_eval {σ : Sub} (ok : σ.Good) (p : APred) (e : AbsEnv) :
    (σ.inst p).eval e ↔ p.eval (σ.eval e) :=
  Algebra.pred_eq law p (show Rel σ e (σ.eval e) from ⟨fun _ => rfl,fun _ => rfl,ok⟩)

end Sub

/-! Each symbolic scalar denotes a machine word. Pointer offsets count
elements at an explicit stride. Ghost slots are distinct from zero words. -/
inductive Val where
  | scalar (term : AExpr)
  | pointer (stride : Nat) (index : AExpr)
  | ghost

def Val.raw (e : AbsEnv) (l : Loc) : Val → RawVal
  | scalar x => num (x.eval e)
  | pointer d x => .ptr l (x.eval e * d)
  | ghost => .zeroSlot

abbrev File := List (VReg × Val)

namespace File

private theorem different {i j : Nat} (h : i ≠ j) : (i == j) = false := by
  cases eq : i == j with
  | false => rfl
  | true => exact False.elim (h (Nat.beq_eq.mp eq))

def putV (r : File) (i : Nat) (v : Val) : File := (i,v)::r

def get (r : File) (i : Nat) := r.lookup i

def scalar (r : File) (i : Nat) : Option AExpr := do
  let .scalar x ← get r i | none
  return x

def read (r : File) (i : Nat) : Option AExpr := (scalar r i).map .u64Trunc

def args (r : File) (is : List VReg) := is.mapM r.get

def assign (r : File) : List VReg → List Val → Option File
  | [], [] => some r
  | i::is, v::vs => assign (r.putV i v) is vs
  | _, _ => none

def Models (e : AbsEnv) (l : Loc) (r : File) (regs : RegEnv) : Prop :=
  ∀ ⦃i v⦄, r.get i = some v → regs.find? i = some (v.raw e l)

variable {l : Loc} {r r' : File} {regs : RegEnv} {s : RawState} {i : VReg} {x : AExpr}

theorem Models.putV (h : Models e l r regs) (i : Nat) (v : Val) :
    Models e l (r.putV i v) (regs.insert i (v.raw e l)) := by
  intro j u getV
  unfold File.putV get at getV
  by_cases same : j = i
  · subst j
    rw [List.lookup_cons,nat_beq_self] at getV
    cases getV
    exact SortedMap.find?_insert_same ..
  · rw [List.lookup_cons,show (j == i) = false from different same] at getV
    rw [SortedMap.find?_insert_ne _ _ same]
    exact h getV

theorem Models.scalar (h : Models e l r s.regs) (read : r.scalar i = some x) :
    word s i = some (UInt64.ofNat (x.eval e)) := by
  unfold File.scalar at read
  obtain ⟨v,g,ok⟩ := option_bind_some read
  cases v <;> try contradiction
  cases ok
  rw [word,h g]; rfl

theorem Models.word (h : Models e l r s.regs) (rd : r.read i = some x) :
    ∃ a, RawMachine.word s i = some a ∧ a.toNat = x.eval e := by
  unfold read at rd
  cases sc : r.scalar i <;> rw [sc] at rd <;> cases rd
  exact ⟨_,h.scalar sc,rfl⟩

theorem Models.ptr (h : Models e l r s.regs) (rd : r.get i = some (.pointer d x)) :
    RawMachine.ptr s i = some (l,x.eval e * d) := by
  rw [RawMachine.ptr,h rd]; rfl

theorem Models.values (h : Models e l r s.regs) (rd : r.args is = some xs) :
    RawMachine.values s is = some (xs.map (Val.raw e l)) := by
  unfold args at rd
  unfold RawMachine.values
  induction is generalizing xs with
  | nil => cases rd; rfl
  | cons i is ih =>
    rw [Verify.mapM_cons] at rd ⊢
    obtain ⟨_,g,rd⟩ := option_bind_some rd
    obtain ⟨_,rest,rd⟩ := option_bind_some rd
    cases rd
    rw [h g,ih rest]; rfl

theorem Models.assign (h : Models e l r regs) (go : r.assign is vs = some r') :
    ∃ regs', bindVals regs is (vs.map (Val.raw e l)) = some regs' ∧ Models e l r' regs' := by
  induction is generalizing vs r regs with
  | nil => cases vs <;> cases go; exact ⟨regs,rfl,h⟩
  | cons i is ih =>
    cases vs with
    | nil => contradiction
    | cons v vs => exact ih (h.putV i v) go

def expr (r : File) (i : Nat) : AExpr := (r.read i).getD (.const 0)

def bound : File → Nat
  | [] => 0
  | (_, .scalar x)::t | (_, .pointer _ x)::t => max (need x) (bound t)
  | _::t => bound t

theorem bounded (r : File) (i : Nat) : need (r.expr i) ≤ r.bound := by
  induction r with
  | nil => exact Nat.zero_le _
  | cons entry t ih =>
    obtain ⟨j,v⟩ := entry
    by_cases same : i = j
    · subst j
      unfold expr read scalar get
      rw [List.lookup_cons,nat_beq_self]
      cases v with
      | scalar => exact Nat.le_max_left _ _
      | pointer | ghost => exact Nat.zero_le _
    · unfold expr read scalar get
      rw [List.lookup_cons,show (i == j) = false from different same]
      cases v with
      | scalar | pointer => exact Nat.le_trans ih (Nat.le_max_right _ _)
      | ghost => exact ih
end File

abbrev VCs := Option (List ArithVC)
def Pass (o : VCs) : Prop := ∃ vcs, o = some vcs ∧ ArithVC.allHold vcs

def both (a b : VCs) : VCs := do return (← a) ++ (← b)

def Facts (e : AbsEnv) (ps : List APred) := ∀ p ∈ ps, p.eval e

def emit (ps : List APred) (goal : APred) (rest : VCs := some []) : VCs :=
  rest.map (⟨ps,goal⟩ :: ·)

theorem Pass.both {a b} (ok : Pass (both a b)) : Pass a ∧ Pass b := by
  obtain ⟨_,chk,h⟩ := ok
  unfold VCGen.both at chk
  obtain ⟨xs,g,chk⟩ := option_bind_some chk
  obtain ⟨ys,k,chk⟩ := option_bind_some chk
  cases chk
  exact ⟨⟨xs,g,fun v mem => h v (List.mem_append.mpr (.inl mem))⟩,
    ⟨ys,k,fun v mem => h v (List.mem_append.mpr (.inr mem))⟩⟩

theorem Pass.emit {ps p rest} (ok : Pass (emit ps p rest)) (facts : Facts e ps) :
    APred.eval e p ∧ Pass rest := by
  obtain ⟨_,chk,h⟩ := ok
  unfold VCGen.emit at chk
  cases rest with
  | none => contradiction
  | some vs =>
    cases chk
    have parts := ArithVC.cons_allHold.mp h
    exact ⟨parts.1 e facts,vs,rfl,parts.2⟩

theorem Pass.bind {α : Type} {x : Option α} {k : α → VCs} (ok : Pass (x >>= k)) :
    ∃ a, x = some a ∧ Pass (k a) := by
  obtain ⟨_,chk,h⟩ := ok
  obtain ⟨a,g,rest⟩ := option_bind_some chk
  exact ⟨a,g,_,rest,h⟩

theorem Pass.reject (ok : Pass none) : False := by
  obtain ⟨_,eq,_⟩ := ok
  cases eq

theorem Facts.add {ps p} (h : Facts e ps) (hp : APred.eval e p) : Facts e (p::ps) := by
  intro q mem
  cases mem with
  | head => exact hp
  | tail _ hm => exact h q hm

def trunc (w : IntWidth) (x : AExpr) : AExpr := .modConst x (256 ^ w.byteWidth)

def arithmetic (w : IntWidth) (op : AluOp) (x y : AExpr) : Option AExpr :=
  let a := trunc w (.u64Trunc x)
  let b := trunc w (.u64Trunc y)
  let bit := fun c => AExpr.ite c (.const 1) (.const 0)
  match op with
  | .add => some (trunc w (.add a b))
  | .sub => some (trunc w (.sub (.add a (.const (256 ^ w.byteWidth))) b))
  | .mul => some (trunc w (.mul a b))
  | .lt => some (trunc w (bit (.lt a b)))
  | .le => some (trunc w (bit (.le a b)))
  | .eq => some (trunc w (bit (.eq a b)))
  | .shr => match y with
    | .const n => some (trunc w (.divConst a (2 ^ (((UInt64.ofNat n).toNat %
        (256 ^ w.byteWidth)) % w.bitWidth))))
    | _ => none
  | _ => none

theorem arithmetic_ok (e : AbsEnv) (h : arithmetic w op x y = some z) :
    evalAluOp op w (UInt64.ofNat (x.eval e)) (UInt64.ofNat (y.eval e)) =
      UInt64.ofNat (z.eval e) := by
  cases op <;> try contradiction
  case shr =>
    cases y <;> try contradiction
    cases h
    dsimp only [evalAluOp]
    rw [Nat.shiftRight_eq_div_pow]
    rfl
  case eq =>
    cases h
    dsimp only [evalAluOp]
    have beq (a b : Nat) : (if a == b then 1 else 0) = (if a = b then 1 else 0) := by
      split
      · rename_i h; exact (ite_eq_left (Nat.beq_eq.mp h)).symm
      · rename_i h; exact (ite_eq_right (fun eq => h (Nat.beq_eq.mpr eq))).symm
    rw [beq]
    rfl
  all_goals cases h; rfl

def pureExpr (t : RawFuncTypes) (r : File) : PureOp → List VReg → Option AExpr
  | .const w v, [] => some (.const (w.trunc64 v).toNat)
  | .toWord, [i] => r.scalar i
  | .unop (.trunc w), [i] => do return trunc w (← r.read i)
  | .alu op, [i,j] => do
    let .bits (.int w) ← t.valTy i | none
    arithmetic w op (← r.scalar i) (← r.scalar j)
  | .divNz rem false, [i,j] => do
    let .const n ← r.scalar j | none
    let d := (UInt64.ofNat n).toNat
    if d = 0 then none else do
      let a ← r.read i
      return if rem then .modConst a d else .divConst a d
  | _, _ => none

theorem pure_ok {s : RawState} {r : File} (h : File.Models e l r s.regs)
    (go : pureExpr t r op args = some x) :
    evalPure ww t s op args = some (num (x.eval e)) := by
  rw [pureExpr.eq_def] at go
  split at go
  · cases go; rw [Eval.const,num,AExpr.eval,UInt64.ofNat_toNat]
  · exact Eval.toWord (h.scalar go)
  · obtain ⟨_,rd,go⟩ := option_bind_some go
    cases go
    obtain ⟨a,get,eq⟩ := h.word rd
    rw [Eval.unop get,evalUnOp,IntWidth.trunc64,eq]
    rfl
  · obtain ⟨ty,tyEq,go⟩ := option_bind_some go
    cases ty <;> try contradiction
    rename_i rep
    cases rep <;> try contradiction
    obtain ⟨_,left,go⟩ := option_bind_some go
    obtain ⟨_,right,go⟩ := option_bind_some go
    rw [Eval.alu tyEq (h.scalar left) (h.scalar right),arithmetic_ok e go]; rfl
  · rename_i rem i j
    obtain ⟨d,rd,go⟩ := option_bind_some go
    cases d <;> try contradiction
    dsimp only at go
    split at go
    · contradiction
    rename_i nz
    obtain ⟨_,a,go⟩ := option_bind_some go
    cases go
    obtain ⟨_,g,eq⟩ := h.word a
    rw [Eval.divNz g (h.scalar rd) nz]
    cases rem <;> dsimp only [evalDivNz] <;> rw [eq] <;> rfl
  · contradiction

inductive Region where
  | available
  | pure
  | released
  | cell (w : IntWidth) (view : View) (front : AExpr)

def Region.Models (e : AbsEnv) (l : Loc) (base h : RawHeap) : Region → Prop
  | .available => h.nextLoc = l
  | .pure => h = base
  | .released => True
  | .cell w view front => Cell w h l (view.eval e) (front.eval e)

structure Store where
  regs : File
  region : Region

structure Store.Models (e : AbsEnv) (l : Loc) (base : RawHeap) (s : RawState) (a : Store) : Prop where
  regs : File.Models e l a.regs s.regs
  region : Region.Models e l base s.heap a.region

structure Edit extends Store where
  goal : APred := .tt

def edit (a : Store) (r : File) : Edit := {a with regs := r}

def copyReg (a : Store) (d r : Nat) : Option Edit := do
  return edit a (a.regs.putV d (← a.regs.get r))

def cast (a : Store) (ty : ElemTy PoolRef) (d r n : Nat) : Option Edit := do
  let .bits (.int w) _ := ty | none
  let .cell .u8 b _ := a.region | none
  let .pointer 1 (.const 0) ← a.regs.get r | none
  let len ← a.regs.read n
  return { regs := a.regs.putV d (.pointer w.byteWidth (.const 0))
           region := .cell w (.zero len) (.const 0)
           goal := .eq b.len (.mul len (.const w.byteWidth)) }

def ghostEdit (a : Store) : GhostOp → Option Edit
  | .castMem ty d r _ n .. => cast a ty d r n
  | .uncastMem d r _ | .castPosVal d _ r _ => copyReg a d r
  | .memSplit .. | .joinMem .. | .dropMem .. | .emptyMem ..
  | .castPosCap .. => some (edit a a.regs)
  | _ => none

def unpackEdit (a : Store) (slots ds zs : List VReg) : Option Edit := do
  let vs ← a.regs.args (slots.take ds.length)
  return edit a (← a.regs.assign (ds ++ zs) (vs ++ List.replicate zs.length .ghost))

def packEdit (p : Prog) (a : Store) (pid i : Nat) (tag : Option VReg)
    (slots rs : List VReg) : Option Edit := do
  let pd ← p.packs.lookup? pid
  guard (slots.length == pd.slotCount && rs.length ≤ pd.slotCount)
  let vs ← a.regs.args rs
  let r ← a.regs.assign slots (vs ++ List.replicate (slots.length-vs.length) (.scalar (.const 0)))
  return edit a (match tag with | none => r | some d => r.putV d (.scalar (.const i)))

def splitEdit (a : Store) (lo hi stride r n : Nat) : Option Edit := do
  let .pointer k x ← a.regs.get r | none
  if k ≠ stride then none else do
    let y ← a.regs.read n
    return edit a ((a.regs.putV lo (.pointer k x)).putV hi (.pointer k (.add x y)))

def readEdit (t : RawFuncTypes) (a : Store) (r : Nat) (ds : List Nat) : Option Edit := do
  let [d] := ds | none
  let .cell w b n := a.region | none
  let .ptr (.bits (.int u) _) .. ← t.valTy r | none
  let .pointer k i ← a.regs.get r | none
  if u ≠ w ∨ k ≠ w.byteWidth then none else
    return {a with regs := a.regs.putV d (.scalar (b.read i)), goal := .lt i n}

def writeEdit (t : RawFuncTypes) (a : Store) (r : Nat) (vs : List Nat)
    (init : Bool) : Option Edit := do
  let [v] := vs | none
  let .cell w b n := a.region | none
  let .ptr (.bits (.int u) _) .. ← t.valTy r | none
  let .pointer k i ← a.regs.get r | none
  let x ← a.regs.read v
  if u ≠ w ∨ k ≠ w.byteWidth then none else
    let after := if init then AExpr.add i (.const 1) else n
    return {a with region := .cell w (.store b i (trunc w x)) after,
                   goal := if init then .and (.eq i n) (.lt i b.len) else .lt i b.len}

def freeEdit (a : Store) (r : Nat) : Option Edit := do
  let .cell .. := a.region | none
  let .pointer _ (.const 0) ← a.regs.get r | none
  return {a with region := .released}

def memEdit (p : Prog) (t : RawFuncTypes) (a : Store) : MemOp → Option Edit
  | .load r _ _ _ _ ds _ => readEdit t a r ds
  | .store r _ _ _ _ vs => writeEdit t a r vs false
  | .put r _ _ _ _ _ vs _ => writeEdit t a r vs true
  | .mkPack pid _ i _ _ tag slots _ rs .. => packEdit p a pid i tag slots rs
  | .openPack _ _ _ _ slots _ ds zs _ => unpackEdit a slots ds zs
  | .ptrSplit lo hi k r n _ => splitEdit a lo hi k r n
  | .splitIdxPos pre one post _ _ i n => do
    let x ← a.regs.read i
    let y ← a.regs.read n
    return edit a (((a.regs.putV pre (.scalar x)).putV one .ghost).putV post
      (.scalar (.sub (.sub y x) (.const 1))))
  | .lenJoin d i j => do
    return edit a (a.regs.putV d (.scalar (.add (← a.regs.read i) (← a.regs.read j))))
  | .oneLen d _ => some (edit a (a.regs.putV d (.scalar (.const 1))))
  | .zeroLen d .. => some (edit a (a.regs.putV d (.scalar (.const 0))))
  | .freeCell r .. => freeEdit a r
  | _ => none

def instr (p : Prog) (t : RawFuncTypes) (a : Store) : Instr → Option Edit
  | .pure op args d => do return edit a (a.regs.putV d (.scalar (← pureExpr t a.regs op args)))
  | .ghost op => ghostEdit a op
  | .mem op => memEdit p t a op
  | _ => none

def Executes (base : RawHeap) (e : AbsEnv) (l : Loc) (s : RawState) (b : Edit) (op : Option RawState) :=
  ∃ regs heap, op = some {s with regs,heap} ∧
    File.Models e l b.regs regs ∧ b.region.Models e l base heap

section
variable {s : RawState} {l : Loc} {a : Store} {b : Edit} {t : RawFuncTypes} {p : Prog}
    {e : AbsEnv} {base : RawHeap} (h : a.Models e l base s)
include h

theorem copy_ok (go : copyReg a d r = some b) :
    Executes base e l s b (do return put s d (← s.regs.find? r)) := by
  unfold copyReg at go
  obtain ⟨v,rd,go⟩ := option_bind_some go
  cases go
  exact ⟨_,_,by rw [h.regs rd]; rfl,h.regs.putV d v,h.region⟩

theorem cast_ok (go : cast a ty d r n = some b) (ok : b.goal.eval e) :
    Executes base e l s b (do return put s d (← s.regs.find? r)) := by
  unfold cast at go
  split at go <;> try contradiction
  rename_i w _
  split at go <;> try contradiction
  rename_i view front mem
  obtain ⟨v,rd,go⟩ := option_bind_some go
  split at go <;> try contradiction
  obtain ⟨len,_,go⟩ := option_bind_some go
  cases go
  have cell := h.region
  rw [mem] at cell
  obtain ⟨blk,get,live,dyn,stack,size,nbytes⟩ := (show Cell .. from cell).block
  have span : view.len.eval e = len.eval e * w.byteWidth := ok
  rw [View.len_eval] at span
  change blk.size = _ * 1 at size
  rw [Nat.mul_one,span] at size
  have casted : Cell w s.heap l (View.eval e (.zero len)) 0 :=
    ⟨⟨blk,get,live,dyn,stack,size,nbytes⟩,Nat.zero_le _,fun _ lt => False.elim (Nat.not_lt_zero _ lt)⟩
  have eq : Val.raw e l (.pointer w.byteWidth (.const 0)) = .ptr l 0 := by
    change RawVal.ptr l (0 * _) = _
    rw [Nat.zero_mul]
  have regs := h.regs.putV d (.pointer w.byteWidth (.const 0))
  rw [eq] at regs
  exact ⟨_,_,by rw [h.regs rd]; rfl,regs,casted⟩

theorem ghost_ok (go : ghostEdit a op = some b) (ok : b.goal.eval e) :
    Executes base e l s b (ghost s op) := by
  rw [ghostEdit.eq_def] at go
  split at go <;> first
    | contradiction
    | exact cast_ok h go ok
    | exact copy_ok h go
    | cases go; exact ⟨_,_,rfl,h.regs,h.region⟩

theorem unpack_ok (go : unpackEdit a slots ds zs = some b) :
    Executes base e l s b (unpack s slots ds zs) := by
  unfold unpackEdit at go
  obtain ⟨vs,rd,go⟩ := option_bind_some go
  obtain ⟨r,out,go⟩ := option_bind_some go
  cases go
  obtain ⟨regs,bound,hr⟩ := h.regs.assign out
  rw [List.map_append,List.map_replicate] at bound
  refine ⟨regs,s.heap,?_,hr,h.region⟩
  rw [unpack,h.regs.values rd,Option.bind_eq_bind,Option.bind_some,RawMachine.bind]
  dsimp only [Val.raw] at bound
  rw [bound]; rfl

theorem pack_ok (go : packEdit p a pid i tag slots rs = some b) :
    Executes base e l s b (memory p t limit c s (.mkPack pid pools i pv wit tag slots cap rs zs cs)) := by
  unfold packEdit at go
  obtain ⟨pd,get,go⟩ := option_bind_some go
  obtain ⟨_,guarded,go⟩ := option_bind_some go
  obtain ⟨vs,rd,go⟩ := option_bind_some go
  obtain ⟨r,out,go⟩ := option_bind_some go
  cases go
  obtain ⟨regs,bd,hr⟩ := h.regs.assign out
  rw [List.map_append,List.map_replicate] at bd
  rw [memory,get]
  dsimp only [Option.bind_eq_bind,Option.bind_some]
  rw [guarded,Option.bind_some,h.regs.values rd,Option.bind_some,List.length_map,RawMachine.bind]
  change bindVals _ _ (_ ++ List.replicate _ (.word 0)) = _ at bd
  rw [bd]
  cases tag with
  | none => exact ⟨_,_,rfl,hr,h.region⟩
  | some d => exact ⟨_,_,rfl,hr.putV d (.scalar (.const i)),h.region⟩

theorem split_ok (go : splitEdit a lo hi k r n = some b) :
    Executes base e l s b (memory p t limit c s (.ptrSplit lo hi k r n other)) := by
  unfold splitEdit at go
  obtain ⟨v,g,go⟩ := option_bind_some go
  cases v <;> try contradiction
  rename_i stride x
  dsimp only at go
  split at go <;> try contradiction
  rename_i eq
  have same := Decidable.not_not.mp eq
  subst stride
  obtain ⟨y,rd,go⟩ := option_bind_some go
  cases go
  obtain ⟨u,read,ev⟩ := h.regs.word rd
  rw [Eval.ptrSplit (h.regs.ptr g) read,ev,Nat.mul_comm k,← Nat.add_mul]
  exact ⟨_,_,rfl,(h.regs.putV lo (.pointer k x)).putV hi (.pointer k (.add x y)),h.region⟩

theorem load_ok (go : readEdit t a r ds = some b) (ok : b.goal.eval e) :
    Executes base e l s b (access ww t s r ds false) := by
  unfold readEdit at go
  split at go <;> try contradiction
  rename_i d
  split at go <;> try contradiction
  rename_i w view front mem
  obtain ⟨ty,tyEq,go⟩ := option_bind_some go
  split at go <;> try contradiction
  rename_i u _ _ _ _
  obtain ⟨v,g,go⟩ := option_bind_some go
  cases v <;> try contradiction
  rename_i k i
  dsimp only at go
  split at go <;> try contradiction
  rename_i same
  have done := go
  obtain ⟨rfl,rfl⟩ := show u = w ∧ k = w.byteWidth from
    ⟨Decidable.not_not.mp fun ne => same (.inl ne),Decidable.not_not.mp fun ne => same (.inr ne)⟩
  cases done
  have cell := h.region
  rw [mem] at cell
  obtain ⟨bs,rd,sz,dec⟩ := (show Cell .. from cell).read (i.eval e) ok
  have new := h.regs.putV d (.scalar (view.read i))
  refine ⟨_,_,Eval.read tyEq (h.regs.ptr g) rfl rd ?_ (vs := [Val.raw e l (.scalar (view.read i))])
    (by rfl),new,h.region⟩
  change (if bs.length = u.byteWidth then some [num (decodeBytesNat bs)] else none) = _
  rw [ite_eq_left sz,dec,← View.read_eval]
  rfl

theorem store_ok (go : writeEdit t a r vs init = some b) (ok : b.goal.eval e) :
    Executes base e l s b (access ww t s r vs true) := by
  unfold writeEdit at go
  split at go <;> try contradiction
  rename_i v
  split at go <;> try contradiction
  rename_i w view front mem
  obtain ⟨ty,tyEq,go⟩ := option_bind_some go
  split at go <;> try contradiction
  rename_i u _ _ _ _
  obtain ⟨ptrV,g,go⟩ := option_bind_some go
  cases ptrV <;> try contradiction
  rename_i k i
  obtain ⟨x,rd,go⟩ := option_bind_some go
  dsimp only at go
  split at go <;> try contradiction
  rename_i same
  have done := go
  obtain ⟨rfl,rfl⟩ := show u = w ∧ k = w.byteWidth from
    ⟨Decidable.not_not.mp fun ne => same (.inl ne),Decidable.not_not.mp fun ne => same (.inr ne)⟩
  cases done
  have cell := h.region
  rw [mem] at cell
  change Cell .. at cell
  obtain ⟨y,read,ev⟩ := h.regs.word rd
  have vals : values s [v] = some [.word y] := by
    unfold word at read
    obtain ⟨v',get,read⟩ := option_bind_some read
    cases v' <;> try contradiction
    cases read
    rw [values,Verify.mapM_cons,get]; rfl
  let next := if init then AExpr.add i (.const 1) else front
  have bounds : i.eval e < (view.eval e).len ∧ next.eval e ≤ (view.eval e).len ∧
      ∀ j < next.eval e, j ≠ i.eval e → j < front.eval e := by
    rw [← View.len_eval]
    cases init with
    | false =>
      exact ⟨ok,by rw [View.len_eval]; exact cell.bound,fun _ lt _ => lt⟩
    | true =>
      have step : i.eval e = front.eval e ∧ i.eval e < view.len.eval e := ok
      refine ⟨step.2,step.2,fun j le ne => ?_⟩
      rw [← step.1]
      exact Nat.lt_of_le_of_ne (Nat.le_of_lt_succ le) ne
  obtain ⟨heap,wr,out⟩ := cell.write y bounds.1 bounds.2.1 bounds.2.2
  rw [ev] at out
  exact ⟨_,heap,Eval.write tyEq (h.regs.ptr g) vals rfl
    (by rw [encodeWidth_length]; exact IntWidth.byteWidth_pos _) wr,h.regs,out⟩

theorem free_ok (go : freeEdit a r = some b) :
    Executes base e l s b (release s r false) := by
  unfold freeEdit at go
  split at go <;> try contradiction
  rename_i w view front mem
  obtain ⟨v,rd,go⟩ := option_bind_some go
  split at go <;> try contradiction
  rename_i d
  cases go
  have cell := h.region
  rw [mem] at cell
  obtain ⟨blk,get,live,dyn,stack,_⟩ := (show Cell .. from cell).block
  have ptrEq := h.regs.ptr rd
  rw [AExpr.eval,Nat.zero_mul] at ptrEq
  refine ⟨s.regs,{s.heap with blocks := RawHeap.replace {blk with alive := false} s.heap.blocks},
          ?_,h.regs,True.intro⟩
  rw [release,ptrEq]
  dsimp only [Option.bind_eq_bind,Option.bind_some]
  split
  case h_2 => rename_i impossible; exact False.elim (impossible l rfl)
  rename_i key eq
  cases eq
  have guardOk : (!blk.isStatic && blk.isStack == false) = true := by rw [dyn,stack]; rfl
  rw [get,Option.bind_some,guard,ite_eq_left guardOk]
  dsimp only [pure,Option.bind_eq_bind,Option.bind_some]
  rw [RawHeap.freeBlock,get]
  dsimp only
  rw [ite_eq_left ⟨live,dyn⟩]; rfl

theorem mem_ok (go : memEdit p t a op = some b) (ok : b.goal.eval e) :
    Executes base e l s b (memory p t limit c s op) := by
  cases op <;> try contradiction
  case load => exact load_ok h go ok
  case put => exact store_ok (init := true) h go ok
  case store => exact store_ok (init := false) h go ok
  case mkPack => exact pack_ok h go
  case openPack => exact unpack_ok h go
  case ptrSplit => exact split_ok h go
  case freeCell => exact free_ok h go
  case oneLen d _ => cases go; exact ⟨_,_,rfl,h.regs.putV d (.scalar (.const 1)),h.region⟩
  case zeroLen d _ _ _ => cases go; exact ⟨_,_,rfl,h.regs.putV d (.scalar (.const 0)),h.region⟩
  case lenJoin d _ _ =>
    rw [memEdit] at go
    obtain ⟨x,g,go⟩ := option_bind_some go
    obtain ⟨y,k,go⟩ := option_bind_some go
    cases go
    obtain ⟨_,gx,hx⟩ := h.regs.word g
    obtain ⟨_,gy,hy⟩ := h.regs.word k
    rw [Eval.lenJoin gx gy,hx,hy]
    exact ⟨_,_,rfl,h.regs.putV d (.scalar (.add x y)),h.region⟩
  case splitIdxPos pre one post _ _ _ _ =>
    rw [memEdit] at go
    obtain ⟨x,g,go⟩ := option_bind_some go
    obtain ⟨y,k,go⟩ := option_bind_some go
    cases go
    obtain ⟨_,gx,hx⟩ := h.regs.word g
    obtain ⟨_,gy,hy⟩ := h.regs.word k
    rw [memory,gx,gy]
    dsimp only [Option.bind_eq_bind,Option.bind_some]
    rw [hx,hy]
    exact ⟨_,_,rfl,((h.regs.putV pre (.scalar x)).putV one .ghost).putV post
      (.scalar (.sub (.sub y x) (.const 1))),h.region⟩

theorem instr_ok {m : Machine} (go : instr m.prog t a i = some b) (ok : b.goal.eval e) :
    Executes base e l s b (liftInstr m t c s i) := by
  cases i with
  | pure op args d =>
    rw [instr] at go
    obtain ⟨x,g,go⟩ := option_bind_some go
    cases go
    rw [liftInstr,pure_ok h.regs g]
    exact ⟨_,_,rfl,h.regs.putV d (.scalar x),h.region⟩
  | ghost => exact ghost_ok h go ok
  | mem => exact mem_ok h go ok
  | effect => contradiction
end

structure Context where
  prog : Prog
  types : RawProgTypes
  plan : DeadArmPlan
  ann : LoopAnns

def want (plan : DeadArmPlan) (f : FuncId) (test : NarrowCond) (i : Nat) : Bool :=
  plan.all fun a => decide (a.funcId = f → a.cond = test → a.liveArm = i)

theorem want_ok (ok : want plan f test i = true) (mem : a ∈ plan)
    (fid : a.funcId = f) (cond : a.cond = test) : a.liveArm = i := by
  induction plan with
  | nil => cases mem
  | cons b bs ih =>
    rw [want,List.all_cons,Bool.and_eq_true] at ok
    cases mem with
    | head => exact of_decide_eq_true ok.1 fid cond
    | tail _ hm => exact ih ok.2 hm

abbrev Arms := Nat → Store → List APred → VCs

def route (plan : DeadArmPlan) (f : FuncId) (path : BranchPath) (test : NarrowCond)
    (ps : List APred) (k : Arms) (i : Nat) (a : Store) (p : APred) : VCs :=
  let rest := k i a (p::ps)
  if want plan f test i then rest else
    let bad := emit ps (.not p)
    if (plan.find? (site f path test)).isSome then bad else both bad rest

abbrev Fork := Nat → Store → APred → VCs

def Land (base : RawHeap) (k : Fork) (e : AbsEnv) (l : Loc) (s : RawState) (op : Option (Nat × RawState)) :=
  ∃ i regs heap nextAddr a cond,
    op = some (i,{s with regs,heap,nextAddr}) ∧
    Store.Models e l base {s with regs,heap,nextAddr} a ∧ APred.eval e cond ∧
    Pass (k i a cond)

theorem route_ok {cond : APred} (facts : Facts e ps) (hp : APred.eval e cond)
    (ok : Pass (route plan f path test ps k i a cond)) :
    want plan f test i = true ∧ Pass (k i a (cond::ps)) := by
  dsimp only [route] at ok
  split at ok
  · exact ⟨by assumption,ok⟩
  · split at ok
    · exact False.elim ((show ¬cond.eval e from (ok.emit facts).1) hp)
    · exact False.elim ((show ¬cond.eval e from (ok.both.1.emit facts).1) hp)

def binaryVC (k : Fork) (a : Store) (p : APred) (d : VReg) (v : Val) : VCs :=
  both (k 0 {a with regs := a.regs.putV d v} p) (k 1 a (.not p))

def switchVC (k : Fork) (a : Store) (x : AExpr) : Nat → VCs
  | 0 => k 0 a (.eq x (.const 0))
  | n+1 => both (k (n+1) a (.eq x (.const (n+1)))) (switchVC k a x n)

def niche : Val → Option Nat
  | .pointer .. => some 1
  | .scalar (.const 0) => some 0
  | _ => none

def packRoute (p : Prog) (k : Fork) (a : Store) (pid : Nat)
    (slots : List Nat) (specs : List OpenPackArmSpec) : VCs := do
  let pd ← p.packs.lookup? pid
  let .nicheNull j := pd.disc | none
  let r ← listGet slots j
  let v ← a.regs.get r
  let i ← niche v
  let spec ← listGet specs i
  let b ← unpackEdit a slots spec.valDsts spec.zeroWitDsts
  k i b.toStore .tt

def branches (p : Prog) (t : RawFuncTypes) (a : Store) (k : Fork) : NarrowCond → VCs
  | .brLt r n d => do
    let x ← a.regs.scalar r
    binaryVC k a (.lt (.u64Trunc x) (← a.regs.read n)) d (.scalar x)
  | .brLe r n d => do
    let x ← a.regs.scalar r
    binaryVC k a (.le (.u64Trunc x) (← a.regs.read n)) d (.scalar x)
  | .brNz r d => do
    let v ← a.regs.scalar r
    let x := AExpr.u64Trunc v
    match ← t.valTy r with
    | .bits (.int _) => binaryVC k a (.ne x (.const 0)) d (.scalar v)
    | .len .. => binaryVC k a (.ne x (.const 0)) d .ghost
    | _ => none
  | .brDivLen r stride d => do
    let x ← a.regs.read r
    binaryVC k a (.eq (.modConst x stride) (.const 0)) d (.scalar (.divConst x stride))
  | .brSwitch r n => do
    let x ← a.regs.read r
    switchVC k a (.ite (.le x (.const n)) x (.const n)) n
  | .brUnconsLen r _ eq one tail => do
    let x ← a.regs.read r
    both (k 0 {a with regs := a.regs.putV eq .ghost} (.eq x (.const 0)))
      (k 1 {a with regs := (a.regs.putV one .ghost).putV tail (.scalar (.sub x (.const 1)))} (.ne x (.const 0)))
  | .brAllocCell size ar _ _ _ _ len r al .. => do
    let .available := a.region | none
    let _ ← a.regs.read ar
    let x ← a.regs.read size
    let regs := ((a.regs.putV len (.scalar x)).putV r (.pointer 1 (.const 0))).putV al .ghost
    both (k 0 ⟨regs,.cell .u8 (.zero x) (.const 0)⟩ .tt) (k 1 a .tt)
  | .brOpenPack pid _ _ _ slots _ specs => packRoute p k a pid slots specs
  | _ => none

section
variable {a : Store} {s : RawState} {l : Loc} {e : AbsEnv} {k : Fork} {p : Prog}
    {t : RawFuncTypes} {c : RawChoice} {base : RawHeap} (h : a.Models e l base s)
include h

theorem binary_ok (ok : Pass (binaryVC k a pred d v))
    (iff : bit = true ↔ APred.eval e pred) :
    Land base k e l s (binary s bit d (v.raw e l)) := by
  unfold binary
  split
  · rename_i yes
    exact ⟨_,_,_,_,{a with regs := a.regs.putV d v},_,rfl,⟨h.regs.putV d v,h.region⟩,iff.mp yes,ok.both.1⟩
  · rename_i no
    exact ⟨_,_,_,_,a,.not pred,rfl,h,fun hp => no (iff.mpr hp),ok.both.2⟩

theorem switch_ok (ok : Pass (switchVC k a x n)) (le : x.eval e ≤ n) :
    Land base k e l s (some (x.eval e,s)) := by
  induction n with
  | zero =>
    have eq := Nat.eq_zero_of_le_zero le
    rw [eq]
    exact ⟨_,_,_,_,a,.eq x (.const 0),rfl,h,eq,ok⟩
  | succ n ih =>
    by_cases same : x.eval e = n+1
    · rw [same]
      exact ⟨_,_,_,_,a,.eq x (.const (n+1)),rfl,h,same,ok.both.1⟩
    · exact ih ok.both.2 (Nat.le_of_lt_succ (Nat.lt_of_le_of_ne le same))

theorem open_ok (ok : Pass (packRoute p k a pid slots specs)) :
    Land base k e l s (narrow p t c s (.brOpenPack pid pools pv tag slots cap specs)) := by
  unfold packRoute at ok
  obtain ⟨pd,decl,ok⟩ := ok.bind
  split at ok
  case h_2 => exact False.elim ok.reject
  rename_i j disc
  obtain ⟨r,idx,ok⟩ := ok.bind
  obtain ⟨v,g,ok⟩ := ok.bind
  obtain ⟨i,pick,ok⟩ := ok.bind
  obtain ⟨spec,arm,ok⟩ := ok.bind
  obtain ⟨b,un,ok⟩ := ok.bind
  obtain ⟨regs,heap,go,hr,mem⟩ := unpack_ok h un
  refine ⟨_,regs,heap,_,b.toStore,.tt,Eval.brOpenPack decl ?_ arm go,⟨hr,mem⟩,True.intro,ok⟩
  rw [disc,packArm,idx,Option.bind_eq_bind,Option.bind_some,h.regs g]
  unfold niche at pick
  split at pick <;> try contradiction
  all_goals cases pick; rfl

theorem alloc_ok (ok : Pass (branches p t a k (.brAllocCell size ar minA cell lo hi len r al m b))) :
    Land base k e l s (narrow p t c s (.brAllocCell size ar minA cell lo hi len r al m b)) := by
  rw [branches] at ok
  split at ok
  case h_2 => exact False.elim ok.reject
  rename_i mem
  obtain ⟨_,ra,ok⟩ := ok.bind
  obtain ⟨x,rx,ok⟩ := ok.bind
  obtain ⟨w,gw,_⟩ := h.regs.word ra
  obtain ⟨u,gu,ev⟩ := h.regs.word rx
  have fail : Land base k e l s (some (1,s)) := ⟨_,_,_,_,a,.tt,rfl,h,True.intro,ok.both.2⟩
  rw [Eval.brAllocCell gw gu,ev]
  split
  · exact fail
  unfold allocate
  dsimp only [Option.bind_eq_bind]
  cases ha : s.heap.allocBlock .. with
  | none => exact fail
  | some pair =>
    obtain ⟨loc,heap⟩ := pair
    have eq := h.region
    rw [mem] at eq
    have same := (RawHeap.alloc_fresh ha).2.1.trans (show s.heap.nextLoc = l from eq)
    subst loc
    have fresh : Cell .u8 heap l (View.eval e (.zero x)) 0 :=
      Cell.fresh (by change s.heap.allocBlock _ _ (x.eval e * 1) _ _ = _
                     rw [Nat.mul_one]; exact ha)
    let rs := ((a.regs.putV len (.scalar x)).putV r (.pointer 1 (.const 0))).putV al .ghost
    exact ⟨_,_,heap,_,⟨rs,.cell .u8 (.zero x) (.const 0)⟩,.tt,rfl,
      ⟨((h.regs.putV len (.scalar x)).putV r (.pointer 1 (.const 0))).putV al .ghost,
        fresh⟩,True.intro,ok.both.1⟩

theorem branches_ok (ok : Pass (branches p t a k test)) :
    Land base k e l s (narrow p t c s test) := by
  cases test <;> try exact False.elim ok.reject
  case brAllocCell => exact alloc_ok h ok
  case brOpenPack => exact open_ok h ok
  case brLt | brLe =>
    rw [branches] at ok
    obtain ⟨x,g,ok⟩ := ok.bind
    obtain ⟨y,rd,ok⟩ := ok.bind
    obtain ⟨u,gu,ev⟩ := h.regs.word rd
    first | rw [Eval.brLt (h.regs.scalar g) gu,ev] | rw [Eval.brLe (h.regs.scalar g) gu,ev]
    exact binary_ok h ok (iff_of_eq (decide_eq_true_eq ..))
  case brNz r d =>
    rw [branches] at ok
    obtain ⟨x,g,ok⟩ := ok.bind
    obtain ⟨ty,tyEq,ok⟩ := ok.bind
    have nz (n : Nat) : (n != 0) = true ↔ n ≠ 0 := by
      change (!(n == 0)) = true ↔ _
      rw [Bool.not_eq_true']
      constructor
      · intro neq eq; subst n; contradiction
      · intro ne
        cases eq : n == 0
        · rfl
        · exact False.elim (ne (Nat.beq_eq.mp eq))
    split at ok
    · rw [Eval.brNz (h.regs.scalar g) tyEq]
      exact binary_ok h ok (nz _)
    · rw [Eval.brNzLen (h.regs.scalar g) tyEq]
      exact binary_ok h ok (nz _)
    · exact False.elim ok.reject
  case brDivLen =>
    rw [branches] at ok
    obtain ⟨x,g,ok⟩ := ok.bind
    obtain ⟨w,gw,ev⟩ := h.regs.word g
    rw [narrow,gw]
    dsimp only [Option.bind_eq_bind,Option.bind_some]
    rw [ev]
    exact binary_ok h ok (iff_of_eq Nat.beq_eq)
  case brSwitch r n =>
    rw [branches] at ok
    obtain ⟨x,g,ok⟩ := ok.bind
    obtain ⟨w,gw,ev⟩ := h.regs.word g
    rw [Eval.brSwitch gw,ev]
    have eq : min (x.eval e) n = (AExpr.ite (.le x (.const n)) x (.const n)).eval e :=
      Nat.min_def
    have le := Nat.min_le_right (x.eval e) n
    rw [eq] at le ⊢
    exact switch_ok h ok le
  case brUnconsLen r mid eq one tail =>
    rw [branches] at ok
    obtain ⟨x,g,ok⟩ := ok.bind
    obtain ⟨w,gw,ev⟩ := h.regs.word g
    rw [Eval.brUnconsLen gw,ev]
    split
    · rename_i yes
      exact ⟨_,_,_,_,{a with regs := a.regs.putV eq .ghost},.eq x (.const 0),rfl,
        ⟨h.regs.putV eq .ghost,h.region⟩,Nat.beq_eq.mp yes,ok.both.1⟩
    · rename_i no
      let v := Val.scalar (.sub x (.const 1))
      exact ⟨_,_,_,_,{a with regs := (a.regs.putV one .ghost).putV tail v},.ne x (.const 0),
        rfl,⟨(h.regs.putV one .ghost).putV tail v,h.region⟩,
        fun eq => no (Nat.beq_eq.mpr eq),ok.both.2⟩
end

/-! The first `fixed` coordinates name the original formal parameters.
Loop cuts rebind the remaining scalar coordinates to the current SSA slots.
Buffer 0 is the cell. The length of buffer 1 is its initialized prefix. -/
def Region.view : Region → View
  | .cell _ v _ => v
  | _ => .zero (.const 0)

def Region.front : Region → AExpr
  | .cell _ _ n => n
  | _ => .const 0


def Store.sub (x : Store) (fixed : Nat) : Sub :=
  let b := x.region
  ⟨fun i => if i < fixed then .var i else x.regs.expr i,
    fun i => if i = 1 then .zero b.front else b.view,
    max fixed (max x.regs.bound (max (need b.front) b.view.bound))⟩

theorem Store.good (x : Store) (fixed : Nat) : (x.sub fixed).Good := by
  intro i
  dsimp only [sub]
  constructor
  · split
    · exact Nat.le_trans (by assumption : i+1 ≤ fixed) (Nat.le_max_left ..)
    · exact Nat.le_trans (File.bounded ..) (Nat.le_trans (Nat.le_max_left ..) (Nat.le_max_right ..))
  · apply Nat.le_trans _ (Nat.le_max_right ..)
    apply Nat.le_trans _ (Nat.le_max_right ..)
    split
    · exact Nat.le_max_left ..
    · exact Nat.le_max_right ..

def abstractFile (vary : List Nat) (r : File) : File :=
  r.map fun (i,v) =>
    (i,match v with
      | .scalar (.const n) =>
        if vary.contains i then .scalar (.var i) else .scalar (.const n)
      | .scalar _ => .scalar (.var i)
      | .pointer k _ => .pointer k (.const 0)
      | .ghost => .ghost)

def Region.header : Region → Region
  | .cell w .. => .cell w (.input 0) (.bufLen 1)
  | r => r


def Store.header (x : Store) (vary : List Nat) : Store :=
  ⟨abstractFile vary x.regs,x.region.header⟩

def equalVC (ps : List APred) (x y : AExpr) : VCs :=
  if x = y then some [] else emit ps (.eq x y)

theorem equal_ok (facts : Facts e ps) (ok : Pass (equalVC ps x y)) : x.eval e = y.eval e := by
  unfold equalVC at ok
  split at ok
  · rename_i eq; rw [eq]
  · exact (ok.emit facts).1

def matchSlot (ps : List APred) (σ : Sub) : Val → Val → VCs
  | .ghost,.ghost => some []
  | .pointer d i,.pointer k j =>
    if d = k then equalVC ps i (Sub.apply.term σ j) else none
  | .scalar x,.scalar y =>
    let z := Sub.apply.term σ y
    if x = z then some [] else equalVC ps (.u64Trunc x) z
  | _,_ => none

def matchFile (ps : List APred) (σ : Sub) (r : File) : File → VCs
  | [] => some []
  | (i,v)::xs => do both (matchSlot ps σ (← r.get i) v) (matchFile ps σ r xs)

def sameRegion : Region → Region → Bool
  | .pure,.pure | .available,.available | .released,.released => true
  | .cell w ..,.cell u .. => decide (w = u)
  | _,_ => false


def Store.cut (x shape : Store) (fixed : Nat) (vary : List Nat) (ps : List APred) (inv : APred) : VCs :=
  if sameRegion x.region shape.region then
    both (matchFile ps (x.sub fixed) x.regs (shape.header vary).regs)
      (emit ps ((x.sub fixed).inst inv))
  else none

section
variable {l : Loc} {s : RawState} {r q : File} {ps : List APred} {σ : Sub}
  (facts : Facts e ps) (good : σ.Good)
include facts good

theorem slot_ok (ok : Pass (matchSlot ps σ x y)) : Val.raw e l x = Val.raw (σ.eval e) l y := by
  have rel : Sub.Rel σ e (σ.eval e) := ⟨fun _ => rfl,fun _ => rfl,good⟩
  cases x <;> cases y <;> try exact False.elim ok.reject
  · rename_i a b
    rw [matchSlot] at ok
    dsimp only at ok
    split at ok
    · rename_i eq
      rw [Val.raw,Val.raw,eq,Algebra.term_eq Sub.law b rel]
    have eq := (equal_ok facts ok).trans (Algebra.term_eq Sub.law b rel)
    rw [Val.raw,Val.raw,← eq,num,num]
    exact congrArg RawVal.word (UInt64.ofNat_toNat (x := UInt64.ofNat (a.eval e))).symm
  · rw [matchSlot] at ok
    split at ok
    · rename_i _ _ _ j same
      rw [Val.raw,Val.raw,same,equal_ok facts ok,Algebra.term_eq Sub.law j rel]
    · exact False.elim ok.reject
  · rfl

theorem file_ok (hr : File.Models e l r f) (ok : Pass (matchFile ps σ r q)) :
    File.Models (σ.eval e) l q f := by
  induction q with
  | nil => intro i v g; contradiction
  | cons ent q ih =>
    obtain ⟨j,w⟩ := ent
    rw [matchFile] at ok
    obtain ⟨v,g,ok⟩ := ok.bind
    intro i u rd
    unfold File.get at rd
    rw [List.lookup_cons] at rd
    split at rd
    · rename_i yes
      have eq := Nat.beq_eq.mp yes
      subst i
      cases rd
      rw [hr g,slot_ok facts good ok.both.1]
    · exact ih ok.both.2 rd

end

theorem Region.rebind {x y : Region} (same : sameRegion x y = true)
    (h : x.Models e l base heap) (r : File) (fixed : Nat) :
    y.header.Models ((Store.sub ⟨r,x⟩ fixed).eval e) l base heap := by
  cases x <;> cases y <;> rw [sameRegion] at same <;> try contradiction <;> try exact h
  all_goals try exact True.intro
  all_goals try exact (show heap = base from h)
  all_goals try exact (show heap.nextLoc = l from h)
  cases of_decide_eq_true same
  exact h

theorem Store.cut_ok {x shape : Store} (h : x.Models e l base s)
    (facts : Facts e ps) (ok : Pass (x.cut shape fixed vary ps inv)) :
    (shape.header vary).Models ((x.sub fixed).eval e) l base s ∧ inv.eval ((x.sub fixed).eval e) := by
  unfold cut at ok
  split at ok
  case isFalse => exact False.elim ok.reject
  rename_i same
  exact ⟨⟨file_ok facts (x.good fixed) h.regs ok.both.1,
    Region.rebind same h.region x.regs fixed⟩,
    (Sub.inst_eval (x.good fixed) inv e).mp (ok.both.2.emit facts).1⟩

def SiteSafe (m : Machine) (plan : DeadArmPlan) (s : RawState) : Prop :=
  s.status = .running → ∀ a ∈ plan, s.funcId = a.funcId → ∀ arms,
    s.expr = .branch a.cond arms → ∀ t, m.types.get a.funcId = some t → ∀ c,
    ∃ y, narrow m.prog t c s a.cond = some (a.liveArm,y)

theorem SiteSafe.other {s : RawState} (pc : s.expr = body)
    (other : ∀ test arms, body ≠ .branch test arms) : SiteSafe m plan s := by
  intro _ a _ _ arms eq
  exact False.elim (other a.cond arms (pc.symm.trans eq))

inductive Target where
  | root
  | frame (caller : RawState) (ds : List VReg) (next : Expr) (post : Assertion)

namespace Target
def Inside (m : Machine) (s : RawState) : Target → Prop
  | root => s.callStack = []
  | frame caller ds next _ =>
    s.callStack = savedFrame caller ds next :: caller.callStack ∧
    s.stackUsed = caller.stackUsed + rawCallFrameOverhead m.prog.wordWidth

def Safe (m : Machine) (plan : DeadArmPlan) (n : Nat) (s : RawState) : Target → Prop
  | root => PrefixSafe m (SiteSafe m plan) n s
  | frame caller ds next post => CallContract m (SiteSafe m plan) caller ds next post n s

variable {m : Machine} {target : Target} {plan : DeadArmPlan} {s : RawState} {n : Nat}

theorem zero (live : SiteSafe m plan s) (inside : target.Inside m s) : target.Safe m plan 0 s := by
  cases target with
  | root => exact PrefixSafe.zero live
  | frame =>
    rw [Inside] at inside
    exact CallContract.exhausted live (by rw [inside.1]; exact Nat.lt_succ_self _)

theorem step (live : SiteSafe m plan s) (running : s.status = .running)
    (inside : target.Inside m s)
    (more : ∀ c, ∃ y, transition m.prog m.types m.mmio m.ext m.limit c s = some y ∧
      target.Safe m plan n y) : target.Safe m plan (n+1) s := by
  cases target with
  | root => exact PrefixSafe.step live running more
  | frame =>
    rw [Inside] at inside
    let after := fun c => (transition m.prog m.types m.mmio m.ext m.limit c s).getD s
    have next (c) : transition m.prog m.types m.mmio m.ext m.limit c s = some (after c) := by
      obtain ⟨y,g,_⟩ := more c
      unfold after
      rw [g]; rfl
    refine CallContract.step live running (by rw [inside.1]; exact Nat.lt_succ_self _)
      after next ?_
    intro c
    obtain ⟨y,g,h⟩ := more c
    rw [Option.some.inj ((next c).symm.trans g)]
    exact h

theorem call (live : SiteSafe m plan s) (running : s.status = .running)
    (inside : target.Inside m s) (typed : m.types.get s.funcId = some t)
    (pc : s.expr = .call dst args cs ds outs sub q next)
    (enterFn : s.stackUsed + rawCallFrameOverhead m.prog.wordWidth ≤ m.limit →
      ∃ y, RawMachine.call m.prog m.ext m.limit s dst args ds next = some y ∧
        CallContract m (SiteSafe m plan) s ds next post n y)
    (cont : ∀ k, k ≤ n → ∀ y, Resumed s ds next y → post y → target.Safe m plan k y) :
    target.Safe m plan (n+1) s := by
  cases target with
  | root =>
    exact PrefixSafe.call live running typed pc (fun _ eq => nomatch eq)
      enterFn (fun _ lt => cont _ (Nat.le_of_lt_succ lt))
  | frame =>
    refine step live running inside ?_
    intro c
    rw [transition,typed,pc]
    dsimp only [Option.bind_eq_bind,Option.bind_some]
    by_cases trap : s.stackUsed + rawCallFrameOverhead m.prog.wordWidth > m.limit
    · exact ⟨_,call_stackTrap trap,CallContract.stopped (fun eq => nomatch eq) (by nofun)⟩
    · obtain ⟨y,go,safe⟩ := enterFn (Nat.le_of_not_gt trap)
      rw [Inside] at inside
      exact ⟨y,go,safe.bind (by rw [inside.1]; exact Nat.lt_succ_self _) cont⟩

theorem loop (inv : Assertion) (start : inv s)
    (body : ∀ k, k ≤ n →
      (∀ j, j < k → ∀ u, inv u → target.Safe m plan j u) →
      ∀ u, inv u → target.Safe m plan k u) : target.Safe m plan n s := by
  cases target with
  | root =>
    refine PrefixSafe.loop inv (fun u hu => ?_) ?_ start
    · exact body 0 (Nat.zero_le _) (fun j lt => False.elim (Nat.not_lt_zero j lt))
        u hu [] (Nat.zero_le _)
    · intro k lt ih
      exact body _ lt (fun _ le u hu => (ih u hu).mono (Nat.le_of_lt_succ le))
  | frame =>
    suffices ∀ k, k ≤ n → ∀ j, j ≤ k → ∀ u, inv u → CallContract m (SiteSafe m plan)
        _ _ _ _ j u from this n (Nat.le_refl _) n (Nat.le_refl _) _ start
    intro k
    induction k with
    | zero =>
      intro _ j le
      rw [Nat.eq_zero_of_le_zero le]
      exact body 0 (Nat.zero_le _) fun i lt => False.elim (Nat.not_lt_zero i lt)
    | succ k ih =>
      intro le j lj
      exact body j (Nat.le_trans lj le) fun i lt =>
        ih (Nat.le_of_succ_le le) i (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le lt lj))
end Target

abbrev Check := Store → List APred → VCs
abbrev Handler := List VReg → Check
abbrev Joins := List (JoinId × Handler)

def missing : Handler := fun _ _ _ => none

def Store.bind (x : Store) (ds rs : List VReg) : Option Store := do
  let r := x.regs
  let out ← r.assign ds (← r.args rs)
  return {x with regs := out}

def useArgs (ds : List VReg) (k : Check) : Handler :=
  fun rs x ps => do k (← x.bind ds rs) ps

def bufferVC (a : Store) (ps : List APred) : List BufSpec → VCs
  | [] => some []
  | b::bs => do
    let .cell w view _ := a.region | none
    let .pointer d i ← a.regs.get b.ptr | none
    if b.bufId ≠ 0 ∨ d ≠ w.byteWidth then none else do
      let n ← a.regs.read b.len
      emit ps (.and (.eq i (.const 0)) (.eq n view.len)) (bufferVC a ps bs)

end VCGen

mutual
def AExpr.bufFree : AExpr → Bool
  | .var _ | .const _ => true
  | .bufLen _ | .bufGet .. => false
  | .add x y | .sub x y | .mul x y => x.bufFree && y.bufFree
  | .divConst x _ | .modConst x _ | .u32Trunc x | .u64Trunc x => x.bufFree
  | .ite p x y => p.bufFree && x.bufFree && y.bufFree
def APred.bufFree : APred → Bool
  | .tt | .ff => true
  | .lt x y | .le x y | .eq x y | .ne x y => x.bufFree && y.bufFree
  | .and p q | .or p q | .imp p q => p.bufFree && q.bufFree
  | .not p => p.bufFree
  | .allRange _ x p => x.bufFree && p.bufFree
end

namespace VCGen
variable {e : AbsEnv}

def Val.bufFree : Val → Bool
  | .scalar x | .pointer _ x => x.bufFree
  | .ghost => true

/-- Drop all occurrences of a dependent binding, including any shadowed
versions. A filtered file must never reveal an older value. -/
def File.keep (r : File) : File :=
  r.filter fun (i,_) => (r.get i).any Val.bufFree

def params (fn : Func) : File :=
  fn.paramVals.map fun (i,t) => (i,match t with
    | .ptr (.bits (.int w) _) .. => .pointer w.byteWidth (.const 0)
    | .isOne .. | .eqPos .. | .ltPos .. | .align .. => .ghost
    | _ => .scalar (.var i))

def mode (t : RawFuncTypes) : List BufSpec → Option Region
  | [] => some .pure
  | [b] => do
    let .ptr (.bits (.int w) _) .. ← t.valTy b.ptr | none
    return .cell w (.input 0) (.bufLen 1)
  | _ => none

def resolve (ctx : Context) (spec : FnSpecAnn) : Option (Func × RawFuncTypes × Region) := do
  let fn ← ctx.prog.lookupFunc? spec.funcId
  if fn.id ≠ spec.funcId then none else do
    let t ← ctx.types.get fn.id
    return (fn,t,← mode t spec.bufs)

def boundTerms : List AExpr → Nat
  | [] => 0
  | x::xs => max (need x) (boundTerms xs)

def boundFacts : List APred → Nat
  | [] => 0
  | p::ps => max (uses p) (boundFacts ps)

def resultAt (xs : List AExpr) (i : Nat) := (listGet xs i).getD (.const 0)

/-- Only formal parameters and scalar results are visible in a postcondition.
Result k has coordinate fn.numVals + k. Unused coordinates denote zero. -/
def postSub (fn : Func) (σ : Sub) (xs : List AExpr) : Sub :=
  ⟨fun i => if i < fn.paramVals.length then σ.vals i else
      if i < fn.numVals then .const 0 else resultAt xs (i - fn.numVals),
    σ.bufs,max σ.fresh (boundTerms xs)⟩

/-- The caller and callee share a layout. Only a singleton pack has a
statically known pointer slot, independent of any discriminant. -/
inductive RetKind where
  | scalar
  | pointer (stride : Nat)
  | ghost

def retKind (p : Prog) : Verify.V → RetKind
  | .ptr (.bits (.int w) _) .. => .pointer w.byteWidth
  | .packSlot pid _ _ j .. =>
    match (p.packs.lookup? pid).map PackDecl.arms with
    | some [arm] =>
      match listGet arm.valTypes j with
      | some (.ptr (.bits (.int w) _) ..) => .pointer w.byteWidth
      | _ => .scalar
    | _ => .scalar
  | .isOne .. | .eqPos .. | .ltPos .. | .align .. => .ghost
  | _ => .scalar

def RetKind.slot (k : RetKind) (x : AExpr) : Val :=
  match k with
  | .pointer d => .pointer d (.const 0)
  | .ghost => .ghost
  | .scalar => .scalar x

def retTemplate (p : Prog) (fn : Func) (xs : List AExpr) : List Val :=
  List.zipWith (fun t x => (retKind p t).slot x) fn.retVals xs

def retRaw (p : Prog) (fn : Func) (l : Loc) (vs : List Nat) : List RawVal :=
  (retTemplate p fn (vs.map AExpr.const)).map (Val.raw ⟨fun _ => 0, fun _ => ⟨0,fun _ => 0⟩⟩ l)

def Val.result : Val → AExpr
  | .scalar x => x
  | _ => .const 0

def checkResults (p : Prog) (ps : List APred) : List Verify.V → List Val → VCs
  | [], [] => some []
  | t::ts, v::vs =>
    let rest := checkResults p ps ts vs
    match retKind p t, v with
    | .scalar, .scalar _ | .ghost, .ghost => rest
    | .pointer d, .pointer k off =>
      if k = d then both (equalVC ps off (.const 0)) rest else none
    | _, _ => none
  | _, _ => none

def returns (p : Prog) (fn : Func) (spec : FnSpecAnn) (region : Region) : Handler :=
  fun rs x ps => do
    if !sameRegion x.region region || rs.length != fn.retVals.length then none else do
      let vs ← x.regs.args rs
      both (checkResults p ps fn.retVals vs)
        (emit ps ((postSub fn (x.sub fn.paramVals.length) (vs.map Val.result)).inst spec.post))

def symbols (n : Nat) : Nat → List AExpr
  | 0 => []
  | k+1 => .var n :: symbols (n+1) k

def nextFresh (fixed : Nat) (x args : Store) (ps : List APred) :=
  max (x.sub fixed).fresh (max (args.sub 0).fresh (boundFacts ps))

def Region.isPure : Region → Bool
  | .pure => true
  | _ => false

/-- If an actual reads the old cell, give its value a separate name
on return. Never reinterpret that read in the new cell. -/
def resumeSub (fn : Func) (region : Region) (args : Store) (n : Nat) : Sub :=
  let σ := args.sub 0
  ⟨fun i => if i < fn.paramVals.length then
      if region.isPure || (σ.vals i).bufFree then σ.vals i else .var (n+i)
    else .const 0,
    (fun i => if region.isPure then .zero (.const 0) else .input i),max σ.fresh (n + fn.paramVals.length)⟩

/-- When returning the active cell, a caller may separate its invariant
as `footprint ∧ frame`. Only the buffer-independent frame can survive
an update. Entirely scalar facts survive unchanged. -/
def returnFact (p : APred) : APred :=
  if p.bufFree then p else
    match p with
    | .and _ frame => frame
    | _ => p

def returnFacts (pure : Bool) (ps : List APred) :=
  if pure then ps else (ps.map returnFact).filter APred.bufFree

def callVC (ctx : Context) (fixed : Nat) (id : FuncId) (rs ds : List VReg)
    (k : Check) : Check := fun x ps => do
  let spec ← ctx.ann.fnSpecs.find? (fun spec => spec.funcId == id)
  let (fn,_,region) ← resolve ctx spec
  let vs ← x.regs.args rs
  let r ← File.assign [] (fn.paramVals.map Prod.fst) vs
  let input : Store := ⟨r,if region.isPure then .pure else x.region⟩
  if !sameRegion input.region region || ds.length != fn.retVals.length then none else do
    let n := nextFresh fixed x input ps
    let xs := symbols (n + fn.paramVals.length) ds.length
    let kept := if region.isPure then x.regs else x.regs.keep
    let out ← kept.assign ds (retTemplate ctx.prog fn xs)
    let after := if region.isPure then x.region else region
    let qs := returnFacts region.isPure ps
    let post := (postSub fn (resumeSub fn region input n) xs).inst spec.post
    both (bufferVC input ps spec.bufs)
      (both (matchFile ps (input.sub 0) r (params fn))
        (emit ps ((input.sub 0).inst spec.pre) (k ⟨out,after⟩ (post::qs))))

def loopVC (ctx : Context) (fid : FuncId) (fixed : Nat) (path : BranchPath) (ds rs : List VReg)
    (body : Handler → Check) : Check := fun x ps => do
  let inv ← ctx.ann.loopInvs.find? fun a => decide (a.funcId = fid ∧ a.path = path)
  let shape ← x.bind ds rs
  let back := useArgs ds fun y qs => y.cut shape fixed ds qs inv.inv
  let head := shape.header ds
  both (shape.cut shape fixed ds ps inv.inv)
    (both (bufferVC head [inv.inv] inv.bufs) (body back head [inv.inv]))

structure Block where
  ctx : Context
  id : FuncId
  slots : RawFuncTypes
  fixed : Nat
  ret : Handler

def stepVC (a : Option Edit) (ps : List APred) (k : Store → VCs) : VCs := do
  let ed ← a
  match ed.goal with
  | .tt => k ed.toStore
  | goal => emit ps goal (k ed.toStore)

mutual
def walk (b : Block) (js : Joins) (back : Handler) (path : BranchPath)
    (body : Expr) (x : Store) (ps : List APred) : VCs :=
  match body with
  | .step op next =>
    stepVC (instr b.ctx.prog b.slots x op) ps fun a =>
      walk b js back (path ++ [0]) next a ps
  | .call dst rs _ ds _ _ _ next =>
    match dst with
    | .direct id => callVC b.ctx b.fixed id rs ds (walk b js back (path ++ [0]) next) x ps
    | _ => none
  | .jp j vs _ _ body next =>
    if (js.lookup j).isSome then none else
    let handler := useArgs (vs.map Prod.fst) (walk b js back (path ++ [0]) body)
    walk b ((j,handler)::js) back (path ++ [1]) next x ps
  | .jmp j rs .. => do (← js.lookup j) rs x ps
  | .loop rs _ _ vs _ _ body =>
    loopVC b.ctx b.id b.fixed path (vs.map Prod.fst) rs
      (fun back => walk b js back (path ++ [0]) body) x ps
  | .contLoop rs .. => back rs x ps
  | .branch test arms =>
    branches b.ctx.prog b.slots x
      (route b.ctx.plan b.id path test ps (walkArms b js back path arms)) test
  | .ret rs .. => b.ret rs x ps
  | .threadJoin .. | .tailCall .. | .exit .. | .trap .. => none
def walkArms (b : Block) (js : Joins) (back : Handler) (path : BranchPath)
    (arms : List Expr) (i : Nat) (a : Store) (ps : List APred)
    (base : Nat := 0) : VCs :=
  match arms,i with
  | [],_ => none
  | arm::_,0 => walk b js back (path ++ [base]) arm a ps
  | _::rest,j+1 => walkArms b js back path rest j a ps (base+1)
end

def checkFn (ctx : Context) (spec : FnSpecAnn) : VCs := do
  let (fn,t,region) ← resolve ctx spec
  walk ⟨ctx,fn.id,t,fn.paramVals.length,returns ctx.prog fn spec region⟩ [] missing [] fn.body
    ⟨params fn,region⟩ [spec.pre]

def checkFns (ctx : Context) : List FnSpecAnn → VCs
  | [] => some []
  | spec::specs => both (checkFn ctx spec) (checkFns ctx specs)

/-- Main has no postcondition. The return registers still have to exist
for the machine transition to succeed. -/
def halt : Handler := fun rs x _ => do
  let _ ← x.regs.args rs
  some []

def start : Store := ⟨[],.available⟩

def erasable : NarrowCond → Nat → Bool
  | .brNz ..,0 | .brLt ..,0 | .brLe ..,0 | .brTakeBytes ..,0 | .brAligned ..,0
  | .brDivLen ..,0 | .brPoolCastPod ..,0 | .brAdj ..,0
  | .brSwitch ..,_ | .brMatch ..,_ | .brOpenPack ..,_
  | .brUnconsLen ..,0 | .brUnconsLen ..,1 | .brHasFeat ..,0 | .brHasFeat ..,1
  | .brLtIdx ..,0 | .brLtIdx ..,1 | .brLtIdx ..,2 => true
  | _,_ => false

theorem erasable_ok (ok : erasable test i = true) : Erasable test i := by
  rw [erasable.eq_def] at ok
  split at ok <;> first | contradiction | constructor

def valid (p : Prog) (a : DeadArmEntry) : Bool := (do
  let f ← p.lookupFunc? a.funcId
  let .branch test arms ← subtree a.path f.body | none
  let _ ← listGet arms a.liveArm
  return decide (test = a.cond) && erasable a.cond a.liveArm : Option Bool).getD false

theorem valid_ok (ok : valid p a = true) : a.Valid p := by
  unfold valid at ok
  generalize eq : (do
    let f ← p.lookupFunc? a.funcId
    let .branch test arms ← subtree a.path f.body | none
    let _ ← listGet arms a.liveArm
    return decide (test = a.cond) && erasable a.cond a.liveArm : Option Bool) = out at ok
  cases out with
  | none => contradiction
  | some yes =>
    change yes = true at ok
    subst yes
    obtain ⟨f,look,eq⟩ := option_bind_some eq
    obtain ⟨body,path,eq⟩ := option_bind_some eq
    cases body <;> try contradiction
    obtain ⟨e,hit,eq⟩ := option_bind_some eq
    have both := Option.some.inj eq
    rw [Bool.and_eq_true] at both
    rw [of_decide_eq_true both.1] at path
    exact ⟨erasable_ok both.2,_,_,e,look,path,hit⟩

theorem all_ok {p : Prog} {plan : DeadArmPlan} (ok : plan.all (valid p) = true) :
    ∀ a ∈ plan, a.Valid p := by
  induction plan with
  | nil => intro a mem; cases mem
  | cons a rest ih =>
    rw [List.all_cons,Bool.and_eq_true] at ok
    intro b mem
    cases mem with
    | head => exact valid_ok ok.1
    | tail _ mem => exact ih ok.2 _ mem

def generate (ctx : Context) : VCs := do
  if ctx.plan.all (valid ctx.prog) then
    let _ ← initRawState ctx.prog [] [] 4096
    let fn ← ctx.prog.lookupFunc? ctx.prog.main
    if fn.paramVals.isEmpty then
      let t ← ctx.types.get fn.id
      both (checkFns ctx ctx.ann.fnSpecs)
        (walk ⟨ctx,fn.id,t,0,halt⟩ [] missing [] fn.body start [])
    else none
  else none

/-! Framing. Only variables below the freshness bound are shared.
A pure call also preserves every buffer and the entire concrete heap. -/
mutual
theorem freeE (x : AExpr) {e f : AbsEnv} (h : ∀ i, e.vals i = f.vals i) (le : x.bufFree = true) :
    x.eval e = x.eval f := by
  cases x with
  | var n => exact h n
  | const => rfl
  | bufLen | bufGet => contradiction
  | modConst x _ | divConst x _ | u32Trunc x | u64Trunc x =>
    rw [AExpr.eval,freeE x h le]; rfl
  | add x y | sub x y | mul x y =>
    rw [AExpr.bufFree,Bool.and_eq_true] at le
    rw [AExpr.eval,freeE x h le.1,freeE y h le.2]; rfl
  | ite p x y =>
    rw [AExpr.bufFree,Bool.and_eq_true,Bool.and_eq_true] at le
    rw [AExpr.eval_ite,AExpr.eval_ite,freeE x h le.1.2,freeE y h le.2]
    split
    · rename_i yes
      exact (ite_eq_left ((freeP p h le.1.1).mp yes)).symm
    · rename_i no
      exact (ite_eq_right (fun v => no ((freeP p h le.1.1).mpr v))).symm
theorem freeP (p : APred) {e f : AbsEnv} (h : ∀ i, e.vals i = f.vals i) (le : p.bufFree = true) :
    p.eval e ↔ p.eval f := by
  cases p <;> try rw [APred.bufFree,Bool.and_eq_true] at le
  case tt | ff => exact Iff.rfl
  case and p q => exact and_congr (freeP p h le.1) (freeP q h le.2)
  case or p q => exact or_congr (freeP p h le.1) (freeP q h le.2)
  case imp p q => exact imp_congr (freeP p h le.1) (freeP q h le.2)
  case not p => exact not_congr (freeP p h le)
  case allRange n x p =>
    rw [APred.eval_allRange,APred.eval_allRange,freeE x h le.1]
    exact forall_congr' fun i => forall_congr' fun _ => freeP p (fun j => by dsimp only [AbsEnv.bind]; rw [h j]) le.2
  case lt x y => change (x.eval e < y.eval e) ↔ _; rw [freeE x h le.1,freeE y h le.2]; exact Iff.rfl
  case le x y => change (x.eval e ≤ y.eval e) ↔ _; rw [freeE x h le.1,freeE y h le.2]; exact Iff.rfl
  case eq x y => change (x.eval e = y.eval e) ↔ _; rw [freeE x h le.1,freeE y h le.2]; exact Iff.rfl
  case ne x y => change (x.eval e ≠ y.eval e) ↔ _; rw [freeE x h le.1,freeE y h le.2]; exact Iff.rfl
end


structure Frame (pure : Bool) (n : Nat) (e f : AbsEnv) : Prop where
  vals : ∀ i < n, f.vals i = e.vals i
  bufs : pure = true → ∀ i, f.bufs i = e.bufs i

namespace Frame

private theorem or_true {a b : Bool} : (a || b) = true ↔ a = true ∨ b = true := by
  cases a
  · exact ⟨Or.inr, fun h => h.elim (by nofun) id⟩
  · exact ⟨fun _ => .inl rfl, fun _ => rfl⟩

variable {pure : Bool} {n : Nat} {f : AbsEnv}

theorem term (h : Frame pure n e f) (x : AExpr) (le : need x ≤ n)
    (keep : pure || x.bufFree) : x.eval f = x.eval e := by
  cases or_true.mp keep with
  | inl hp => exact stable x ⟨h.vals,h.bufs hp⟩ le
  | inr free =>
    exact (freeE x (e := f) (f := ⟨f.vals,e.bufs⟩) (fun _ => rfl) free).trans
      (stable x ⟨h.vals,fun _ => rfl⟩ le)

theorem facts (h : Frame pure n e f) (old : Facts e ps) (le : boundFacts ps ≤ n) :
    Facts f (if pure then ps else ps.filter APred.bufFree) := by
  intro p mem
  have pair : p ∈ ps ∧ (pure || p.bufFree) = true := by
    split at mem
    · rename_i eq; exact ⟨mem,by rw [eq]; rfl⟩
    · obtain ⟨hit,free⟩ := List.mem_filter.mp mem
      exact ⟨hit,or_true.mpr (.inr free)⟩
  have lim : uses p ≤ n := by
    apply Nat.le_trans _ le
    clear old le mem
    obtain ⟨hit,_⟩ := pair
    induction hit with
    | head => exact Nat.le_max_left ..
    | tail _ _ ih => exact Nat.le_trans ih (Nat.le_max_right ..)
  cases or_true.mp pair.2 with
  | inl hp => exact (stableP p ⟨h.vals,h.bufs hp⟩ lim).mpr (old p pair.1)
  | inr free =>
    exact (freeP p (e := f) (f := ⟨f.vals,e.bufs⟩) (fun _ => rfl) free).mpr
      ((stableP p (e := ⟨f.vals,e.bufs⟩) ⟨h.vals,fun _ => rfl⟩ lim).mpr (old p pair.1))

def valBound : Val → Nat
  | .scalar x | .pointer _ x => need x
  | .ghost => 0

theorem file {r : File} (h : Frame pure n e f) (old : r.Models e l regs)
    (le : r.bound ≤ n) :
    File.Models f l (if pure then r else r.keep) regs := by
  intro i v g
  have pair : r.get i = some v ∧ (pure || v.bufFree) = true := by
    split at g
    · rename_i eq; exact ⟨g,by rw [eq]; rfl⟩
    · let test := fun j => (r.get j).any Val.bufFree
      have aux (q : File) (lookup : File.get (q.filter fun a => test a.1) i = some v) :
          q.get i = some v ∧ test i = true := by
        induction q with
        | nil => contradiction
        | cons a q ih =>
          obtain ⟨j,w⟩ := a
          unfold File.get at lookup ⊢
          rw [List.filter_cons] at lookup
          rw [List.lookup_cons]
          split at lookup
          · rename_i yes
            rw [List.lookup_cons] at lookup
            split at lookup <;> rename_i eq
            · cases Nat.beq_eq.mp eq
              exact ⟨lookup,yes⟩
            · exact ih lookup
          · obtain ⟨got,yes⟩ := ih lookup
            split
            · rename_i no eq; cases Nat.beq_eq.mp eq; contradiction
            · exact ⟨got,yes⟩
      obtain ⟨got,yes⟩ := aux r g
      unfold test at yes
      rw [got] at yes
      exact ⟨got,or_true.mpr (.inr yes)⟩
  rw [old pair.1]
  have limit (q : File) (hit : q.get i = some v) :
      valBound v ≤ q.bound := by
    induction q with
    | nil => contradiction
    | cons a q ih =>
      obtain ⟨j,w⟩ := a
      unfold File.get at hit
      rw [List.lookup_cons] at hit
      split at hit
      · cases hit; cases v <;> first | exact Nat.le_max_left .. | exact Nat.zero_le _
      · cases w <;> first | exact ih hit | exact Nat.le_trans (ih hit) (Nat.le_max_right ..)
  have lim := Nat.le_trans (limit r pair.1) le
  cases v with
  | ghost => rfl
  | scalar x | pointer _ x => rw [Val.raw,Val.raw,h.term x lim pair.2]

theorem region {r : Region} (h : Frame true n e f) (old : r.Models e l base heap)
    (le : max (need r.front) r.view.bound ≤ n) : r.Models f l base heap := by
  cases r with
  | cell w v x =>
    have a : Agree n f e := ⟨h.vals,h.bufs rfl⟩
    rw [Region.Models,v.stable_eval a (Nat.max_le.mp le).2,stable x a (Nat.max_le.mp le).1]
    exact old
  | _ => exact old
end Frame


theorem result_bound (xs : List AExpr) (i : Nat) : need (resultAt xs i) ≤ boundTerms xs := by
  induction xs generalizing i with
  | nil => cases i <;> exact Nat.zero_le _
  | cons x xs ih =>
    cases i with
    | zero => exact Nat.le_max_left ..
    | succ i => exact Nat.le_trans (ih i) (Nat.le_max_right ..)

theorem post_good (fn : Func) {σ : Sub} (ok : σ.Good) (xs : List AExpr) :
    (postSub fn σ xs).Good := by
  intro i
  refine ⟨?_,Nat.le_trans (ok i).2 (Nat.le_max_left ..)⟩
  dsimp only [postSub]
  split
  · exact Nat.le_trans (ok i).1 (Nat.le_max_left ..)
  · split
    · exact Nat.zero_le _
    · exact Nat.le_trans (result_bound ..) (Nat.le_max_right ..)

theorem resume_good (fn : Func) (region : Region) (args : Store) (n : Nat) :
    (resumeSub fn region args n).Good := by
  intro i
  dsimp only [resumeSub]
  constructor
  · split
    · rename_i lt
      split
      · exact Nat.le_trans (args.good 0 i).1 (Nat.le_max_left ..)
      · exact Nat.le_trans (Nat.add_lt_add_left lt n) (Nat.le_max_right ..)
    · exact Nat.zero_le _
  · split <;> exact Nat.zero_le _

def postEnv (fn : Func) (input : AbsEnv) (bufs : Nat → AbsBuf) (vs : List Nat) : AbsEnv :=
  ⟨fun i => if i < fn.paramVals.length then input.vals i else
    if i < fn.numVals then 0 else (listGet vs (i-fn.numVals)).getD 0,bufs⟩

theorem post_rel {σ : Sub} {fn : Func} {input : AbsEnv} {bufs : Nat → AbsBuf}
    (good : σ.Good) (value : ∀ i < fn.paramVals.length, (σ.vals i).eval e = input.vals i)
    (heap : ∀ i, (σ.bufs i).eval e = bufs i) (xs : List AExpr) :
    Sub.Rel (postSub fn σ xs) e (postEnv fn input bufs (xs.map (AExpr.eval e))) := by
  refine ⟨fun i => ?_,heap,post_good fn good xs⟩
  dsimp only [postSub,postEnv]
  split
  · exact value i (by assumption)
  split
  · rfl
  generalize i - fn.numVals = j
  induction xs generalizing j with
  | nil => cases j <;> rfl
  | cons x xs ih => cases j with
    | zero => rfl
    | succ j => exact ih j

theorem retRaw_eval (p : Prog) (fn : Func) (e : AbsEnv) (l : Loc) (xs : List AExpr) :
    (retTemplate p fn xs).map (Val.raw e l) = retRaw p fn l (xs.map (AExpr.eval e)) := by
  unfold retRaw retTemplate
  generalize fn.retVals = ts
  induction ts generalizing xs with
  | nil => cases xs <;> rfl
  | cons t ts ih =>
    cases xs with
    | nil => rfl
    | cons x xs =>
      simp only [List.zipWith_cons_cons,List.map_cons,ih]
      cases retKind p t <;> rfl

theorem results_ok {vs : List Val} (facts : Facts e ps)
    (ok : Pass (checkResults p ps ts vs)) (l : Loc) :
    vs.length = ts.length ∧ vs.map (Val.raw e l) =
      (List.zipWith (fun t x => (retKind p t).slot x) ts (vs.map Val.result)).map (Val.raw e l) := by
  induction ts generalizing vs with
  | nil => cases vs with
    | nil => exact ⟨rfl,rfl⟩
    | cons => exact False.elim ok.reject
  | cons t ts ih =>
    cases vs with
    | nil => exact False.elim ok.reject
    | cons v vs =>
      simp only [checkResults,List.map_cons,List.zipWith_cons_cons] at ok ⊢
      generalize retKind p t = k at ok ⊢
      cases k <;> cases v <;> try exact False.elim ok.reject
      · obtain ⟨len,eq⟩ := ih ok
        exact ⟨congrArg Nat.succ len,congrArg (_ :: ·) eq⟩
      · dsimp only at ok
        split at ok
        · rename_i h
          obtain ⟨len,eq⟩ := ih ok.both.2
          refine ⟨congrArg Nat.succ len,?_⟩
          rw [eq,Val.raw,h,equal_ok facts ok.both.1]; rfl
        · exact False.elim ok.reject
      · obtain ⟨len,eq⟩ := ih ok
        exact ⟨congrArg Nat.succ len,congrArg (_ :: ·) eq⟩

theorem can_bind (regs : RegEnv) (ds : List VReg) (vs : List RawVal) (len : vs.length = ds.length) :
    ∃ out, bindVals regs ds vs = some out := by
  induction ds generalizing regs vs with
  | nil => cases vs <;> cases len; exact ⟨_,rfl⟩
  | cons d ds ih =>
    cases vs with
    | nil => contradiction
    | cons v vs => exact ih (regs.insert d v) vs (Nat.succ.inj len)

/-- The postcondition sees scalar coordinates. The frame binds the
corresponding raw words, base pointers and zero slots. -/
def CallPost (p : Prog) (caller : RawState) (ds : List VReg) (l : Loc) (fn : Func) (spec : FnSpecAnn)
    (region : Region) (input : AbsEnv) (after : RawState) : Prop :=
  ∃ (vs : List Nat) (bufs : Nat → AbsBuf),
    vs.length = ds.length ∧ bindVals caller.regs ds (retRaw p fn l vs) = some after.regs ∧
    region.Models ⟨input.vals,bufs⟩ l caller.heap after.heap ∧
    (region.isPure → ∀ i, bufs i = ⟨0,fun _ => 0⟩) ∧
    spec.post.eval (postEnv fn input bufs vs)

def AllContracts (m : Machine) (plan : DeadArmPlan) (ann : LoopAnns) (n : Nat) : Prop :=
  ∀ spec ∈ ann.fnSpecs, ∀ fn t region,
    resolve ⟨m.prog,m.types,plan,ann⟩ spec = some (fn,t,region) →
    ∀ (caller : RawState) ds next regs l input, caller.status = .running →
    ds.length = fn.retVals.length →
    File.Models input l (params fn) regs →
    region.Models input l caller.heap caller.heap → spec.pre.eval input →
    CallContract m (SiteSafe m plan) caller ds next (CallPost m.prog caller ds l fn spec region input)
      n (directEntry m.prog.wordWidth caller ds next fn regs)

theorem resolved {ctx : Context} {spec : FnSpecAnn} {fn : Func}
    (ok : resolve ctx spec = some (fn,t,region)) :
    fn.id = spec.funcId ∧ ctx.prog.lookupFunc? fn.id = some fn ∧ ctx.types.get fn.id = some t ∧
    (region = .pure ∨ ∃ w, region = .cell w (.input 0) (.bufLen 1)) := by
  unfold resolve at ok
  obtain ⟨g,lookup,ok⟩ := option_bind_some ok
  split at ok
  · contradiction
  rename_i eq
  obtain ⟨ty,tyEq,ok⟩ := option_bind_some ok
  obtain ⟨b,mem,ok⟩ := option_bind_some ok
  cases ok
  have id := Decidable.not_not.mp eq
  refine ⟨id,by rw [id]; exact lookup,tyEq,?_⟩
  rw [mode.eq_def] at mem
  split at mem
  · cases mem; exact .inl rfl
  · obtain ⟨v,_,mem⟩ := option_bind_some mem
    split at mem <;> try contradiction
    cases mem; exact .inr ⟨_,rfl⟩
  · contradiction

/-- Extend the scalar environment in two adjacent intervals. The first
names input words read from the old cell, the second names results. -/
def extend (n count : Nat) (e input : AbsEnv) (vs : List Nat) (bufs : Nat → AbsBuf) : AbsEnv :=
  ⟨fun i => if i < n then e.vals i else if i < n+count then input.vals (i-n)
    else (listGet vs (i-(n+count))).getD 0,bufs⟩

theorem symbols_eval (f : AbsEnv) (n : Nat) (vs : List Nat)
    (h : ∀ j < vs.length, f.vals (n+j) = (listGet vs j).getD 0) :
    (symbols n vs.length).map (AExpr.eval f) = vs := by
  induction vs generalizing n with
  | nil => rfl
  | cons v vs ih =>
    rw [List.length_cons,symbols,List.map_cons]
    have eq : AExpr.eval f (.var n) = v := h 0 (Nat.zero_lt_succ _)
    rw [eq,ih _ (by
      intro j lt
      rw [Nat.add_right_comm]
      exact h (j+1) (Nat.succ_lt_succ lt))]


theorem extended {n count : Nat} {e input : AbsEnv} {vs : List Nat} {bufs : Nat → AbsBuf} :
    (symbols (n+count) vs.length).map (AExpr.eval (extend n count e input vs bufs)) = vs := by
  apply symbols_eval
  intro j _
  have ge := Nat.le_add_right (n+count) j
  dsimp only [extend]
  rw [ite_eq_right (Nat.not_lt_of_ge (Nat.le_trans (Nat.le_add_right ..) ge)),
      ite_eq_right (Nat.not_lt_of_ge ge),Nat.add_sub_cancel_left]

structure Scope where
  m : Machine
  plan : DeadArmPlan
  ann : LoopAnns
  fid : FuncId
  base : RawHeap
  fixed : Nat
  inputs : Nat → Nat
  loc : Loc
  target : Target

namespace Scope

def ctx (q : Scope) : Context := ⟨q.m.prog,q.m.types,q.plan,q.ann⟩
def block (q : Scope) (t : RawFuncTypes) (ret : Handler) : Block :=
  ⟨q.ctx,q.fid,t,q.fixed,ret⟩
def safe (q : Scope) (n : Nat) (s : RawState) := q.target.Safe q.m q.plan n s

structure Ready (q : Scope) (s : RawState) : Prop where
  run : s.status = .running
  id : s.funcId = q.fid
  inside : q.target.Inside q.m s
  hw : s.hwStack = []

def Fits (q : Scope) (s : RawState) (x : Store) (ps : List APred) :=
  ∃ e, x.Models e q.loc q.base s ∧ Facts e ps ∧ ∀ i < q.fixed, e.vals i = q.inputs i

def Returns (q : Scope) (ret : Handler) :=
  ∀ s, q.Ready s → ∀ t, q.m.types.get s.funcId = some t →
    ∀ rs caps wit, s.expr = .ret rs caps wit → ∀ x ps, q.Fits s x ps →
    Pass (ret rs x ps) → ∀ n, q.safe n s

abbrev Dest := List VReg × Expr

def Same (js : Joins) (s u : RawState) :=
  ∀ j k, js.lookup j = some k →
    u.joins.find? j = s.joins.find? j ∧ u.joinLoops.find? j = s.joinLoops.find? j

theorem Same.refl (js s) : Same js s s := fun _ _ _ => ⟨rfl,rfl⟩

theorem Same.trans {js a b c} (ab : Same js a b) (bc : Same js b c) : Same js a c :=
  fun j k mem => ⟨(bc j k mem).1.trans (ab j k mem).1,(bc j k mem).2.trans (ab j k mem).2⟩

def Jump (q : Scope) (js : Joins) (s : RawState) (n : Nat) (k : Handler)
    (dest loop : Option Dest) :=
  ∀ i, i < n → ∀ u, q.Ready u → Same js s u → ∀ rs x ps, q.Fits u x ps →
    Pass (k rs x ps) → ∃ d y, dest = some d ∧
      jump {u with loopTarget := loop} d rs = some y ∧ q.safe i y

structure Links (q : Scope) (js : Joins) (back : Handler) (s : RawState) (n : Nat) : Prop where
  joins : ∀ j k, js.lookup j = some k →
    q.Jump js s n k (s.joins.find? j) ((s.joinLoops.find? j).getD none)
  loop : q.Jump js s n back s.loopTarget s.loopTarget
  calls : ∀ i < n, AllContracts q.m q.plan q.ann i

def Sound (q : Scope) (js : Joins) (back : Handler) (body : Expr) (f : Check) :=
  ∀ n s, q.Ready s → s.expr = body → q.Links js back s n →
    ∀ x ps, q.Fits s x ps → Pass (f x ps) → q.safe n s

variable {q : Scope} {n i : Nat} {s u : RawState} {js : Joins} {back : Handler}

theorem Ready.transport (h : q.Ready s) (run : u.status = s.status) (fid : u.funcId = s.funcId)
    (cs : u.callStack = s.callStack) (used : u.stackUsed = s.stackUsed)
    (hw : u.hwStack = s.hwStack) : q.Ready u := by
  refine ⟨run.trans h.run,fid.trans h.id,?_,hw.trans h.hw⟩
  have inside := h.inside
  cases eq : q.target <;> rw [eq] at inside <;> rw [Target.Inside,cs]
  · exact inside
  · rw [used]; exact inside

theorem Links.move (links : q.Links js back s n) (le : i ≤ n)
    (same : Same js s u) (loop : u.loopTarget = s.loopTarget) : q.Links js back u i := by
  constructor
  · intro j k mem
    rw [(same j k mem).1,(same j k mem).2]
    exact fun _ lt _ ready fresh =>
      links.joins j k mem _ (Nat.lt_of_lt_of_le lt le) _ ready (same.trans fresh)
  · rw [loop]
    exact fun _ lt _ ready fresh =>
      links.loop _ (Nat.lt_of_lt_of_le lt le) _ ready (same.trans fresh)

  · exact fun _ lt => links.calls _ (Nat.lt_of_lt_of_le lt le)

theorem jump_bind {x y : Store} (h : q.Fits s x ps) (go : x.bind ds rs = some y)
    (loop : Option Dest) (body : Expr) :
    ∃ regs, jump {s with loopTarget := loop} (ds,body) rs =
        some {s with regs,expr := body,loopTarget := loop} ∧
      q.Fits {s with regs,expr := body,loopTarget := loop} y ps := by
  obtain ⟨e,h,facts,orig⟩ := h
  unfold Store.bind at go
  obtain ⟨vs,g,go⟩ := option_bind_some go
  obtain ⟨r,bd,go⟩ := option_bind_some go
  cases go
  obtain ⟨regs,bound,hr⟩ := h.regs.assign bd
  refine ⟨regs,?_,e,⟨hr,h.region⟩,facts,orig⟩
  rw [jump]
  have rd : values {s with loopTarget := loop} rs = _ := h.regs.values g
  rw [rd,Option.bind_eq_bind,Option.bind_some,RawMachine.bind]
  dsimp only
  rw [bound]; rfl

theorem jump_ok (links : q.Links js back s n)
    (bodyOk : q.Sound js back body check) :
    q.Jump js s n (useArgs ds check) (some (ds,body)) s.loopTarget := by
  intro i lt u ready same rs x ps fits pass
  obtain ⟨y,g,ok⟩ := pass.bind
  obtain ⟨regs,go,fit⟩ := jump_bind fits g s.loopTarget body
  exact ⟨_,_,rfl,go,bodyOk _ _ (ready.transport rfl rfl rfl rfl rfl) rfl
    (links.move (Nat.le_of_lt lt) same rfl) _ _ fit ok⟩

def install (s : RawState) (j : Nat) (ds : List VReg) (body next : Expr) : RawState :=
  {s with joins := s.joins.insert j (ds,body),
          joinLoops := s.joinLoops.insert j s.loopTarget,expr := next}

theorem Links.install (links : q.Links js back s n) (le : i ≤ n)
    (fresh : (js.lookup j).isSome ≠ true) (bodyOk : q.Sound js back body check) :
    q.Links ((j,useArgs ds check)::js) back (install s j ds body next) i := by
  let k := useArgs ds check
  have restrict {v} (h : Same ((j,k)::js) (Scope.install s j ds body next) v) :
      Same js s v := by
    intro b c mem
    have ne : b ≠ j := by
      intro eq
      subst b
      rw [mem] at fresh
      exact fresh rfl
    have miss : (b == j) = false := by
      cases eq : b == j
      · rfl
      · exact False.elim (ne (Nat.beq_eq.mp eq))
    have get : ((j,k)::js).lookup b = some c := by rw [List.lookup_cons,miss]; exact mem
    have hit := h b c get
    dsimp only [Scope.install] at hit
    rw [SortedMap.find?_insert_ne _ _ ne,SortedMap.find?_insert_ne _ _ ne] at hit
    exact hit
  constructor
  · intro b c mem
    rw [List.lookup_cons] at mem
    split at mem
    · rename_i eq
      have bj := Nat.beq_eq.mp eq
      subst b
      cases mem
      dsimp only [Scope.install]
      rw [SortedMap.find?_insert_same,SortedMap.find?_insert_same]
      exact fun _ lt _ ready same => jump_ok links bodyOk _ (Nat.lt_of_lt_of_le lt le)
        _ ready (restrict same)
    · rename_i ne
      have diff : b ≠ j := fun eq => Bool.noConfusion (ne.symm.trans (Nat.beq_eq.mpr eq))
      dsimp only [Scope.install]
      rw [SortedMap.find?_insert_ne _ _ diff,SortedMap.find?_insert_ne _ _ diff]
      exact fun _ lt _ ready same => links.joins b c mem _ (Nat.lt_of_lt_of_le lt le)
        _ ready (restrict same)
  · exact fun _ lt _ ready same => links.loop _ (Nat.lt_of_lt_of_le lt le) _ ready (restrict same)

  · exact fun _ lt => links.calls _ (Nat.lt_of_lt_of_le lt le)

theorem loop_ok (typed : q.m.types.get q.fid = some t)
    (ih : ∀ k, q.Sound js k body (check k)) :
    q.Sound js back (.loop rs caps wit vs cs quant body)
      (loopVC q.ctx q.fid q.fixed path (vs.map Prod.fst) rs check) := by
  intro n s ready pc links x ps fits pass
  have live : SiteSafe q.m q.plan s := SiteSafe.other pc (by nofun)
  cases n with
  | zero => exact Target.zero live ready.inside
  | succ n =>
    unfold loopVC at pass
    obtain ⟨ann,_,pass⟩ := pass.bind
    obtain ⟨shape,g,pass⟩ := pass.bind
    let ds := vs.map Prod.fst
    let header := shape.header ds
    let again := useArgs ds fun y qs => y.cut shape q.fixed ds qs ann.inv
    let dest := some (ds,body)
    let inv := fun u : RawState => q.Ready u ∧ u.expr = body ∧ Same js s u ∧
      u.loopTarget = dest ∧ q.Fits u header [ann.inv]
    have cut {u y qs} (fit : q.Fits u y qs) (ok : Pass (y.cut shape q.fixed ds qs ann.inv)) :
        q.Fits u header [ann.inv] := by
      obtain ⟨e,holds,facts,orig⟩ := fit
      obtain ⟨h,valid⟩ := Store.cut_ok holds facts ok
      refine ⟨_,h,Facts.add (fun _ mem => nomatch mem) valid,?_⟩
      intro i lt
      dsimp only [Store.sub,Sub.eval]
      rw [ite_eq_left lt]
      exact orig i lt
    obtain ⟨regs,go,init⟩ := jump_bind fits g dest body
    refine Target.step live ready.run ready.inside fun choice =>
      ⟨{s with regs,expr := body,loopTarget := dest},?_,?_⟩
    · rw [transition,ready.id,typed,← ready.id,pc]
      dsimp only [Option.bind_eq_bind,Option.bind_some]
      rw [← pc]
      exact go
    refine Target.loop inv ⟨ready.transport rfl rfl rfl rfl rfl,rfl,Same.refl js s,rfl,
      cut init pass.both.1⟩ ?_
    intro k le recLoop u hu
    obtain ⟨r,expr,same,lp,fit⟩ := hu
    refine ih again k u r expr ⟨?_,?_,?_⟩ _ _ fit pass.both.2.both.2
    · intro j f mem
      rw [(same j f mem).1,(same j f mem).2]
      exact fun _ lt _ r' fresh => links.joins j f mem _
        (Nat.lt_succ_of_le (Nat.le_trans (Nat.le_of_lt lt) le)) _ r' (same.trans fresh)
    · rw [lp]
      intro budget lt w valid fresh args y qs model ok
      obtain ⟨z,bind,ok⟩ := ok.bind
      obtain ⟨regs,go,hz⟩ := jump_bind model bind dest body
      exact ⟨_,_,rfl,go,recLoop budget lt _
        ⟨valid.transport rfl rfl rfl rfl rfl,rfl,same.trans fresh,rfl,cut hz ok⟩⟩

    · exact fun _ lt => links.calls _ (Nat.lt_succ_of_le (Nat.le_trans (Nat.le_of_lt lt) le))


def child (m : Machine) (plan : DeadArmPlan) (ann : LoopAnns)
    (caller : RawState) (ds : List VReg) (next : Expr) (l : Loc) (fn : Func) (spec : FnSpecAnn)
    (region : Region) (input : AbsEnv) : Scope :=
  ⟨m,plan,ann,fn.id,caller.heap,fn.paramVals.length,input.vals,l,
   .frame caller ds next (CallPost m.prog caller ds l fn spec region input)⟩

private theorem signature_ok {same : Bool} {n m : Nat}
    (guard : (!same || n != m) ≠ true) : same = true ∧ n = m := by
  cases same
  · exact False.elim (guard rfl)
  · refine ⟨rfl, Nat.eq_of_beq_eq_true ?_⟩
    change (!n.beq m) ≠ true at guard
    cases eq : n.beq m
    · rw [eq] at guard; exact False.elim (guard rfl)
    · rfl

theorem returns_ok {m plan ann caller ds next l fn spec region input}
    (arity : List.length ds = (Func.retVals fn).length)
    (kind : region = Region.pure ∨ ∃ w, region = .cell w (.input 0) (.bufLen 1)) :
    (child m plan ann caller ds next l fn spec region input).Returns (returns m.prog fn spec region) := by
  intro s ready t typed rs caps wit pc x ps fits pass n
  have now : SiteSafe m plan s := SiteSafe.other pc (by nofun)
  cases n with
  | zero => exact Target.zero now ready.inside
  | succ n =>
    obtain ⟨e,model,facts,orig⟩ := fits
    unfold returns at pass
    split at pass
    case isTrue => exact False.elim pass.reject
    rename_i guard
    obtain ⟨same,_⟩ := signature_ok guard
    obtain ⟨vs,g,pass⟩ := pass.bind
    obtain ⟨chk,pass⟩ := pass.both
    let xs := vs.map Val.result
    have vals : values s rs = some (vs.map (Val.raw e l)) := model.regs.values g
    obtain ⟨length,raw⟩ := results_ok facts chk l
    have ar : (xs.map (AExpr.eval e)).length = ds.length :=
      by rw [List.length_map,List.length_map,length,arity]
    obtain ⟨regs,bound⟩ := can_bind caller.regs ds (vs.map (Val.raw e l))
      (by rw [List.length_map,length,arity])
    change _ = (retTemplate m.prog fn xs).map (Val.raw e l) at raw
    rw [raw,retRaw_eval] at vals bound
    let σ := x.sub fn.paramVals.length
    let bufs := (σ.eval e).bufs
    have rel := post_rel (fn := fn) (input := input) (bufs := bufs) (e := e)
      (x.good fn.paramVals.length) (by
        intro i lt
        dsimp only [Store.sub]; rw [ite_eq_left lt]; exact orig i lt) (fun _ => rfl) xs
    have post := (Algebra.pred_eq Sub.law spec.post rel).mp (pass.emit facts).1
    have inside := ready.inside
    dsimp only [child,Target.Inside] at inside
    refine CallContract.ret (m := m) now ready.run typed pc vals ready.hw inside.1 inside.2 bound
      ⟨_,bufs,ar,bound,?_,?_,post⟩
    · have h := Region.rebind same model.region x.regs fn.paramVals.length
      rcases kind with rfl | ⟨_,rfl⟩ <;> exact h
    · intro pure i
      unfold bufs σ
      dsimp only [Sub.eval,Store.sub]
      generalize x.region = v at same ⊢
      cases region <;> try contradiction
      cases v <;> try contradiction
      split <;> rfl

private theorem resume_facts {f : AbsEnv} {pure : Bool} {n : Nat}
    (frame : Frame pure n e f) (facts : Facts e ps) (lim : boundFacts ps ≤ n) :
    Facts f (returnFacts pure ps) := by
  cases pure
  · have old : Facts e (ps.map returnFact) := by
      intro p hp
      obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
      have h := facts q hq
      unfold returnFact
      split
      · exact h
      · cases q <;> first | exact h | exact h.2
    have le : boundFacts (ps.map returnFact) ≤ boundFacts ps := by
      clear old facts lim
      induction ps with
      | nil => exact Nat.le_refl _
      | cons p ps ih =>
        apply Nat.max_le.mpr
        refine ⟨Nat.le_trans ?_ (Nat.le_max_left ..), Nat.le_trans ih (Nat.le_max_right ..)⟩
        unfold returnFact
        split
        · exact Nat.le_refl _
        · cases p <;> first | exact Nat.le_refl _ | exact Nat.le_max_right ..
    exact frame.facts old (Nat.le_trans le lim)
  · exact frame.facts facts lim

theorem resume_ok {x args : Store} {fn : Func} {spec : FnSpecAnn} {region : Region}
    {out : File} {ds : List VReg} {after : RawState}
    (kind : region = Region.pure ∨ ∃ w, region = .cell w (.input 0) (.bufLen 1))
    (fits : x.Models e q.loc q.base s) (facts : Facts e ps)
    (orig : ∀ i < q.fixed, e.vals i = q.inputs i)
    (post : CallPost q.m.prog s ds q.loc fn spec region ((args.sub 0).eval e) after)
    (bound : let n := nextFresh q.fixed x args ps
             let xs := symbols (n + fn.paramVals.length) ds.length
             File.assign (if region.isPure then x.regs else x.regs.keep) ds
               (retTemplate q.m.prog fn xs) = some out) :
    let n := nextFresh q.fixed x args ps
    let xs := symbols (n + fn.paramVals.length) ds.length
    let post := (postSub fn (resumeSub fn region args n) xs).inst spec.post
    q.Fits after ⟨out,if region.isPure then x.region else region⟩
      (post :: returnFacts region.isPure ps) := by
  obtain ⟨vs,bufs,len,bind,mem,empty,valid⟩ := post
  let n := nextFresh q.fixed x args ps
  let input := (args.sub 0).eval e
  let f := extend n fn.paramVals.length e input vs (if region.isPure then e.bufs else bufs)
  have frame : Frame region.isPure n e f :=
    ⟨fun _ lt => ite_eq_left lt,fun hp _ => by dsimp only [f,extend]; rw [ite_eq_left hp]⟩
  have limits : (x.sub q.fixed).fresh ≤ n ∧
      (args.sub 0).fresh ≤ n ∧ boundFacts ps ≤ n :=
    ⟨Nat.le_max_left ..,Nat.le_trans (Nat.le_max_left ..) (Nat.le_max_right ..),
      Nat.le_trans (Nat.le_max_right ..) (Nat.le_max_right ..)⟩
  have small : q.fixed ≤ n ∧ x.regs.bound ≤ n ∧
      max (need x.region.front) x.region.view.bound ≤ n :=
    ⟨(Nat.max_le.mp limits.1).1,Nat.max_le.mp (Nat.max_le.mp limits.1).2⟩
  let xs := symbols (n + fn.paramVals.length) ds.length
  have vals : xs.map (AExpr.eval f) = vs := by
    unfold xs; rw [← len]; exact extended
  have rel := post_rel (fn := fn) (input := input) (bufs := bufs) (e := f)
    (resume_good fn region args n) (by
      intro i lt
      dsimp only [resumeSub]
      rw [ite_eq_left lt]
      split
      · rename_i keep
        exact frame.term _ (Nat.le_trans ((args.good 0) i).1 limits.2.1) keep
      · change f.vals (n+i) = _
        dsimp only [f,extend]
        rw [ite_eq_right (Nat.not_lt_of_ge (Nat.le_add_right ..)),
          ite_eq_left (Nat.add_lt_add_left lt n),Nat.add_sub_cancel_left]) (by
      intro i
      dsimp only [resumeSub]
      split
      · exact (empty (by assumption) i).symm
      · rename_i hp
        change f.bufs i = _
        dsimp only [f,extend]
        rw [ite_eq_right hp]) xs
  have hp := (Algebra.pred_eq Sub.law spec.post rel).mpr (by rw [vals]; exact valid)
  obtain ⟨regs,g,model⟩ := (frame.file fits.regs small.2.1).assign bound
  have actual : (retTemplate q.m.prog fn xs).map (Val.raw f q.loc) = retRaw q.m.prog fn q.loc vs := by
    rw [retRaw_eval,vals]
  rw [actual,bind] at g
  cases g
  refine ⟨f,⟨model,?_⟩,(resume_facts frame facts limits.2.2).add hp,fun i lt =>
    (frame.vals i (Nat.lt_of_lt_of_le lt small.1)).trans (orig i lt)⟩
  rcases kind with rfl | ⟨w,rfl⟩
  · have eq : after.heap = s.heap := mem
    rw [eq]; exact frame.region fits.region small.2.2
  · exact mem

theorem guard_ok {b : Bool} (h : Pass (if b then none else o)) : b ≠ true ∧ Pass o := by
  split at h
  · exact False.elim h.reject
  · exact ⟨by assumption,h⟩

theorem call_ok {id : FuncId} (typed : q.m.types.get q.fid = some t)
    (ih : q.Sound js back next k) :
    q.Sound js back (.call (.direct id) rs cs ds outs sub quant next)
      (callVC q.ctx q.fixed id rs ds k) := by
  intro n s ready pc links x ps fits pass
  have live : SiteSafe q.m q.plan s := SiteSafe.other pc (by nofun)
  cases n with
  | zero => exact Target.zero live ready.inside
  | succ n =>
    unfold callVC at pass
    obtain ⟨spec,hit,pass⟩ := pass.bind
    obtain ⟨⟨fn,t',region⟩,found,pass⟩ := pass.bind
    obtain ⟨fid,lookup,_,kind⟩ := resolved found
    have mem := List.mem_of_find?_eq_some hit
    have foundId := List.find?_some hit
    have eq : fn.id = id := fid.trans (Nat.beq_eq.mp foundId)
    rw [← eq] at pc
    dsimp only at pass
    obtain ⟨vs,g,pass⟩ := pass.bind
    obtain ⟨r,bd,pass⟩ := pass.bind
    let input : Store := ⟨r,if region.isPure then .pure else x.region⟩
    obtain ⟨guard,pass⟩ := guard_ok pass
    obtain ⟨same,ar⟩ := signature_ok guard
    obtain ⟨out,bound,pass⟩ := pass.bind
    obtain ⟨e,model,facts,orig⟩ := fits
    obtain ⟨chk,cont⟩ := pass.both.2.both
    obtain ⟨pre,rest⟩ := cont.emit facts
    let init := (input.sub 0).eval e
    refine Target.call (post := CallPost q.m.prog s ds q.loc fn spec region init) live ready.run
      ready.inside (by rw [ready.id]; exact typed) pc ?_ ?_
    · intro space
      have empty : File.Models e q.loc [] .empty := by intro i v h; contradiction
      obtain ⟨regs,args,hr⟩ := empty.assign bd
      refine ⟨_,call_direct (m := q.m) (fn := fn) space (model.regs.values g) lookup args,?_⟩
      refine links.calls n (Nat.lt_succ_self _) spec mem fn t' region found s ds next regs
        q.loc init ready.run ar (file_ok facts (input.good 0) hr chk) ?_
          ((Sub.inst_eval (input.good 0) spec.pre e).mp pre)
      rcases kind with rfl | ⟨w,rfl⟩
      · rfl
      · have h := Region.rebind same (show input.region.Models e q.loc q.base s.heap from
            model.region) r 0
        exact h
    · intro budget le after resumed post
      have sameCtl : Same js s after := by
        intro j _ _
        rw [resumed.joins,resumed.joinLoops]
        exact ⟨rfl,rfl⟩
      exact ih budget after (ready.transport (resumed.running.trans ready.run.symm)
        resumed.funcId resumed.callStack resumed.stackUsed resumed.hwStack) resumed.expr
        (links.move (Nat.le_succ_of_le le) sameCtl resumed.loopTarget) _ _
        (resume_ok (args := input) kind model facts orig post bound) rest

def Tree (q : Scope) (t : RawFuncTypes) (ret : Handler) (body : Expr) :=
  ∀ js back path, q.Sound js back body (walk (q.block t ret) js back path body)

def Forest (q : Scope) (t : RawFuncTypes) (ret : Handler) (arms : List Expr) :=
  ∀ js back path i a ps base,
    Pass (walkArms (q.block t ret) js back path arms i a ps base) →
    ∃ arm sub, listGet arms i = some arm ∧
      q.Sound js back arm sub ∧ Pass (sub a ps)

theorem branch_ok (typed : q.m.types.get q.fid = some t)
    (ih : q.Forest t ret arms) : q.Tree t ret (.branch test arms) := by
  intro js back path n s ready pc links x ps fits pass
  change Pass (branches q.m.prog t x
    (route q.plan q.fid path test ps (walkArms (q.block t ret) js back path arms)) test) at pass
  obtain ⟨e,model,facts,orig⟩ := fits
  have landed (c : RawChoice) := branches_ok (c := c) model pass
  have live : SiteSafe q.m q.plan s := by
    intro _ a mem fid es eq u ty c
    rw [pc] at eq
    obtain ⟨rfl,rfl⟩ := Expr.branch.inj eq
    have id := fid.symm.trans ready.id
    rw [id,typed] at ty
    cases ty
    obtain ⟨i,_,_,_,_,_,go,_,hp,ok⟩ := landed c
    have pick := (route_ok facts hp ok).1
    rw [want_ok pick mem id rfl]
    exact ⟨_,go⟩
  cases n with
  | zero => exact Target.zero live ready.inside
  | succ n =>
    refine Target.step live ready.run ready.inside ?_
    intro c
    obtain ⟨i,regs,heap,nextAddr,a,pred,go,ha,hp,ok⟩ := landed c
    obtain ⟨arm,check,get,cert,pass⟩ := ih _ _ _ _ _ _ _ (route_ok facts hp ok).2
    refine ⟨{s with regs,heap,nextAddr,expr := arm},?_,cert n _
      (ready.transport rfl rfl rfl rfl rfl) rfl
      (links.move (Nat.le_succ _) (Same.refl js s) rfl) a _
      ⟨e,⟨ha.regs,ha.region⟩,facts.add hp,orig⟩ pass⟩
    change narrow q.m.prog t c s test = _ at go
    rw [transition,ready.id,typed,← ready.id,pc]
    dsimp only [Option.bind_eq_bind,Option.bind_some]
    rw [go,Option.bind_some,get]; rfl

theorem step_ok (typed : q.m.types.get q.fid = some t)
    (ih : q.Tree t ret next) : q.Tree t ret (.step op next) := by
  intro js back path n s ready pc links x ps fits pass
  have live : SiteSafe q.m q.plan s := SiteSafe.other pc (by nofun)
  cases n with
  | zero => exact Target.zero live ready.inside
  | succ n =>
    change Pass (stepVC (instr q.m.prog t x op) ps fun a =>
      walk (q.block t ret) js back (path ++ [0]) next a ps) at pass
    obtain ⟨ed,g,pass⟩ := pass.bind
    obtain ⟨e,model,facts,orig⟩ := fits
    have parts : ed.goal.eval e ∧ Pass (walk (q.block t ret) js back (path ++ [0]) next
        ed.toStore ps) := by
      split at pass
      · rename_i eq; rw [eq]; exact ⟨True.intro,pass⟩
      · exact pass.emit facts
    refine Target.step live ready.run ready.inside ?_
    intro c
    obtain ⟨regs,heap,go,hr,mem⟩ := instr_ok (m := q.m) (t := t) (c := c) model g parts.1
    refine ⟨{s with regs,heap,expr := next},?_,ih js back _ n _
      (ready.transport rfl rfl rfl rfl rfl) rfl
      (links.move (Nat.le_succ _) (Same.refl js s) rfl) ed.toStore ps
      ⟨e,⟨hr,mem⟩,facts,orig⟩ parts.2⟩
    rw [transition,ready.id,typed,← ready.id,pc]
    dsimp only [Option.bind_eq_bind,Option.bind_some]
    cases op <;> dsimp only [liftInstr] at go ⊢ <;> rw [go] <;> rfl

theorem tree_ok (typed : q.m.types.get q.fid = some t)
    (returns : q.Returns ret) (body : Expr) : q.Tree t ret body := by
  induction body using Expr.rec (motive_2 := q.Forest t ret)
  case nil =>
    intro js back path i a ps base pass
    exact False.elim pass.reject
  case cons head tail ih rest =>
    intro js back path i a ps base pass
    cases i with
    | zero => exact ⟨head,_,rfl,ih js back (path ++ [base]),pass⟩
    | succ i => exact rest js back path i a ps (base+1) pass
  case step op next ih => exact step_ok typed ih
  case branch test arms ih => exact branch_ok typed ih
  case call dst rs cs ds outs sub quant next ih =>
    cases dst with
    | direct id =>
      intro js back path
      exact call_ok (id := id) typed (ih js back (path ++ [0]))
    | _ =>
      intro js back path n s ready pc links x ps fits pass
      exact False.elim pass.reject
  case loop rs cs wit vs ks quant body ih =>
    intro js back path
    exact loop_ok (path := path) (check := fun k =>
      walk (q.block t ret) js k (path ++ [0]) body) typed (fun k => ih js k (path ++ [0]))
  case ret rs cs wit =>
    intro js back path n s ready pc links x ps fits pass
    exact returns s ready t (by rw [ready.id]; exact typed) rs cs wit pc x ps fits pass n
  case jp j vs cs quant body next left right =>
    intro js back path n s ready pc links x ps fits pass
    have live : SiteSafe q.m q.plan s := SiteSafe.other pc (by nofun)
    cases n with
    | zero => exact Target.zero live ready.inside
    | succ n =>
      let handler := useArgs (vs.map Prod.fst) (walk (q.block t ret) js back (path ++ [0]) body)
      change Pass (if (js.lookup j).isSome then none else
        walk (q.block t ret) ((j,handler)::js) back (path ++ [1]) next x ps) at pass
      split at pass
      case isTrue => exact False.elim pass.reject
      rename_i fresh
      refine Target.step live ready.run ready.inside fun c =>
        ⟨install s j (vs.map Prod.fst) body next,?_,right _ back (path ++ [1]) n _
          (ready.transport rfl rfl rfl rfl rfl) rfl
          (links.install (Nat.le_succ _) fresh (left js back (path ++ [0]))) x ps ?_ pass⟩
      · rw [transition,ready.id,typed,← ready.id,pc]; rfl
      · obtain ⟨e,model,facts,orig⟩ := fits
        exact ⟨e,⟨model.regs,model.region⟩,facts,orig⟩
  case jmp j rs caps wit =>
    intro js back path n s ready pc links x ps fits pass
    have live : SiteSafe q.m q.plan s := SiteSafe.other pc (by nofun)
    cases n with
    | zero => exact Target.zero live ready.inside
    | succ n =>
      change Pass (do (← js.lookup j) rs x ps) at pass
      obtain ⟨k,get,pass⟩ := pass.bind
      obtain ⟨d,y,found,go,safe⟩ := links.joins j k get n (Nat.lt_succ_self _)
        s ready (Same.refl js s) rs x ps fits pass
      refine Target.step live ready.run ready.inside fun c => ⟨y,?_,safe⟩
      rw [transition,ready.id,typed,← ready.id,pc]
      dsimp only [Option.bind_eq_bind,Option.bind_some]
      rw [found,Option.bind_some,← pc]
      exact go
  case contLoop rs caps wit =>
    intro js back path n s ready pc links x ps fits pass
    have live : SiteSafe q.m q.plan s := SiteSafe.other pc (by nofun)
    cases n with
    | zero => exact Target.zero live ready.inside
    | succ n =>
      obtain ⟨d,y,found,go,safe⟩ := links.loop n (Nat.lt_succ_self _)
        s ready (Same.refl js s) rs x ps fits pass
      refine Target.step live ready.run ready.inside fun c => ⟨y,?_,safe⟩
      rw [transition,ready.id,typed,← ready.id,pc]
      dsimp only [Option.bind_eq_bind,Option.bind_some]
      rw [found,Option.bind_some]
      exact go
  all_goals
    intro js back path n s ready pc links x ps fits pass
    exact False.elim pass.reject

theorem halt_ok (root : q.target = .root) : q.Returns halt := by
  intro s ready t typed rs caps wit pc x ps fits pass n
  have inside := ready.inside
  unfold safe
  rw [root,Target.Safe]
  rw [root,Target.Inside] at inside
  obtain ⟨e,model,_⟩ := fits
  obtain ⟨vs,g,_⟩ := pass.bind
  have live : SiteSafe q.m q.plan s := SiteSafe.other pc (by nofun)
  intro cs _
  cases cs with
  | nil => exact live
  | cons c cs =>
    exact WP.halt ready.run typed pc (model.regs.values g) ready.hw inside (by nofun)

theorem initialLinks (calls : ∀ i < n, AllContracts q.m q.plan q.ann i) :
    q.Links [] missing s n := by
  refine ⟨?_,?_,calls⟩
  · intro j k hit; contradiction
  · intro i lt u r same rs y qs fit rejected
    exact False.elim rejected.reject
end Scope

theorem checked_mem {ctx : Context} (ok : Pass (checkFns ctx specs)) (mem : spec ∈ specs) :
    Pass (checkFn ctx spec) := by
  induction mem with
  | head => exact ok.both.1
  | tail _ _ ih => exact ih ok.both.2

/-- Each call spends a step before the recursive hypothesis is used.
At zero fuel the body still checks the current site, even when it
starts with a branch. No acyclicity hypothesis enters this argument. -/
theorem contracts {m : Machine} (ok : Pass (checkFns ⟨m.prog,m.types,plan,ann⟩ ann.fnSpecs))
    (n : Nat) : AllContracts m plan ann n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro spec mem fn t region found caller ds next regs l input running ar model heap pre
    have chk := checked_mem ok mem
    unfold checkFn at chk
    rw [found,Option.bind_eq_bind,Option.bind_some] at chk
    let q := Scope.child m plan ann caller ds next l fn spec region input
    have typed : q.m.types.get q.fid = some t := (resolved found).2.2.1
    have ret : q.Returns (returns m.prog fn spec region) := Scope.returns_ok ar (resolved found).2.2.2
    exact Scope.tree_ok typed ret fn.body [] missing [] n
      (directEntry m.prog.wordWidth caller ds next fn regs)
      ⟨running,rfl,And.intro rfl rfl,rfl⟩ rfl (Scope.initialLinks ih)
      ⟨params fn,region⟩ [spec.pre]
      ⟨input,⟨model,heap⟩,Facts.add (fun _ mem => nomatch mem) pre,fun _ _ => rfl⟩ chk

theorem safe_entry {m : Machine} (lookup : m.prog.lookupFunc? m.prog.main = some fn)
    (empty : fn.paramVals.isEmpty = true)
    (typed : m.types.get fn.id = some t)
    (ok : Pass (both (checkFns ⟨m.prog,m.types,plan,ann⟩ ann.fnSpecs)
      (walk ⟨⟨m.prog,m.types,plan,ann⟩,fn.id,t,0,halt⟩ [] missing [] fn.body start [])))
    (entry : EntryCaps m s) : PrefixSafe m (SiteSafe m plan) n s := by
  obtain ⟨args,code,addr,caps,h⟩ := entry
  cases init : initRawState m.prog args code addr <;> rw [init] at h <;> cases h
  unfold initRawState at init
  obtain ⟨_,_,init⟩ := option_bind_some init
  rw [lookup,Option.bind_eq_bind,Option.bind_some] at init
  obtain ⟨heap,_,init⟩ := option_bind_some init
  have noArgs : fn.paramVals = [] := by cases eq : fn.paramVals <;> rw [eq] at empty <;> first | contradiction | rfl
  rw [noArgs] at init
  cases args <;> try contradiction
  cases init
  let q : Scope := ⟨m,plan,ann,fn.id,heap,0,fun _ => 0,heap.nextLoc,.root⟩
  let e : AbsEnv := ⟨fun _ => 0,fun _ => ⟨0,fun _ => 0⟩⟩
  refine Scope.tree_ok (q := q) typed (Scope.halt_ok rfl) fn.body [] missing [] n _
    ⟨rfl,rfl,rfl,rfl⟩ rfl (Scope.initialLinks (fun i _ => contracts ok.both.1 i))
    start [] ⟨e,⟨by intro i v g; contradiction,rfl⟩,(fun _ mem => nomatch mem),
      fun i lt => False.elim (Nat.not_lt_zero i lt)⟩ ok.both.2

theorem cert {m : Machine} (ver : verifyProg m.prog = .ok ())
    (built : RawProgTypes.build m.prog = some m.types)
    (ok : Pass (generate ⟨m.prog,m.types,plan,ann⟩)) :
    (∃ s, EntryCaps m s) ∧ DeadArmCert m plan (EntryCaps m) := by
  unfold generate at ok
  split at ok
  case isFalse => exact False.elim ok.reject
  rename_i sites
  obtain ⟨s,init,ok⟩ := ok.bind
  obtain ⟨fn,lookup,ok⟩ := ok.bind
  split at ok
  case isFalse => exact False.elim ok.reject
  rename_i empty
  obtain ⟨_,ty,ok⟩ := ok.bind
  refine ⟨⟨_,EntryCaps.of_initRawState init⟩,ver,built,all_ok sites,?_⟩
  intro a mem z reached running fid _ arms branch t typed c
  obtain ⟨u,cs,entry,rfl⟩ := reached
  have safe : SiteSafe m plan (m.run cs u) :=
    safe_entry (ann := ann) lookup empty ty ok entry cs (Nat.le_refl _)
  rw [← run_empty (z := {raw := u})] at safe
  exact safe running a mem fid arms branch t typed c

end VCGen

def checkDeadArmVCs (p : Prog) (types : RawProgTypes) (plan : DeadArmPlan) (ann : LoopAnns) :
    Option (List ArithVC) := VCGen.generate ⟨p,types,plan,ann⟩

theorem vcgen_sound (p : Prog) (types : RawProgTypes) (plan : DeadArmPlan) (ann : LoopAnns)
    (vcs : List ArithVC)
    (hsolo : Solo.Program p) (hnoext : p.hasExtern = false)
    (hver : verifyProg p = .ok ()) (hbuild : RawProgTypes.build p = some types)
    (hcheck : checkDeadArmVCs p types plan ann = some vcs)
    (hvcs : ∀ vc ∈ vcs, vc.Holds) :
    ClosedDeadArmBundle p (plan.map fun a => (a.funcId, a.path, a.liveArm)) := by
  refine ⟨hsolo,hnoext,types,plan,rfl,?_⟩
  intro mmio limit
  exact VCGen.cert (m := ⟨p,types,mmio,noRawExtern,limit⟩) (ann := ann) hver hbuild
    ⟨vcs,hcheck,hvcs⟩

end LambekProof
