import LambekX86Proof.ValMachCompareType
import LambekX86Proof.ValMachSplitIndex

/-! Source ordering, lengths and register bounds for the three-way
index split. The common machine block computes a wrapping subtraction
on equality, where the source exposes no remainder. -/
namespace LambekX86Proof.ValMach
open LambekSpec LambekBackend
open LambekBackend.ValMach (Ctx)

variable {p : Prog} {x y : Verify.Ctx} {env : Verify.Env} {f : Func}
  {es : List Expr} {i j n a b pre one post rem k : Nat} {r out : RawState} {c : Ctx}
  {u v w : UInt64}

theorem Typed.bothBounds (typed : Typed p r c env f x)
    (pc : r.expr = .branch (.brLtIdx i j n a b pre one post rem) es)
    (left : RawMachine.word r i = some u) (right : RawMachine.word r j = some v)
    (len : RawMachine.word r n = some w) : u.toNat < w.toNat ∧ v.toNat < w.toNat := by
  obtain ⟨_,ok⟩ := typed.checked
  rw [pc,Verify.verifyExpr] at ok
  obtain ⟨⟨_,_⟩,nar,_⟩ := option_bind_some ok
  obtain ⟨stride,lo,hi,tn,ti,tj,_⟩ := compareType nar
  suffices ∀ h z, x.val h = some (.idx stride lo hi) → RawMachine.word r h = some z →
      z.toNat < w.toNat from ⟨this _ _ ti left,this _ _ tj right⟩
  intro h z ti cut
  obtain ⟨_,_,_,sat⟩ := typed.sat
  obtain ⟨v,hv,sv⟩ := sat _ _ ti
  obtain ⟨u,hu,su⟩ := sat _ _ tn
  rw [RawMachine.word,hv] at cut
  rw [RawMachine.word,hu] at len
  cases u <;> try contradiction
  cases v <;> try contradiction
  cases cut
  cases len
  obtain ⟨count,⟨b,hb,last,pos,_⟩,le⟩ := sv
  obtain ⟨_,first,last',_,_⟩ := su
  cases Option.some.inj (first.symm.trans hb)
  have same := Nat.eq_of_mul_eq_mul_left pos
    (Nat.add_left_cancel (Option.some.inj (last'.symm.trans last)))
  subst count
  exact le

def cmpIndex (u v : UInt64) := if u.toNat < v.toNat then 0 else if u.toNat == v.toNat then 1 else 2
def lowerIndex (u v : UInt64) := UInt64.ofNat (min u.toNat v.toNat)
def upperIndex (u v : UInt64) := UInt64.ofNat (max u.toNat v.toNat)
def difference (u v : UInt64) := evalAluOp .sub .u64 v u
def residual (u v : UInt64) := evalAluOp .sub .u64 (difference u v) 1

theorem residualEq (lt : u.toNat < v.toNat) :
    residual u v = UInt64.ofNat (v.toNat - u.toNat - 1) := by
  have eq : difference u v = UInt64.ofNat (v.toNat - u.toNat) := by
    rw [difference,subWord (Nat.le_of_lt lt),UInt64.ofNat_toNat]
  have size : (difference u v).toNat = v.toNat - u.toNat := by
    rw [eq,uint64_toNat_ofNat_lt (Nat.lt_of_le_of_lt (Nat.sub_le ..) v.toNat_lt)]
  rw [residual,← size,subWord (by omega : 1 ≤ (difference u v).toNat)]
  rfl

theorem sorted (u v : UInt64) :
    let flag := evalAluOp .lt .u64 u v
    lowerIndex u v = evalSelect .u64 flag u v ∧ upperIndex u v = evalSelect .u64 flag v u := by
  have test : evalAluOp .lt .u64 u v = if u.toNat < v.toNat then 1 else 0 := by
    change UInt64.ofNat ((if u.toNat % 2^64 < v.toNat % 2^64 then 1 else 0) % 2^64) = _
    rw [Nat.mod_eq_of_lt u.toNat_lt,Nat.mod_eq_of_lt v.toNat_lt]
    split <;> rfl
  by_cases lt : u.toNat < v.toNat
  · simp [lowerIndex,upperIndex,test,lt,Nat.min_eq_left (Nat.le_of_lt lt),
      Nat.max_eq_right (Nat.le_of_lt lt),evalSelect,IntWidth.trunc64_u64]
  simp [lowerIndex,upperIndex,test,lt,Nat.min_eq_right (Nat.le_of_not_gt lt),
    Nat.max_eq_left (Nat.le_of_not_gt lt),evalSelect,IntWidth.trunc64_u64]

def fullResult (r : RawState) (u v w : UInt64) (pre one post rem : Nat) :=
  RawMachine.put (idxResult r u w pre one post) rem (.word (residual u v))

theorem cmpRun (left : RawMachine.word r i = some u) (right : RawMachine.word r j = some v)
    (len : RawMachine.word r n = some w)
    (nar : RawMachine.narrow p c.ft {} r (.brLtIdx i j n a b pre one post rem) = some (k,out)) :
    k = cmpIndex u v ∧
    ((k = 0 ∧ u.toNat < v.toNat ∧ out = fullResult r u v w pre one post rem) ∨
     (k = 1 ∧ u = v ∧ out = idxResult r u w pre one post) ∨
     (k = 2 ∧ v.toNat < u.toNat ∧ out = fullResult r v u w pre one post rem)) := by
  simp only [RawMachine.narrow,left,right,len,Option.bind_eq_bind,Option.bind_some] at nar
  rcases Nat.lt_trichotomy u.toNat v.toNat with lt|eq|gt
  · simp only [Nat.min_eq_left (Nat.le_of_lt lt),Nat.max_eq_right (Nat.le_of_lt lt),
      splitIndex_eq,Option.bind_some,show (u.toNat == v.toNat) = false by simp [Nat.ne_of_lt lt],
      Bool.false_eq_true,↓reduceIte,lt] at nar
    cases nar
    exact ⟨by simp [cmpIndex,lt],.inl ⟨rfl,lt,by rw [fullResult,residualEq lt]; rfl⟩⟩
  · cases UInt64.toNat_inj.mp eq
    simp only [Nat.min_self,splitIndex_eq,Option.bind_some,beq_self_eq_true,↓reduceIte] at nar
    cases nar
    exact ⟨by simp [cmpIndex],.inr (.inl ⟨rfl,rfl,rfl⟩)⟩
  have ne := Nat.ne_of_gt gt
  have no := Nat.not_lt_of_ge (Nat.le_of_lt gt)
  simp only [Nat.min_eq_right (Nat.le_of_lt gt),Nat.max_eq_left (Nat.le_of_lt gt),
    splitIndex_eq,Option.bind_some,show (u.toNat == v.toNat) = false by simp [ne],
    Bool.false_eq_true,↓reduceIte,no] at nar
  cases nar
  exact ⟨by simp [cmpIndex,no,ne],.inr (.inr ⟨rfl,gt,by rw [fullResult,residualEq gt]; rfl⟩)⟩

end LambekX86Proof.ValMach
