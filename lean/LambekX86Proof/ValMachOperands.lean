import LambekX86Proof.ValMachInit

/-! Give each virtual name its value for the current dynamic invocation of a
block. A fact can refer to an equation that has no materialized register. -/
namespace LambekX86Proof.ValMach
open LambekSpec LambekBackend
open LambekBackend.ValMach (Ctx)

abbrev Values := Nat → UInt64

def Bit (v : UInt64) := v = 0 ∨ v = 1

structure Facts (c : Ctx) (v : Values) : Prop where
  literal : ∀ {r n}, c.literal r = some n → v r = n
  boolean : ∀ {r}, c.boolean r = true → Bit (v r)
  copy : ∀ {r i d}, c.facts.get r = some i → i.defs = [d] → v r = v d
  alu : ∀ {r op w x y d}, c.facts.get r = some (.alu op w x y d) →
    v r = evalAluOp op w (v x) (v y)

variable {c : Ctx} {v : Values}

theorem bitTrunc {x} (b : Bit x) (w : IntWidth) : evalUnOp .w64 (.trunc w) x = x := by
  rcases b with rfl|rfl <;> cases w <;> decide

theorem aluComm {op : AluOp} (h : Ctx.commutes op = true) (w : IntWidth) (x y : UInt64) :
    evalAluOp op w x y = evalAluOp op w y x := by
  cases op <;> try cases h
  all_goals unfold evalAluOp; dsimp only
  case add => rw [Nat.add_comm]
  case mul => rw [Nat.mul_comm]
  case and => rw [Nat.and_comm]
  case or => rw [Nat.or_comm]
  case xor => rw [Nat.xor_comm]
  case eq => rw [BEq.comm]

theorem immNat (n : Nat) : mssaImm (.ofNat n) = UInt64.ofNat n := by
  change UInt64.ofNat ((↑n % (↑(2^64 : Nat) : Int)).toNat) = _
  rw [← Int.natCast_emod,Int.toNat_natCast]
  exact UInt64.ofNat_toNat (x := UInt64.ofNat n)

theorem truncMod (w : IntWidth) (x : UInt64) :
    (w.trunc64 x).toNat = x.toNat % 256^w.byteWidth := by
  unfold IntWidth.trunc64
  apply uint64_toNat_ofNat_lt
  exact Nat.lt_of_le_of_lt (Nat.mod_le ..) x.toNat_lt

theorem aluTrunc (op : AluOp) (w : IntWidth) (x y : UInt64) :
    evalAluOp op w x (w.trunc64 y) = evalAluOp op w x y := by
  unfold evalAluOp
  simp only [truncMod,Nat.mod_mod]

theorem Facts.imm (facts : Facts c v) {op a b x n}
    (ok : c.immediate op a b x n = true) (w) :
    evalAluOp op w (v a) (v b) = evalAluOp op w (v x) (UInt64.ofNat n) := by
  simp only [Ctx.immediate,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at ok
  rcases ok with ⟨rfl,l⟩|⟨⟨comm,rfl⟩,l⟩
  · obtain ⟨k,get,eq⟩ := anySome l
    rw [facts.literal get,← beq_iff_eq.mp eq,UInt64.ofNat_toNat]
  · obtain ⟨k,get,eq⟩ := anySome l
    rw [aluComm comm,facts.literal get,← beq_iff_eq.mp eq,UInt64.ofNat_toNat]

/-- The arithmetic obligations before and after instruction selection differ
only in whether the reciprocal implementation or exact division is used. -/
def Equation (v : Values) (machine : Bool) (other : MSSAInstr → Prop) : MSSAInstr → Prop
  | .alu op w a b d => v d = evalAluOp op w (v a) (v b)
  | .aluImm op w n x d => v d = evalAluOp op w (v x) (w.trunc64 (mssaImm n))
  | .unop u x d => v d = evalUnOp .w64 u (v x)
  | .movReg x d | .slotCast x d => v d = v x
  | .divNz r s x y d => (v y).toNat ≠ 0 ∧ v d = evalDivNz .w64 r s (v x) (v y)
  | .divConst n m k r s x d => n.toNat ≠ 0 ∧ v d =
      (if machine then evalDivConst n m k r s (v x) else evalDivNzExact r s (v x) n)
  | i => other i

private theorem exactEq {i : MSSAInstr} {other}
    (ok : c.accepts i i = true) (src : Equation v false other i) :
    Equation v true other i := by
  cases i <;> try exact src
  case divConst n m k r s x d =>
    rw [Ctx.accepts] at ok
    have valid := ((Bool.and_eq_true ..).mp ok).2
    rw [Equation,ite_eq_left rfl,evalDivConst,magicDiv_eq valid]
    exact src

theorem Facts.accepts (facts : Facts c v) {i j : MSSAInstr} {other}
    (ok : c.accepts i j = true) (src : Equation v false other i) :
    Equation v true other j := by
  have original := ok
  unfold Ctx.accepts at ok
  split at ok
  · simp only [Bool.and_eq_true,beq_iff_eq] at ok
    obtain ⟨⟨⟨rfl,rfl⟩,rfl⟩,imm⟩ := ok
    rw [Equation,immNat,aluTrunc,← facts.imm imm]
    exact src
  · simp only [Bool.and_eq_true,beq_iff_eq] at ok
    obtain ⟨⟨rfl,rfl⟩,bit⟩ := ok
    rw [Equation,bitTrunc (facts.boolean bit)] at src
    exact src
  · simp only [Bool.and_eq_true,beq_iff_eq] at ok
    obtain ⟨rfl,rfl⟩ := ok
    exact src
  · simp only [Bool.and_eq_true,beq_iff_eq] at ok
    obtain ⟨⟨⟨⟨⟨rfl,rfl⟩,rfl⟩,rfl⟩,lit⟩,valid⟩ := ok
    rw [Equation,facts.literal lit] at src
    rw [Equation,ite_eq_left rfl,evalDivConst,magicDiv_eq valid]
    exact src
  · simp only [Bool.and_eq_true,beq_iff_eq] at ok
    obtain ⟨⟨⟨⟨⟨rfl,rfl⟩,rfl⟩,rfl⟩,rfl⟩,valid⟩ := ok
    rw [Equation,ite_eq_left rfl,evalDivConst,magicDiv_eq valid]
    exact src
  · obtain rfl := beq_iff_eq.mp ok
    exact exactEq original src

end LambekX86Proof.ValMach
