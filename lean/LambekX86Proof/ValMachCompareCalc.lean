import LambekX86Proof.ValMachComparePorts
import LambekX86Proof.ValMachLine

/-! Arithmetic of the common three-way comparison block. Its four
private names are the comparison, maximum, and two differences. -/
namespace LambekX86Proof.ValMach
open LambekSpec LambekBackend
open LambekBackend.ValMach (Ctx)

def orderBlock (c : Ctx) (i j n pre post rem h : Nat) :=
  let x := c.reg i
  let y := c.reg j
  let t := ((c.add (.alu .lt .u64 x y h)).add (.select .u64 h x y pre)).add (.select .u64 h y x (h+1))
  (t.split (h+2) pre (c.reg n) post).split (h+3) pre (h+1) rem

variable {a : MSSAMachine} {s : MSSAState} {c : Ctx} {r : RawState} {x y : Verify.Ctx}
  {low h i j n pre one post rem : Nat} {u v w : UInt64} {z : Values}

theorem orderStable : StableContext c (orderBlock c i j n pre post rem h) := by
  unfold orderBlock Ctx.split
  dsimp only
  iterate 6
    refine StableContext.trans (t := _) ?_ (.add _ _ (by rintro _ _ (eq|eq|⟨_,eq⟩) <;> cases eq))
  exact .add _ _ (by rintro _ _ (eq|eq|⟨_,eq⟩) <;> cases eq)

theorem Realized.scalar {op} (real : Realized a s c r z) (act : Arithmetic z op) :
    Realized a s (c.add op) r z := real.add act.localOp

theorem Realized.splitPair {b d f} (real : Realized a s c r z)
    (diff : z h = difference (z i) (z b)) (tail : z d = residual (z i) (z b))
    (eq : f = c.split h i b d) : Realized a s f r z := by
  subst f
  apply (real.scalar (Arithmetic.alu diff)).scalar
  apply Arithmetic.imm
  rw [IntWidth.trunc64_u64,diff,tail]
  rfl

theorem Supply.four (sup : Supply a s c r x low h) (sc : Scoped r x z) (w₀ w₁ w₂ w₃ : UInt64) :
    ∃ b, Fills low (h+4) z b ∧ Realized a s c r b ∧ b h = w₀ ∧ b (h+1) = w₁ ∧
      b (h+2) = w₂ ∧ b (h+3) = w₃ := by
  let y := Patched (Patched (Patched (Patched z (h+3) w₃) (h+2) w₂) (h+1) w₁) h w₀
  have room := sup.room
  have lim := sup.fits
  have ok : Scoped r x y := by
    intro i lt a get
    simp only [y,Patched,ite_eq_right (by omega : i ≠ h),ite_eq_right (by omega : i ≠ h+1),
      ite_eq_right (by omega : i ≠ h+2),ite_eq_right (by omega : i ≠ h+3)]
    exact sc _ lt _ get
  obtain ⟨b,fill,real⟩ := sup.realize _ ok
  obtain ⟨e₀,rest⟩ := patchFills room fill
  obtain ⟨e₁,rest⟩ := patchFills (by omega) rest
  obtain ⟨e₂,rest⟩ := patchFills (by omega) rest
  obtain ⟨e₃,rest⟩ := patchFills (by omega) rest
  exact ⟨b,rest,real,e₀,e₁,e₂,e₃⟩

theorem orderCalc (real : Realized a s c r z)
    (left : z (c.reg i) = u) (right : z (c.reg j) = v) (len : z (c.reg n) = w)
    (short : (lowerIndex u v).toNat < w.toNat)
    (cmp : z h = evalAluOp .lt .u64 u v) (max : z (h+1) = upperIndex u v)
    (rest : z (h+2) = difference (lowerIndex u v) w)
    (gap : z (h+3) = difference (lowerIndex u v) (upperIndex u v))
    (min : z pre = lowerIndex u v)
    (last : z post = UInt64.ofNat (w.toNat - (lowerIndex u v).toNat - 1))
    (tail : z rem = residual (lowerIndex u v) (upperIndex u v)) :
    Realized a s (orderBlock c i j n pre post rem h) r z := by
  have first := real.scalar (Arithmetic.alu (d := h) (op := .lt) (w := .u64)
    (x := c.reg i) (y := c.reg j) (by rw [left,right,cmp]))
  have second := first.scalar (Arithmetic.select (d := pre) (b := h) (x := c.reg i)
    (y := c.reg j) (w := .u64) (by rw [left,right,min,cmp]; exact (sorted ..).1))
  have third := second.scalar (Arithmetic.select (d := h+1) (b := h) (x := c.reg j)
    (y := c.reg i) (w := .u64) (by rw [left,right,max,cmp]; exact (sorted ..).2))
  have fourth := third.splitPair (h := h+2) (i := pre) (b := c.reg n) (d := post)
    (by rw [min,len,rest]) (by rw [min,len,last,residualEq short]) rfl
  exact fourth.splitPair (h := h+3) (i := pre) (b := h+1) (d := rem)
    (by rw [min,max,gap]) (by rw [min,max,tail]) rfl

end LambekX86Proof.ValMach
