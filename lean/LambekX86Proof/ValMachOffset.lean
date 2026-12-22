import LambekX86Proof.ValMachMode

/-! Address formation may fold an earlier multiply. The scale need
only agree modulo the machine word size. -/
namespace LambekX86Proof.ValMach
open LambekSpec LambekBackend
open LambekBackend.ValMach (Ctx Cursor)

variable {c : Ctx} {r : RawState} {v : Values} {i p n stride d : Nat}

def scaledIndex (c : Ctx) (i stride : Nat) : Nat × Nat :=
  match c.facts.get i with
  | some (.aluImm .mul .u64 (.ofNat k) r _) => (r,k*stride)
  | some (.alu .mul .u64 a b _) => match c.literal b,c.literal a with
    | some k,_ => (a,k.toNat*stride)
    | _,some k => (b,k.toNat*stride)
    | _,_ => (i,stride)
  | _ => (i,stride)

theorem Tracks.scaled (tr : Tracks c v r) (facts : Facts c v) :
    v (scaledIndex c i stride).1 * UInt64.ofNat (scaledIndex c i stride).2 =
      v i * UInt64.ofNat stride := by
  unfold scaledIndex
  split
  · rename_i k j d get
    rw [(tr.shape get).mul rfl,UInt64.mul_assoc,← UInt64.ofNat_mul]
  · rename_i a b d get
    split
    · rename_i w lit
      rw [facts.alu get,mulWord,facts.literal lit]
      simp only [UInt64.ofNat_mul,UInt64.ofNat_toNat,UInt64.mul_assoc]
    · rename_i w lit _
      rw [facts.alu get,mulWord,facts.literal lit,UInt64.mul_comm _ (v b)]
      simp only [UInt64.ofNat_mul,UInt64.ofNat_toNat,UInt64.mul_assoc]
    rfl
  rfl

def DirectOffset (c : Ctx) (n stride : Nat) : Prop :=
  (c.literal (c.reg n)).isSome ∨ [1,2,4,8].contains (scaledIndex c (c.reg n) stride).2

theorem directOffset {u : Cursor} (ok : DirectOffset c n stride) :
    ∃ mode, c.offset u p n stride d = (c.add (.leaAddr mode d),u) ∧
      ∀ v r, Tracks c v r → Facts c v →
        Mode c v r mode (v (c.reg p) + v (c.reg n) * UInt64.ofNat stride) := by
  unfold Ctx.offset
  dsimp only
  cases lit : c.literal (c.reg n) with
  | some w =>
    refine ⟨_,rfl,?_⟩
    intro v r tr facts
    have sel := tr.addrMode (p := p) (i := stride*w.toNat) facts
    rw [UInt64.ofNat_mul,UInt64.ofNat_toNat,UInt64.mul_comm] at sel
    rw [facts.literal lit]
    exact sel
  | none =>
    have scale := ok.resolve_left (by simp [lit])
    let z := scaledIndex c (c.reg n) stride
    refine ⟨.sib (c.reg p) z.1 z.2 0,?_,?_⟩
    · exact ite_eq_left scale
    intro v r tr facts
    rw [← tr.scaled facts]
    have eq : mssaImm 0 = 0 := rfl
    have act := Mode.index (v := v) (c := c) (r := r) (x := c.reg p) (d := 0) (y := z.1) scale
    rw [eq,UInt64.add_zero] at act
    exact act

end LambekX86Proof.ValMach
