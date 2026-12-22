import LambekX86Proof.ValMachCompareKnown
import LambekX86Proof.ValMachCompareInfo
import LambekX86Proof.ValMachForgetBank

/-! The two branch forms agree on the source results. In the retained
test only the equality continuation forgets a speculative definition. -/
namespace LambekX86Proof.ValMach
open LambekSpec LambekBackend
open LambekBackend.ValMach (Ctx Cursor)

variable {p : Prog} {x y : Verify.Ctx} {r out : RawState} {c t : Ctx} {s : MSSACore}
  {low high i j n a b k pre one post rem : Nat} {u v w : UInt64} {cursor z : Cursor}

structure Compared (r : RawState) (u v w : UInt64) (pre one post rem k : Nat) (out : RawState) : Prop where
  arm : k = cmpIndex u v
  taken : (k = 0 ∧ u.toNat < v.toNat ∧ out = fullResult r u v w pre one post rem) ∨
     (k = 1 ∧ u = v ∧ out = idxResult r u w pre one post) ∨
     (k = 2 ∧ v.toNat < u.toNat ∧ out = fullResult r v u w pre one post rem)

theorem Compared.ports (go : Compared r u v w pre one post rem k out)
    (pos : Positions x y pre one post rem) (al : Aliases c r) (bd : Bound c x)
    (words : ∃ v, WordEnv r v) (zero : c.runtime one = false) : RegisterExtension x y c r out := by
  rcases go.taken with ⟨_,_,rfl⟩|⟨_,_,rfl⟩|⟨_,_,rfl⟩
  · exact pos.full al bd words zero
  · exact pos.prefix al bd words zero
  exact pos.full al bd words zero

theorem Compared.pruned (go : Compared r u v w pre one post rem k out)
    (pos : Positions x y pre one post rem) (read : OrderReads x r i j n u v w)
    (zero : c.runtime one = false)
    (entry : c.entry cursor (.brLtIdx i j n a b pre one post rem) k true = some (t,z)) :
    Line x c r cursor.tmp y t out z.tmp := by
  rcases go.taken with ⟨rfl,lt,rfl⟩|⟨rfl,_,rfl⟩|⟨rfl,gt,rfl⟩
  · have eq : ((firstSplit c cursor.tmp i n pre post).split (cursor.tmp+1) (c.reg i) (c.reg j) rem,
        {cursor with tmp := cursor.tmp+2}) = (t,z) := Option.some.inj entry
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    exact bothLine pos read zero lt
  · have eq : (firstSplit c cursor.tmp i n pre post,{cursor with tmp := cursor.tmp+1}) =
        (t,z) := Option.some.inj entry
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    exact firstLine pos read zero (by have eq := pos.last; have le := pos.limit; omega)
  have eq : ((firstSplit c cursor.tmp j n pre post).split (cursor.tmp+1) (c.reg j) (c.reg i) rem,
      {cursor with tmp := cursor.tmp+2}) = (t,z) := Option.some.inj entry
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
  exact bothLine pos read.flip zero gt

def sortedResult (r : RawState) (u v w : UInt64) (pre one post rem : Nat) :=
  fullResult r (lowerIndex u v) (upperIndex u v) w pre one post rem

theorem Compared.restore (go : Compared r u v w pre one post rem k out)
    (bank : Bank y c (sortedResult r u v w pre one post rem) s low high)
    (roots : ∀ i : Nat, c.frames[i]? ≠ some rem) (al : Aliases c out) (words : ∃ v, WordEnv out v)
    (entry : c.entry cursor (.brLtIdx i j n a b pre one post rem) k false = some (t,z)) :
    Bank y t out s low high ∧ z = cursor ∧ SameSite c t ∧ marks t = marks c ∧
      t.frames = c.frames ∧ (∀ i, i ≠ rem → c.ready.get i = some () → t.ready.get i = some ()) ∧
      t.pending = c.pending ∧ t.effects = c.effects ∧ t.epoch = c.epoch := by
  unfold sortedResult lowerIndex upperIndex at bank
  rcases go.taken with ⟨rfl,lt,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,gt,rfl⟩ <;> cases entry
  · rw [Nat.min_eq_left (Nat.le_of_lt lt),Nat.max_eq_right (Nat.le_of_lt lt),
        UInt64.ofNat_toNat,UInt64.ofNat_toNat] at bank
    exact ⟨bank,rfl,⟨rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl,fun _ _ h => h,rfl,rfl,rfl⟩
  · rw [Nat.min_self,Nat.max_self,UInt64.ofNat_toNat] at bank
    exact ⟨Bank.forget bank roots al words,rfl,⟨rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl,
      fun _ ne h => keepReady h ne,rfl,rfl,rfl⟩
  rw [Nat.min_eq_right (Nat.le_of_lt gt),Nat.max_eq_left (Nat.le_of_lt gt),
    UInt64.ofNat_toNat,UInt64.ofNat_toNat] at bank
  exact ⟨bank,rfl,⟨rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl,fun _ _ h => h,rfl,rfl,rfl⟩

end LambekX86Proof.ValMach
