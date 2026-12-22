import LambekX86Proof.ValMachCompareLocal
import LambekX86Proof.ValMachRefine

/-! A certified ordering needs no comparison and no selects. The
retained subtractions still use private intermediate registers. -/
namespace LambekX86Proof.ValMach
open LambekSpec LambekBackend
open LambekBackend.ValMach (Ctx)

variable {c t : Ctx} {r : RawState} {x y : Verify.Ctx}
  {low h i j n pre one post rem : Nat} {u v w : UInt64}

theorem splitStable : StableContext c (c.split h i n post) :=
  (StableContext.add c (.alu .sub .u64 n i h) (by rintro _ _ (eq|eq|⟨_,eq⟩) <;> cases eq)).trans
    (.add _ (.aluImm .sub .u64 1 h post) (by rintro _ _ (eq|eq|⟨_,eq⟩) <;> cases eq))

def firstSplit (c : Ctx) (h i n pre post : Nat) :=
  (c.add (.movReg (c.reg i) pre)).split h (c.reg i) (c.reg n) post

theorem firstLine {z : Verify.Ctx} (pos : Positions x y pre one post rem)
    (read : OrderReads x r i j n u v w) (zero : c.runtime one = false)
    (endAt : post < z.vs.size) :
    Line x c r h z (firstSplit c h i n pre post) (idxResult r u w pre one post) (h+1) := by
  obtain ⟨eq,next,tail,_,_⟩ := pos
  have act : Batch x c r (frontier one) (c.add (.movReg (c.reg i) pre))
      (RawMachine.put r pre (.word u)) := by
    refine Batch.slot (i := .movReg (c.reg i) pre) (d := pre) (val := .word u)
      (by omega) (by rw [frontier_size]; omega) (w := u) rfl (.word rfl) ?_
    intro z sc al bd dst
    exact .mov (dst.trans (sc.word al bd read.left read.il).symm)
  have mid := act.trans (Batch.proof (d := one) (y := frontier post)
    (by rw [frontier_size]; omega) (by rw [frontier_size]; omega)
    (by rw [Ctx.runtime,act.same.ft]; exact zero))
  refine mid.suffix (splitStable (h := h) (i := c.reg i) (n := c.reg n) (post := post)) (frontier_size post).symm endAt
    (val := RawMachine.num (w.toNat-u.toNat-1)) (word := .ofNat (w.toNat-u.toNat-1)) rfl ?_
  intro a s low bound h
  have before := mid.run (Nat.le_trans (by rw [frontier_size]; exact Nat.le_of_lt endAt) bound) h
  refine before.supply.split (i := c.reg i) (n := c.reg n) (u := u) (w := w) ?_ ?_ read.short (frontier_size post).symm endAt bound
  all_goals
    intro z sc
    have old := sc.prior h.words mid.cap.heap mid.cap.grows mid.cap.regs
    first | exact old.word h.aliases h.bound read.left read.il
          | exact old.word h.aliases h.bound read.len read.nl

private theorem Line.gap {z : Verify.Ctx} {mid : RawState} {start : Nat}
    (line : Line x c r start z t mid h) (read : OrderReads x r i j n u v w)
    (lt : u.toNat < v.toNat) (fresh : rem = z.vs.size) (le : rem < y.vs.size) :
    Line x c r start y (t.split h (c.reg i) (c.reg j) rem)
      (RawMachine.put mid rem (RawMachine.num (v.toNat-u.toNat-1))) (h+1) := by
  have stable : StableContext t (t.split h (c.reg i) (c.reg j) rem) := splitStable
  have grow : z.vs.size ≤ y.vs.size := by omega
  let val := RawMachine.num (v.toNat-u.toNat-1)
  refine ⟨line.same.trans stable.same,stable.tag.trans line.tag,stable.frames.trans line.frames,
    line.cap.trans (.install (v := val) stable.same.ft fresh le rfl (.refl _) stable.ready),
    line.state,?_⟩
  intro a s low bound old
  have prev := line.run (Nat.le_trans grow bound) old
  obtain ⟨_,env⟩ := prev.words
  have al := prev.aliases.extra prev.bound (Nat.le_of_eq fresh.symm) (a := val)
    (by intros; contradiction)
  refine ⟨al.change stable.aliases stable.same.ft rfl,prev.bound.change stable.aliases grow,
    env.put (val := val) (w := .ofNat (v.toNat-u.toNat-1)) rfl rem,
    stable.routed (prev.routed.put (Nat.le_of_eq fresh.symm) le),?_⟩
  refine prev.supply.split (i := c.reg i) (n := c.reg j) (u := u) (w := v) ?_ ?_ lt fresh le bound
  · intro _ sc
    exact (sc.prior old.words line.cap.heap line.cap.grows line.cap.regs).word
      old.aliases old.bound read.left read.il
  intro _ sc
  exact (sc.prior old.words line.cap.heap line.cap.grows line.cap.regs).word
    old.aliases old.bound read.right read.jl

theorem bothLine (pos : Positions x y pre one post rem) (read : OrderReads x r i j n u v w)
    (zero : c.runtime one = false) (lt : u.toNat < v.toNat) :
    Line x c r h y ((firstSplit c h i n pre post).split (h+1) (c.reg i) (c.reg j) rem)
      (fullResult r u v w pre one post rem) (h+2) := by
  have mid := firstLine (h := h) (z := frontier rem) pos read zero
    (by rw [frontier_size,pos.last]; omega)
  rw [fullResult,residualEq lt]
  exact mid.gap read lt (frontier_size rem).symm pos.limit

end LambekX86Proof.ValMach
