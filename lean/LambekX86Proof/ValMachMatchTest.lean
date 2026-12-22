import LambekX86Proof.ValMachLoad
import LambekX86Proof.ValMachTest
import LambekX86Proof.ValMachMeasureStep

/-! Discriminants are little-endian loads. A tag is bounded by the arm
selected by the source, so the switch default does not change it. -/
namespace LambekX86Proof.ValMach
open LambekSpec LambekBackend
open LambekBackend.ValMach (Ctx Cursor)
open SoundnessMemPack.Transfer (readSize)
open SoundnessBranch.Match (image)

variable {p : Prog} {x : Verify.Ctx} {r : RawState} {c : Ctx} {cl : ContainerLayout}
  {l o j cap tid one off k n : Nat} {ss : MatchArmSpecs} {w : IntWidth} {bs : List UInt8}

theorem discTest {q : NarrowCond} {pred : Nat → MachCond}
    (b : Base r x c j l o) (read : r.heap.readBytes l (o+off) w.byteWidth = some bs)
    (test : ∀ u : Cursor, c.test u q n = some (c.load j cap off u.tmp w,{u with tmp := u.tmp+1},pred u.tmp))
    (ok : ∀ d (v : Values), (v d : UInt64).toNat = decodeBytesNat bs → condition v (pred d) = some k) :
    TestInfo p c x r q n k := by
  have len := readSize read
  have small := decodeBytesNat_lt bs
  rw [len] at small
  have lt : decodeBytesNat bs < 2^64 :=
    Nat.lt_of_lt_of_le small (by cases w <;> decide)
  apply scratchTest (op := fun d => .load w (c.addr j off) d (c.readOnly j cap)
    (c.dep j || c.dep d) (c.info j off)) (pred := pred) (word := .ofNat (decodeBytesNat bs)) test
  · intro d v _ _ _ eq
    exact ok d v (by rw [eq,uint64_toNat_ofNat_lt lt])
  · rintro _ _ _ (eq|eq|⟨_,eq⟩) <;> cases eq
  intro types mach s low high h v hv eq real
  refine ⟨(fun tr facts => tr.regular facts trivial (by intro _ _ he; cases he)
    (by intro _ _ _ _ he; cases he)),?_⟩
  intro num
  obtain ⟨_,block⟩ := real.equations
  have tr := real.tracked.addr block.facts
  have addr : Addresses c v (shadow s r num).toMSSACore := ⟨tr.stack,tr.base,tr.sib,tr.rip⟩
  have decode : decodeWidth w bs = some (v high) := by simp [decodeWidth,len,eq]
  exact addr.read b.geometry read (offsetBits (b.bits hv h.aliases h.bound) read) decode cap

theorem matchTest (base : Base r x c j l o) (layout : c.p.schema.lookup? tid = some cl)
    (nu : cl.disc ≠ .unit) (le : k ≤ n)
    (read : r.heap.readBytes l (o+(Verify.discRange .w64 cl.disc 0).1)
        (Verify.discRange .w64 cl.disc 0).2 = some bs)
    (pick : Conc.discArm .w64 cl.disc bs = some k) :
    TestInfo p c x r (.brMatch tid j one cap ss) n k := by
  cases disc : cl.disc with
  | unit => contradiction
  | tag off width =>
    rw [disc] at read pick
    change r.heap.readBytes l (o+off) width.byteWidth = some bs at read
    rw [Conc.discArm,RawHeap.discArm,image .w64 (readSize read)] at pick
    cases pick
    apply discTest (cap := cap) (pred := fun d => .switch d n) base read
    · intro u
      rw [Ctx.test,layout]
      simp only [Option.bind_eq_bind,Option.bind_some,disc]
      rfl
    intro d v eq
    rw [condition,eq,Nat.min_eq_left le]
  | nicheZero off =>
    rw [disc] at read pick
    change r.heap.readBytes l (o+off) WordWidth.w64.byteWidth = some bs at read
    rw [Conc.discArm,RawHeap.discArm,image .w64 (readSize read)] at pick
    cases pick
    apply discTest (w := .u64) (cap := cap) (pred := fun d => .cmpImm .eq d 0) base read
    · intro u
      rw [Ctx.test,layout]
      simp only [Option.bind_eq_bind,Option.bind_some,disc]
      rfl
    intro d v eq
    rw [condition,measureZero,eq]
    by_cases zero : decodeBytesNat bs = 0 <;> simp [MachCond.arm,zero]

end LambekX86Proof.ValMach
