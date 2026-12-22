import LambekX86Proof.ValFlatAnchoredSend
import LambekX86Proof.ValFlatAnchoredWrite
import LambekX86Proof.ValFlatAnchoredFrontier

/-! The output routine decrements RSI before each byte. A CALL has
already touched the return slot. The next page may first be needed for
the newline or for any digit of the decimal representation. -/
namespace LambekX86Proof.Flat
open X86 X86.User X86.User.Linux RuntimeWP StackFault

variable {h : UserConfig} {f : Footprint} {a : IntRegs} {ω : Type}
  {W : World interface ω} {goal : TraceSpec interface} {Q : Post}
  {v y : V} {bs : List Byte} {i : Instr} {next : U64}

theorem LinuxBlock.compute (fetch : Fetches lambekScalarSubset h f a v bs i next)
    (exec : ∀ onFault j saved,
      let s : WpEnv := ⟨h, v.kernel.space, f, onFault, ⟨h.cfg.cpu j, saved⟩⟩
      Plain saved.user → s.Restarts ⟨saved, v.mem, false⟩ →
      s.Computes i { a with rip := next } ⟨saved, v.mem, false⟩ fun b m =>
        LinuxBlock h f W goal Q b { v with mem := m }) :
    LinuxBlock h f W goal Q a v :=
  .step (.ofStep (.compute fetch exec)) fun _ _ tail => tail

theorem LinuxBlock.sets {g value} (fetch : Fetches lambekScalarSubset h f a v bs i next)
    (sets : WpEnv.Sets i g value)
    (k : ∀ flags, LinuxBlock h f W goal Q { a.set g (value a.gpr) with rip := next, flags } v) :
    LinuxBlock h f W goal Q a v :=
  .compute fetch fun _ _ _ _ _ => sets _ _ _ _ k

namespace Stitch.Output
variable {first top : Nat} {sp ptr : U64} {initial : V} {tail : List Byte}
  {view : ElfView} {imgBase : Nat}

inductive Writes (f : Footprint) (first : Nat) (sp : U64) (initial : V) : V → Prop
  | refl : Writes f first sp initial initial
  | grow {v y page} (old : Writes f first sp initial v)
      (step : Growth f v y first page) : Writes f first sp initial y
  | put {v j} (old : Writes f first sp initial v)
      (lo : sp.toNat-32 ≤ j) (hi : j < sp.toNat) (apart : v.kernel.space.Apart)
      (b : Byte) : Writes f first sp initial {v with mem := v.kernel.space.store v.mem j [b]}

namespace Writes
variable (path : Writes f first sp initial v)
include path

theorem trace : v.trace = initial.trace := by
  induction path with
  | refl => rfl
  | grow _ step ih => exact step.same.2.1.trans ih
  | put _ _ _ _ _ ih => exact ih

theorem frame : Above f initial v sp.toNat := by
  induction path with
  | refl => exact fun _ h => h
  | grow _ step ih => exact fun bound h => step.keep (ih bound h)
  | put _ _ right apart _ ih =>
    exact fun bound h => (ih bound h).store_outside apart (.inr (Nat.le_trans right bound))

theorem image {e : Nat} (old : ImageBelow e initial) (pos : 0 < e) : ImageBelow e v := by
  induction path with
  | refl => exact old
  | grow _ step ih => exact ih.grow pos step
  | put _ _ _ _ _ ih => exact {ih with }

theorem kernel (ready : HeapReady initial) (spare : Spare f initial)
    (guarded : StackGuard initial) : HeapReady v ∧ Spare f v ∧ StackGuard v := by
  induction path with
  | refl => exact ⟨ready,spare,guarded⟩
  | grow _ step ih => exact ⟨step.heap ih.1,step.spare ih.2.1,ih.2.2.grow ih.1 step⟩
  | put _ _ _ _ _ ih => exact ⟨storeHeap ih.1 _ _,ih.2.1,ih.2.2.kernel rfl⟩

theorem heap {cursor : Nat} {h : LambekSpec.RawHeap} {map : HeapMap}
    (rel : PendingHeapRel f initial cursor top h map)
    (sep : ∀ i b, Live h i b → ∀ j, HeapMap.holds b (map i) j →
      j < sp.toNat-32 ∨ sp.toNat ≤ j) : PendingHeapRel f v cursor top h map := by
  induction path with
  | refl => exact rel
  | grow _ step ih => exact ih.grow step
  | put _ lo hi apart _ ih =>
    apply ih.scratch apart
    intro i b live j mem
    rw [List.length_singleton]
    have := sep i b live j mem
    omega

end Writes

structure Buffer (view : ElfView) (imgBase : Nat) (f : Footprint) (first top : Nat)
    (initial v : V) (sp ptr : U64) (tail : List Byte) : Prop where
  code : Code view imgBase f v
  below : imgBase + view.baseVaddr + view.textBytes.length ≤ sp.toNat - 32
  stack : 32 ≤ sp.toNat
  fits : sp.toNat ≤ top
  finish : ptr.toNat + tail.length = sp.toNat
  data : PointsTo v.kernel.space f v.mem .read ptr.toNat tail
  path : Writes f first sp initial v
  reservation : Reservation f v first top (sp.toNat-32)
  mapped : v.kernel.stack.low * pageBytes ≤ ptr.toNat

theorem Buffer.grow (buf : Buffer view imgBase f first top initial v sp ptr tail)
    {page} (step : Growth f v y first page) :
    Buffer view imgBase f first top initial y sp ptr tail := by
  refine {buf with
    code := step.code buf.code
    data := step.keep buf.data
    path := buf.path.grow step
    reservation := buf.reservation.grown step
    mapped := ?_}
  rw [step.same.2.2.2]
  exact Nat.le_trans (Nat.mul_le_mul_right _ (Nat.le_of_lt step.below)) buf.mapped

end Stitch.Output
end LambekX86Proof.Flat
