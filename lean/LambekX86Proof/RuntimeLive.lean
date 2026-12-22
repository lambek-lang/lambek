import LambekX86Proof.RuntimeExitFree

/-! Solo runtime proofs over the linked text and the loader's chosen bias. -/
namespace LambekX86Proof.RuntimeWP
open X86 X86.User X86.User.Linux X86.Insn

/-- Save RBX to align all three calls. Free accepts null on the refusal path. -/
def liveMain : LambekBackend.EncodedChunk where
  bytes := [0x53, 0xbf, 16, 0, 0, 0, 0xbe, 16, 0, 0, 0, 0xe8, 0, 0, 0, 0,
    0x48, 0x89, 0xc7, 0xe8, 0, 0, 0, 0, 0xbf, 42, 0, 0, 0, 0xe8, 0, 0, 0, 0,
    0xb8, 7, 0, 0, 0, 0x5b, 0xc3]
  fixups := [⟨12, .runtime "rt_alloc_aligned", -4⟩, ⟨20, .runtime "rt_free_cell", -4⟩,
    ⟨30, .runtime "rt_io_emit", -4⟩]

def liveElf : List Byte :=
  match LambekOracles.emitNativeProg 0 [] [(0, [((0, 0), 0)], [], liveMain)] false with
  | .error _ => []
  | .ok buf => buf.data.toList.map UInt8.toBitVec

private def splice : List UInt8 → Nat → List UInt8 → List UInt8
  | [], _, _ => []
  | x :: xs, n+1, ys => x :: splice xs n ys
  | x :: xs, 0, [] => x :: xs
  | _ :: xs, 0, y :: ys => y :: splice xs 0 ys

private theorem splice_empty (xs : List UInt8) (n : Nat) : splice xs n [] = xs := by
  induction xs generalizing n with
  | nil => rfl
  | cons _ xs ih => cases n <;> simp [splice, ih]

private theorem splice_step (xs : List UInt8) (n : Nat) (b : UInt8) (bs : List UInt8) :
    splice (xs.set n b) (n+1) bs = splice xs n (b :: bs) := by
  induction xs generalizing n with
  | nil => rfl
  | cons _ xs ih => cases n <;> simp [splice, ih]

/- Normalize the emitter's list of successive byte writes in one pass. -/
open LambekOracles.Elf64Common in
private theorem patch_eq (buf : ByteArray) (n : Nat) (bs : List UInt8) :
    patch buf n bs = ByteArray.mk (splice buf.data.toList n bs).toArray := by
  induction bs generalizing buf n with
  | nil => rw [splice_empty]; rfl
  | cons b bs ih =>
    simp only [patch, List.forIn_cons, pure_bind] at ih ⊢
    rw [ih]
    cases buf
    simp only [ByteArray.set!, Array.set!_eq_setIfInBounds, Array.toList_setIfInBounds, splice_step]

/-- The relocation fields are little-endian displacements from the next RIP. -/
def liveTextLiteral : List Byte :=
  let bundle := LinuxSyscalls.nativeBundle.bytes ++ liveMain.bytes
  let fields : List (Nat × Nat) :=
    [(7, 3805), (19, 3801), (31, 3797), (59, 1354), (288, 3516), (305, 3499),
     (1032, 2780), (1040, 2772), (1052, 2768), (1107, 2721),
     (1429, 2^32 - 1106), (1437, 2^32 - 1015), (1447, 2^32 - 1004)]
  (fields.foldl (fun bs (off, d) => splice bs off (LambekOracles.Elf64Common.le 4 d))
    bundle).map UInt8.toBitVec

def snapshot (v : ElfView) : Bool :=
  v.baseVaddr + v.entryOff == 288 && v.bssVaddr == 4096 &&
    v.textBytes.drop v.entryOff == liveTextLiteral

theorem checked : (checkElfLayout liveElf).any snapshot = true := by
  conv =>
    lhs
    arg 2
    arg 1
    unfold liveElf LambekOracles.emitNativeProg
    simp -zeta only [LambekOracles.NativeELF.finishImage, patch_eq]
  decide +kernel

end LambekX86Proof.RuntimeWP
