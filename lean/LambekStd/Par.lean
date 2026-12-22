import LambekStd.LinBuf
import LambekStd.LinVec

namespace LambekStd.Par

@[noinline] def forkJoin2 (f : RoBytes → UInt64 → UInt64 → UInt64)
    (shared : RoBytes) (lo1 hi1 lo2 hi2 : UInt64) : UInt64 × UInt64 :=
  (f shared lo1 hi1, f shared lo2 hi2)

/-- Expose the two recursive calls to the termination checker. -/
@[wf_preprocess] theorem forkJoin2_eq (f : RoBytes → UInt64 → UInt64 → UInt64)
    (shared : RoBytes) (lo1 hi1 lo2 hi2 : UInt64) :
    forkJoin2 f shared lo1 hi1 lo2 hi2 = (f shared lo1 hi1, f shared lo2 hi2) := rfl

@[noinline] def forkJoin2Mut (f : MutU64Slice → UInt64 → MutU64Slice)
    (s : MutU64Slice) (mid d1 d2 : UInt64) : MutU64Slice :=
  let k := min mid.toNat s.data.size
  ⟨(f ⟨s.data.extract 0 k⟩ d1).data ++ (f ⟨s.data.extract k s.data.size⟩ d2).data⟩

@[wf_preprocess] theorem forkJoin2Mut_eq (f : MutU64Slice → UInt64 → MutU64Slice)
    (s : MutU64Slice) (mid d1 d2 : UInt64) :
    forkJoin2Mut f s mid d1 d2 =
      (let k := min mid.toNat s.data.size
       ⟨(f ⟨s.data.extract 0 k⟩ d1).data ++ (f ⟨s.data.extract k s.data.size⟩ d2).data⟩) := rfl

end LambekStd.Par

namespace LambekStd

/-- Linear on extraction. Lean models the counter by threading its current word. -/
structure SharedCounter where
  val : UInt64

namespace SharedCounter

@[noinline] def alloc (init : UInt64) : Option SharedCounter :=
  if allowAlloc (.counter init) then some ⟨init⟩ else none

def free (_ : SharedCounter) : Unit := ()

@[noinline] def freeThen (c : SharedCounter) (x : α) : α :=
  let _ := free c
  x

/-- Return the word before the wrapping addition. Extraction uses relaxed ordering. -/
@[noinline] opaque fetchAdd (c : SharedCounter) (delta : UInt64) : SharedCounter × UInt64 :=
  (⟨c.val + delta⟩, c.val)

end SharedCounter

namespace Par

/-- A claim records the observed old value and the requested increment.
Each worker's list is in program order. A step takes the head of either
list and advances the shared word modulo 2^64. -/
inductive Interleaving : UInt64 → List (UInt64 × UInt64) → List (UInt64 × UInt64) → UInt64 → Prop
  | done (n) : Interleaving n [] [] n
  | left {n d xs ys final} : Interleaving (n + d) xs ys final →
      Interleaving n ((n, d) :: xs) ys final
  | right {n d xs ys final} : Interleaving (n + d) xs ys final →
      Interleaving n xs ((n, d) :: ys) final

/-- The host runs one possible schedule for evaluation. -/
private opaque schedule (left right : SharedCounter → SharedCounter × UInt64)
    (ctr : SharedCounter) : SharedCounter × UInt64 × UInt64 :=
  let (ctr, x) := left ctr
  let (ctr, y) := right ctr
  (ctr, x, y)

/-- Expose only the two worker ranges to the termination checker. The
scheduler stays opaque, so clients must account for both claim orders. -/
@[noinline] def forkJoin2Work
    (f : RoBytes → RoBytes → RoBytes → SharedCounter → UInt64 → UInt64 → SharedCounter × UInt64)
    (r1 r2 r3 : RoBytes) (ctr : SharedCounter) (lo1 hi1 lo2 hi2 : UInt64) :
    SharedCounter × UInt64 × UInt64 :=
  schedule (fun c => f r1 r2 r3 c lo1 hi1) (fun c => f r1 r2 r3 c lo2 hi2) ctr

@[wf_preprocess] private theorem forkJoin2Work_ranges
    (f : RoBytes → RoBytes → RoBytes → SharedCounter → UInt64 → UInt64 → SharedCounter × UInt64)
    (r1 r2 r3 : RoBytes) (ctr : SharedCounter) (lo1 hi1 lo2 hi2 : UInt64) :
    forkJoin2Work f r1 r2 r3 ctr lo1 hi1 lo2 hi2 =
      schedule (fun c => f r1 r2 r3 c lo1 hi1) (fun c => f r1 r2 r3 c lo2 hi2) ctr := rfl

end Par
end LambekStd
