import LambekProof.Examples
import LambekBackend.SeedX86Bridge

namespace LambekProof.Examples
open LambekSpec RawMachine LambekBackend SeedX86

/-- The raw schedule witnesses a completed one-thread execution. -/
theorem fib_conc_ok (n : Nat) (bound : n < 2^64) {ct sc}
    (collect : collectProgTypes (fibProg n) = some ct)
    (init : initConcState (fibProg n) [] [(0,4096)] 4096 = some sc) :
    ∃ cs : List SchedChoice, (∀ c ∈ cs, c.tid = 0) ∧
      (runSteps (fibProg n) ct zeroMmio noExtern 0 sc cs).outcome =
        some (RawOutcome.halted [num (natFib n)] [] []).toConc :=
  (conc_solo_collapse (fibSolo n) collect (fibBuilt n) init (fibInit n) zeroMmio 0
    (.halted [num (natFib n)] [] [])).mpr ⟨fibSchedule n,fib_raw_ok n bound⟩

/-- Given lowering, a linked image and the physical resource budget,
the physical execution realizes the same Fibonacci result modulo 2^64. -/
theorem fib_seedX86_ok (n : Nat) (bound : n < 2^64)
    {q : PhysProg} {m : PhysMem} {rt : SoloRuntimeContract} {rsp : UInt64}
    (lowered : lowerSeedX86 (fibProg n) = .ok q)
    (image : SeedHeap (fibStart n).heap m rt.zone)
    (budget : ∀ cs, (runRaw (fibProg n) (table fibTypes) zeroMmio noRawExtern 0 cs
        (fibStart n)).outcome? = some (.halted [num (natFib n)] [] []) →
      PhysRunBudget (fibProg n) q (table fibTypes) zeroMmio rt 0 cs (fibStart n)
        (seedStart (fibStart n) m rsp)) :
    ∃ cs out, (runRaw (fibProg n) (table fibTypes) zeroMmio noRawExtern 0 cs
        (fibStart n)).outcome? = some (.halted [num (natFib n)] [] []) ∧
      PhysExec q zeroMmio rt (seedStart (fibStart n) m rsp) out ∧
      SeedOutcome (runRaw (fibProg n) (table fibTypes) zeroMmio noRawExtern 0 cs
        (fibStart n)).heap (.halted [num (natFib n)] [] []) out := by
  obtain ⟨ct,collect⟩ := (collectRawProgTypes_iff (fibProg n)).mpr ⟨_,fibBuilt n⟩
  obtain ⟨sc,init⟩ := fibConcInit n
  obtain ⟨closed,main,quant,vals,caps⟩ := fibEntry n
  exact seedX86_conc_solo_sound_verified (fibVerified n) (fibSolo n) closed lowered
    collect (fibBuilt n) init (fibInit n) main quant vals caps (fibAddresses n) image
    (fibNoStack n) budget (fib_conc_ok n bound collect init)

end LambekProof.Examples
