import LambekBackend.ArchSpec
import LambekBackend.PhysMachine
import LambekBackend.EncodeX86
import LambekBackend.DecodeX86
import LambekBackend.SeedX86
import LambekBackend.SeedX86Proof
import LambekBackend.SeedX86Bridge
import LambekBackend.AArch64Spec
import LambekBackend.EncodeAArch64
import LambekBackend.DecodeAArch64
import LambekBackend.SeedAArch64
import LambekBackend.RV32Spec
import LambekBackend.EncodeRV32
import LambekBackend.DecodeRV32
import LambekBackend.Arm32Spec
import LambekBackend.EncodeArm32
import LambekBackend.DecodeArm32
import LambekBackend.Thumb2Spec
import LambekBackend.EncodeThumb2
import LambekBackend.DecodeThumb2
import LambekBackend.Native.ArchTarget
import LambekBackend.Native.CapMachIR
import LambekBackend.Native.ISel
import LambekBackend.Native.V1V2
import LambekBackend.Native.StructMSSA
import LambekBackend.Native.RegAlloc
import LambekBackend.Native.V3V4
import LambekBackend.Native.VecX86
import LambekBackend.Native.VecAArch64
import LambekBackend.Native.PhysMach
import LambekBackend.Native.LowerThumb2
import LambekBackend.Native.LowerRV32
import LambekBackend.Native.Lower
import LambekBackend.Native.V5
import LambekBackend.EmitWasm
import LambekBackend.PhysMachineTSO
import LambekBackend.PhysMachineTSOProof
import LambekBackend.PhysMachineA64

-- Pin the public ordering guarantees to the actual compiler result.
namespace LambekBackend
variable {p : LambekSpec.Prog} {dead : DeadSites} {opt : Bool} {cert : CertLivePlan}
  {out : NativeArtifact}

example : compileNative .thumbv8m p dead opt cert = .ok out →
    V5.regdepZeroBarrier out.allocated out.phys = true :=
  compileNative_regdep_zero_barrier_thumbv8m

example : compileNative .riscv32 p dead opt cert = .ok out →
    V5.regdepZeroBarrier out.allocated out.phys = true :=
  compileNative_regdep_zero_barrier_riscv32

end LambekBackend
