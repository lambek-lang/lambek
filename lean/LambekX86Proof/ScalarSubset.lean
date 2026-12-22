import LambekX86Proof.Base
import X86User.Proofs.Subset
import X86.Proofs.Encode.RoundTrip
import X86Demo.ProofInfra.Program
import X86Demo.ProofInfra.Proofs.Holds

/-! The scalar instruction boundary and its connection to portable byte slices. -/
namespace LambekX86Proof
open X86 X86.User X86.User.Linux

/-- Instruction families of the scalar templates and Linux stubs. Operand
placement and immediate values are checked separately by the flat validator.
In particular, scan is BSF/BSR. The population-count loop uses plain ALU ops. -/
def scalarOp : Instr → Bool
  | .move (.mov ..) | .move (.extend ..) | .move (.cwd ..) | .move (.lea ..)
  | .move (.cmovcc _ _ (.inPlace _) _) | .move (.bswap ..) | .move .nop | .move .ud2
  | .exchange (.xchg ..)
  | .arithmetic (.alu _ _ (.inPlace _) .set)
  | .arithmetic (.unary _ _ (.inPlace _) .set)
  | .arithmetic (.not _ (.inPlace _))
  | .arithmetic (.cmp ..) | .arithmetic (.test ..)
  | .arithmetic (.mul _ _ _ .set) | .arithmetic (.imul _ (.inPlace _) _ .set)
  | .arithmetic (.imulImm _ _ _ _ .set)
  | .arithmetic (.div _ _ _ .set)
  | .shift (.shift _ _ (.inPlace _) _ .set)
  | .bitOps (.bt ..) | .bitOps (.scan ..) | .bitOps (.setcc ..)
  | .stack (.push ..) | .stack (.pop ..)
  | .branch (.jmp ..) | .branch (.jmpIndirect ..) | .branch (.jcc ..)
  | .branch (.call ..) | .branch (.callIndirect ..) | .branch (.ret ..)
  | .far .syscall | .system .cpuid | .state .xgetbv => true
  | _ => false

def scalarFeatures : Instr → List Feature
  | .state .xgetbv => [.xsave]
  | .move (.cmovcc ..) => [.cmov]
  | _ => []

theorem ReadyHost.cmov {ω : Type} {e h A launch} {W : World interface ω}
    (ready : ReadyHost e h A launch W) : h.config.Supports [.cmov] := fun j => by
  have req := ready.host.config.features j
  simp only [requiredFeatures, List.all_cons, Bool.and_eq_true] at req
  simp [req.2.1]

/-- The extra guard is checked in the registers at fetch time, before
XGETBV executes. Portable decoding also requires XSAVE on every processor. -/
def scalarEnabled (osxsave : Bool) : Instr → Bool
  | .state .xgetbv => osxsave
  | _ => true

def lambekScalarSubset : InstrSet := fun r _ instruction =>
  match instruction with
  | some i => scalarOp i && scalarEnabled r.cr4.osxsave i
  | none => false

abbrev scalarIsa : Isa := isaWithin lambekScalarSubset

section Lift
variable {I : Interface} {κ ω : Type} {h : UserConfig} {K : Kernel I κ}
    {W : World I ω} {s : Closed I κ ω} {post : ω → List (Event I) → I.Status → Prop}

theorem scalarIsa_lift (defined : Defined scalarIsa h K W s) :
    Defined x86Isa h K W s ∧ Closed.Simulates scalarIsa h K W s x86Isa Closed.EqUpToRest :=
  subsetSuffices I κ ω lambekScalarSubset (fun _ _ _ => true) h K W s
    (fun _ _ _ _ => rfl) defined

private theorem sameStatus {t u : Closed I κ ω} (same : t.EqUpToRest u) :
    t.status = u.status :=
  have eq := congrArg (fun m : UserMachine I κ => m.status) same.2.1
  eq

theorem scalarIsa_lift_partial (ok : Partial scalarIsa h K W s post) :
    Partial x86Isa h K W s post := by
  obtain ⟨defined, sim⟩ := scalarIsa_lift ok.1
  refine ⟨defined, fun u status reach ended => ?_⟩
  obtain ⟨t, seen, same⟩ := sim.reachable u reach
  have result := ok.2 t status seen ((sameStatus same).trans ended)
  rw [same.1] at result
  exact result

theorem scalarIsa_lift_total (ok : Total scalarIsa h K W s post) :
    Total x86Isa h K W s post := by
  refine ⟨scalarIsa_lift_partial ok.1, fun run fair => ?_⟩
  obtain ⟨q, _, same, fair'⟩ := (scalarIsa_lift ok.1.1).2.runs run
  obtain ⟨n, ended⟩ := ok.2 q (fair' fair)
  exact ⟨n, (sameStatus (same n)) ▸ ended⟩

end Lift

def portableBytes (fs : List Feature) (bs : List Byte) (i : Instr) : Prop :=
  bs ∈ portableEncodings (Encode.baseline .long64 fs) i

namespace portableBytes
variable {fs : List Feature} {bs : List Byte} {i : Instr} {h : UserConfig}

theorem decode (bytes : portableBytes fs bs i) {cpu : CpuModel}
    (supports : fs.all cpu.has = true) (apx : Bool) :
    decodeBytes ⟨cpu, .long64, apx, false⟩ bs = some i :=
  portableEncodingsDecode _ _ _ _ (Encode.extends_baseline supports) bytes

theorem decodes (bytes : portableBytes fs bs i) (supports : h.Supports fs) :
    ∀ j, Decodes (h.cfg.cpu j) bs i :=
  fun j => bytes.decode (supports j)

variable {a : IntRegs} {v : View interface State} {f : Footprint}

/-- Supply precisely the fetch premise of both Linux program step rules.
The subset alone cannot guarantee that the bytes decode to this instruction. -/
theorem fetches (bytes : portableBytes (scalarFeatures i) bs i)
    (scalar : scalarOp i = true) (enabled : scalarEnabled h.osxsave i = true)
    (supports : h.Supports (scalarFeatures i))
    (code : PointsTo v.kernel.space f v.mem .execute a.rip.toNat bs)
    (low : a.rip.toNat + bs.length ≤ 2 ^ 47) :
    Fetches lambekScalarSubset h f a v bs i (a.rip + Bits.ofNat 64 bs.length) := by
  refine ⟨code, low, bytes.decodes supports, rfl, fun r o _ => ?_⟩
  exact Bool.and_eq_true_iff.mpr ⟨scalar,
    (congrArg (fun os => scalarEnabled os i) o.system.osxsave).trans enabled⟩

theorem xgetbv {ω : Type} {e host A launch} {W : World interface ω}
    (bytes : portableBytes [.xsave] bs (.state .xgetbv))
    (ready : ReadyHost e host A launch W) (enabled : host.osxsave = true)
    (code : PointsTo v.kernel.space f v.mem .execute a.rip.toNat bs)
    (low : a.rip.toNat + bs.length ≤ 2 ^ 47) :
    Fetches lambekScalarSubset host.config f a v bs (.state .xgetbv)
      (a.rip + Bits.ofNat 64 bs.length) :=
  fetches bytes rfl enabled (ready.xsave enabled) code low

/-- Slice executable image bytes at a load-base-relative offset. Unlike a
universal CPU premise, the host-specific support premise admits XGETBV. -/
theorem inCode {base : Nat} {code : List Byte} {off : Nat}
    (bytes : portableBytes (scalarFeatures i) bs i)
    (scalar : scalarOp i = true) (enabled : scalarEnabled h.osxsave i = true)
    (supports : h.Supports (scalarFeatures i))
    (held : PointsTo v.kernel.space f v.mem .execute base code)
    (rip : a.rip = Bits.ofNat 64 (base + off))
    (slice : (code.drop off).take bs.length = bs)
    (low : base + code.length ≤ 2 ^ 47) :
    Fetches lambekScalarSubset h f a v bs i (Bits.ofNat 64 (base + off + bs.length)) := by
  have size := congrArg List.length slice
  simp only [List.length_take, List.length_drop] at size
  have nonempty : bs ≠ [] := by
    rintro rfl
    have decoded := bytes.decode (supports 0) false
    contradiction
  have pos := List.length_pos_iff.mpr nonempty
  have here : a.rip.toNat = base + off := rip ▸ Nat.mod_eq_of_lt (by omega)
  have part := (held.drop off).take bs.length
  rw [slice, ← here] at part
  unfold Bits.ofNat at rip ⊢
  rw [BitVec.ofNat_add, ← rip]
  exact bytes.fetches scalar enabled supports part (by omega)

end portableBytes
end LambekX86Proof
