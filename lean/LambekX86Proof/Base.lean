import LambekSpec.ConcSoloCollapse
import LambekSpec.Passes.Refines
import X86User.Correct
import X86Demo.Output
import X86Demo.ProofInfra.Wp
import X86Demo.ProofInfra.Proofs.Calls
import X86Demo.ProofInfra.Proofs.Start

/-! Host assumptions and observable behavior for closed Solo x86-64 programs. -/
namespace LambekX86Proof
open X86 X86.User X86.User.Linux

variable {ω : Type}

/-- Placement checks belong to `AllocRequest.outcome`, even for an arbitrary answer.
Excluding demand paging keeps buffer accesses out of the fault-in protocol. -/
def ValidAllocator (A : Allocator) : Prop := A.demandPaged = false

theorem validAllocator_any : ValidAllocator Allocator.any := rfl

theorem validAllocator_grantingUpTo :
    ∀ m c k, ValidAllocator (Allocator.grantingUpTo m c k) := fun _ _ _ => rfl

/-- The progress obligation of `KernelWp.receive` needs an admissible offer in
addition to the promise to reply. A write may succeed one byte at a time. -/
structure PassiveWorld (W : World interface ω) : Prop where
  still : ∀ w t a w', ¬ W.Moves w t a w'
  free : ∀ w t, W.willMove w t = false
  initial : ∃ w, W.Initial 1#64 w
  due : ∀ w t q, transfers writeCalls 1#64 q = true →
    W.describes w t q = true ∧ W.willReply w t q = true
  offered : ∀ w t (bytes : List Byte) (count : U64), bytes ≠ [] → count.toNat = bytes.length →
    ∃ a : SyscallReply, Sent bytes.length a ∧ ∃ w',
      W.Replies w t (.syscall .write [.value 1#64, .input bytes, .value count] false) a w'
  reliable : ∀ w t q a w', transfers writeCalls 1#64 q = true → W.Replies w t q a w' →
    movedNothing (.reply t q a) = false ∧ raisedSignal (.reply t q a) = none

theorem PassiveWorld.passive {W : World interface ω} (world : PassiveWorld W) : W.Passive :=
  World.Passive.of_still world.still world.free

theorem passiveWorld_reliableOutput : PassiveWorld (World.reliableOutput 1#64) where
  still _ _ _ _ := nofun
  free _ _ := rfl
  initial := ⟨(), rfl⟩
  due _ _ _ h := ⟨h, h⟩
  offered _ _ _ _ nonempty _ :=
    ⟨⟨1#64, [], none⟩, ⟨rfl, .inr (List.length_pos_iff.mpr nonempty)⟩, (), fun _ => ⟨rfl, rfl⟩⟩
  reliable _ _ _ _ _ transfer reply := reply transfer

def soloSyscalls : List Sysno := [.membarrier, .mmap, .munmap, .write, .exit_group]

structure ReadyHost (e : Evidence) (h : Host) (A : Allocator) (launch : Launch)
    (W : World interface ω) : Prop where
  host : h.Valid e
  allocator : ValidAllocator A
  launchValid : launch.valid = true
  passes : ∀ call ∈ soloSyscalls, launch.seccomp.Passes call
  world : PassiveWorld W

theorem ReadyHost.xsave {e h A launch} {W : World interface ω}
    (ready : ReadyHost e h A launch W) (enabled : h.osxsave = true) :
    h.config.Supports [.xsave] :=
  (ready.host.config.osxsave enabled).1

/-- A world can promise to accept output independently of which file
descriptors the loader installs. The demo's write rule needs both. -/
theorem ReadyHost.plain {e h A launch} {W : World interface ω}
    (ready : ReadyHost e h A launch W) (outputOpen : 1 ∈ launch.descriptors)
    (x : ProcessImage) : (x.state h.boot launch).Plain 0 :=
  ProcessImage.plain ⟨ready.passes .write (by simp [soloSyscalls]),
    ready.passes .exit_group (by simp [soloSyscalls])⟩ outputOpen

/-! ## Observations -/

/-- `rt_io_emit` prepends the remainder digit to a buffer, including for zero. -/
def decimalInto (n : Nat) (tail : List Byte) : List Byte :=
  let next := Bits.ofNat 8 (48 + n % 10) :: tail
  if n < 10 then next else decimalInto (n / 10) next
termination_by n
decreasing_by omega

def formatU64Decimal (v : UInt64) : List Byte := decimalInto v.toNat [10#8]

def formatIoLog (io : List UInt64) : List Byte := io.flatMap formatU64Decimal

theorem formatIoLog_append (xs ys : List UInt64) :
    formatIoLog (xs ++ ys) = formatIoLog xs ++ formatIoLog ys :=
  List.flatMap_append

def isSoloEvent (ev : Event interface) : Bool :=
  isTransfer writeCalls 1#64 ev ||
  match ev with
  | .notice _ (.allocRefused (.call .mmap) _ _ _) => true
  | .notice _ (.allocRefused (.call .munmap) _ _ _) => true
  | _ => false

theorem isSoloEvent_of_transfer {ev : Event interface}
    (h : isTransfer writeCalls 1#64 ev = true) : isSoloEvent ev = true :=
  Bool.or_eq_true_iff.mpr (.inl h)

def soloTraceOk (tr : List (Event interface)) : Bool :=
  tr.all isSoloEvent

theorem soloTraceOk_append {tr₁ tr₂ : List (Event interface)}
    (h₁ : soloTraceOk tr₁ = true) (h₂ : soloTraceOk tr₂ = true) :
    soloTraceOk (tr₁ ++ tr₂) = true :=
  List.all_append.trans (Bool.and_eq_true_iff.mpr ⟨h₁, h₂⟩)

/-- The observation trace of a Solo stdout run cannot hide MMIO. The byte
comparison permits the kernel to split one emission over several writes. -/
def ObsTraceMatches (obs : LambekSpec.Passes.ObsTrace) (tr : List (Event interface)) : Prop :=
  ∃ io : List UInt64, obs = io.map LambekSpec.Passes.ObsEvent.io ∧
    soloTraceOk tr = true ∧ output 1#64 tr = formatIoLog io

theorem obsTraceMatches_io (io : List UInt64) (tr : List (Event interface)) :
    ObsTraceMatches (io.map LambekSpec.Passes.ObsEvent.io) tr ↔
      soloTraceOk tr = true ∧ output 1#64 tr = formatIoLog io := by
  constructor
  · rintro ⟨xs, eq, ok, out⟩
    have same : io = xs := (List.map_inj_right (f := LambekSpec.Passes.ObsEvent.io)
      (fun _ _ h => LambekSpec.Passes.ObsEvent.io.inj h)).mp eq
    exact ⟨ok, same.symm ▸ out⟩
  · exact fun h => ⟨io, rfl, h⟩

theorem ObsTraceMatches.append {xs ys tr₁ tr₂}
    (first : ObsTraceMatches xs tr₁) (second : ObsTraceMatches ys tr₂) :
    ObsTraceMatches (xs ++ ys) (tr₁ ++ tr₂) := by
  obtain ⟨left, rfl, ok₁, out₁⟩ := first
  obtain ⟨right, rfl, ok₂, out₂⟩ := second
  refine ⟨left ++ right, List.map_append.symm, ?_, ?_⟩
  · exact List.all_append.trans (Bool.and_eq_true_iff.mpr ⟨ok₁, ok₂⟩)
  · rw [formatIoLog_append, ← out₁, ← out₂]
    exact List.flatMap_append

/-! ## Raw executions -/

open LambekSpec (RawProgTypes RawState RawChoice runRaw noRawExtern zeroMmio)

/-- The image determines code and static addresses. No arguments, ambient
extern oracle or caller-supplied initial registers are available. -/
def RawStart (p : LambekSpec.Prog) (types : RawProgTypes) (s : RawState) : Prop :=
  LambekSpec.Solo.Program p ∧ p.hasExtern = false ∧ RawProgTypes.build p = some types ∧
  ∃ code start, LambekSpec.CodeAddrsOk p code ∧ LambekSpec.initRawState p [] code start = some s

/-- A finite execution can also witness a prefix of a diverging program. -/
def RawReachable (p : LambekSpec.Prog) (s : RawState) : Prop :=
  ∃ types first limit choices, RawStart p types first ∧
    runRaw p types zeroMmio noRawExtern limit choices first = s ∧
    s.status ≠ .stuck ∧ s.mmioLog = []

/-- `rt_exit` takes its explicit argument. The startup stub passes the first
word of the return value of main to `exit_group`. Linux keeps its low byte. -/
def RawRunOutcome (p : LambekSpec.Prog) (io : List UInt64) (exitCode : UInt8) : Prop :=
  ∃ s, RawReachable p s ∧ s.ioLog = io ∧ ∃ v : UInt64, v.toUInt8 = exitCode ∧
    (s.status = .exited v ∨ ∃ rest, s.status = .halted (.word v :: rest))

/-- Require a start and termination along every non-stuck stream of placement
and allocation choices, for every initial layout and stack limit. -/
def RawTerminates (p : LambekSpec.Prog) : Prop :=
  (∃ types s, RawStart p types s) ∧
  ∀ types s, RawStart p types s → ∀ limit (choices : Nat → RawChoice),
    let run := fun n => runRaw p types zeroMmio noRawExtern limit ((List.range n).map choices) s
    (∀ n, (run n).status ≠ .stuck) → ∃ n, (run n).status ≠ .running

/-- A refusal must be visible at the end of the trace. An arbitrary nonzero
exit, a successful short write or a failure earlier in the run is insufficient. -/
def Refusal : Event interface → Prop
  | .notice _ (.allocRefused (.call .mmap) _ _ _) => True
  | .reply t (.syscall call args cut) a =>
    isTransfer writeCalls 1#64 (.reply t (.syscall call args cut) a) = true ∧
      isErrno a.result = true
  | _ => False

/-- A trace alone cannot identify the faulting address. A guard-page proof
must establish the cause of SIGSEGV at the faulting instruction. -/
def ResourceAbort (tr : List (Event interface)) (status : ExitStatus) : Prop :=
  (soloTraceOk tr = true ∧ status = .killed SIGSEGV) ∨
  ∃ past last code, tr = past ++ [last] ∧ soloTraceOk past = true ∧ Refusal last ∧
    code ≠ 0#8 ∧ status = .exited code

/-- Only observations and the final Linux status cross the boundary. An
abort may interrupt an emission, so the prefix is measured in bytes. -/
def MatchesOrResourceAbort (p : LambekSpec.Prog) (tr : List (Event interface))
    (status : ExitStatus) : Prop :=
  (∃ io code, RawRunOutcome p io code ∧ soloTraceOk tr = true ∧
    output 1#64 tr = formatIoLog io ∧ status = .exited code.toBitVec) ∨
  (ResourceAbort tr status ∧
    ∃ s, RawReachable p s ∧ output 1#64 tr <+: formatIoLog s.ioLog)

theorem RawRunOutcome.matchesTrace {p io code tr} (run : RawRunOutcome p io code)
    (obs : ObsTraceMatches (io.map LambekSpec.Passes.ObsEvent.io) tr) :
    MatchesOrResourceAbort p tr (.exited code.toBitVec) :=
  have ⟨ok, out⟩ := (obsTraceMatches_io io tr).mp obs
  .inl ⟨io, code, run, ok, out, rfl⟩

/-! ## Static, byte-granular ownership -/

/-- Physical addresses in the model are unbounded. Take the image of the
marked byte addresses under `toNat` so high addresses cannot wrap into text. -/
def soloFootprint (textFrames : U64 → Bool) : Footprint :=
  let text := fun a : PAddr => ∃ b : U64, b.toNat = a ∧ textFrames b = true
  { stable := fun _ => True, writable := fun a => ¬ text a, code := text }

theorem soloFootprint_valid (textFrames : U64 → Bool) : (soloFootprint textFrames).Valid :=
  fun _ code => ⟨trivial, fun writable => writable code⟩

theorem soloFootprint_code (textFrames : U64 → Bool) (a : U64) :
    (soloFootprint textFrames).code a.toNat ↔ textFrames a = true := by
  constructor
  · rintro ⟨b, eq, marked⟩
    exact BitVec.eq_of_toNat_eq eq ▸ marked
  · exact fun marked => ⟨a, rfl, marked⟩

theorem soloFootprint_writable (textFrames : U64 → Bool) (a : U64) :
    (soloFootprint textFrames).writable a.toNat ↔ textFrames a = false := by
  change (¬ (soloFootprint textFrames).code a.toNat) ↔ _
  rw [soloFootprint_code, Bool.not_eq_true]

end LambekX86Proof
