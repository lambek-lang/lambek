import LambekOracles.Elf32Linux
import LambekOracles.Elf32Thumb
import LambekOracles.Elf32RiscV
import LambekBackend.Native.V5
import LambekOracles.Elf64A64
import LambekOracles.MachO64A64

/-! Host-side parallel execution of the native pipeline. Each wave maps over
immutable inputs. Only the ordered join can affect the next wave's layout. -/
namespace LambekOracles.ParCompile
open LambekSpec LambekBackend

def parseJobs (value : String) : Except String Nat := do
  let some (n+1) := value.toNat? | throw "expected a positive integer for --jobs"
  return n+1

/-- Launch all contiguous chunks before waiting for any of them. Splitting
the remainder among the first workers keeps chunk sizes within one. -/
private def wave (jobs : Nat) (xs : List α) (work : α → Except String β) :
    Except String (List β) := do
  if jobs <= 1 || xs.length <= 1 then return ← xs.mapM work
  let n := xs.length
  let k := min jobs n
  let mut rest := xs
  let mut tasks := #[]
  for i in [:k] do
    let (chunk, tail) := rest.splitAt (n / k + if i < n % k then 1 else 0)
    rest := tail
    tasks := tasks.push (Task.spawn (prio := .dedicated) fun _ => chunk.mapM work)
  return (← tasks.toList.mapM Task.get).flatten

-- The declaration prefix of verifyProg, after the single index construction.
private def checkDecls (p : Verify.Env) : Except String Unit := do
  if !Verify.schemaOK p then throw "invalid schema"
  if !Verify.packsOK p then throw "invalid pack table"
  if (p.functions.get p.main).isNone then throw "invalid function table"
  if !p.sigs.all (fun e => Verify.validSig p e.2) then throw "invalid signature table"
  if !p.statics.all (Verify.staticOK p) then throw "invalid static declaration"
  if (!p.hasExtern && !p.externs.isEmpty) ||
      !p.externs.all (fun e => Verify.validSig p e.sig) then throw "invalid extern declaration"
  if !p.iface.all (Verify.links p) then throw "invalid interface"

private def prepare (jobs : Nat) (p : Prog) (runOpt : Bool) (certLive : CertLivePlan) :
    Except String (Verify.Env × CertLivePlan) := do
  let some env := Verify.index p | throw "duplicate ID or invalid pack dependency"
  checkDecls env
  let checked ← wave jobs p.funcs fun f => do
    let some edge := Verify.checkFunc env f | throw "invalid function"
    return edge
  if !p.hasRec && !Verify.acyclic checked then throw "recursive call graph"
  if !runOpt then return (env, certLive)
  -- fullOptWithPlan_refines.verify applies now that the source has passed verification.
  let (q, certQ) := Passes.fullOptWithPlan p certLive
  let some envQ := Verify.index q | throw "invalid declaration index"
  return (envQ, certQ)

private def allocate (arch : ArchId) (env : Verify.Env) (dead : DeadSites)
    (certLive : CertLivePlan) (certified : Bool) (f : Func) :
    Except String MSSAFunc := do
  let s ← ISel.function arch env dead f certLive
  let src := {env.toProg with funcs := [f]}
  let selected : CapMachProg :=
    { arch, funcs := [s], statics := src.statics, externs := src.externs, main := src.main
      deadArms := dead, certLive }
  -- V1's reference is this very selection (checkSched_refl). funcABI reads
  -- the pack table and the current signature, independent of other functions.
  unless V1.wellFormed arch src selected do throw "V1 rejected instruction selection"
  let unsplit := certified && V5.scalarSoloFunc arch env dead f
  let t := {s with body := Schedule.expr s.depRegs {} s.body (!unsplit)}
  -- V2 headers cannot commute. The full replay therefore factors at headers.
  let scheduled := {selected with funcs := [t]}
  unless V2.replay (V2.trace selected) (V2.trace scheduled) do throw "V2 rejected schedule"
  if unsplit then
    let r ← V5.allocateVirtual arch (← V5.virtualFunc scheduled)
    unless ValMach.checkFunc env certLive f r do throw "invalid allocated MSSA translation"
    return r
  -- Check before eraseFunc specializes joins or splits live ranges.
  if arch == .x86_64 && V5.uncoalesced s t then
    unless V5.checkMachFunc arch env dead certLive f (← V5.virtualFunc scheduled) do
      throw "invalid virtual MSSA translation"
  let r ← allocateFunc arch (eraseFunc t)
  unless V3.checkPair arch (t,r) do throw "V3 rejected spill insertion"
  return r

private def machine (jobs : Nat) (arch : ArchId) (p : Prog) (dead : DeadSites) (runOpt : Bool)
    (certLive : CertLivePlan) (certified : Bool := false) : Except String MSSAProg := do
  unless p.wordWidth == arch.wordWidth do throw "program word width does not match target"
  let (env, certLive) ← prepare jobs p runOpt certLive
  unless dead.all (fun t => (env.functions.get t.1).isSome) do throw "unknown dead-arm function"
  unless certLive.all (fun t => (env.functions.get t.1).isSome) do throw "unknown certified function"
  let funcs ← wave jobs env.funcs (allocate arch env dead certLive certified)
  -- V2 and V3 share unchanged metadata and one output per input by construction.
  let m : MSSAProg := ⟨arch,funcs,env.statics,env.externs,env.main,dead⟩
  unless Verify.unique (m.funcs.map MSSAFunc.id) do throw "V4 rejected register allocation"
  return m

/-- Unary physical well-formedness (frame alignment, jump bounds, instruction
encoding roundtrip, ghost erasure, LSE absence, and ordering events). Does not
prove semantic equivalence against MSSA; full replay is checked by `V5.replay`
or `LambekX86Proof`. -/
private def validate (p : MSSAProg) (src : Option MSSAFunc) (nf : NativeFunc) :
    Except String Unit := do
  let phys : NativePhysProg := ⟨p.arch,[nf],p.statics,p.externs,p.main,none⟩
  unless V5.wellFormedFunc p.arch nf && V5.zeroGhosts phys &&
      (p.arch != .aarch64 || V5.zeroLSE phys) &&
      (p.arch == .x86_64 || V5.regdepZeroBarrier {p with funcs := src.toList} phys) do
    throw "V5 rejected physical code"

private def lower (jobs : Nat) (p : MSSAProg) (encode : NativeFunc → Except String α) :
    Except String (FuncId × List α) := do
  let (rs,thunks) := NativeLower.plan p
  let fs ← wave jobs (p.funcs.zip rs) fun (f,r) => do
    unless V4.valid p f do throw "V4 rejected register allocation"
    unless SW.valid p.arch f do throw "unbalanced shrink wrapping"
    let nf ← NativeLower.function p thunks f r
    validate p (some f) nf
    return (nf.id, ← encode nf)
  let wrappers ← thunks.mapM fun (fn,id) => do
    let some f := p.funcs.find? (·.id == fn) | throw "unknown worker"
    let nf ← NativeLower.thunk p.arch id f
    validate p none nf
    return (nf.id, ← encode nf)
  let some main := p.funcs.find? (·.id == p.main) | throw "missing main"
  let mut all := fs ++ wrappers
  let mut entry := p.main
  if main.abi.sretBytes > 0 then
    entry := all.foldl (fun n f => max n (f.1+1)) 0
    let nf ← NativeLower.startup p.arch main entry
    validate p none nf
    all := all ++ [(nf.id, ← encode nf)]
  unless Verify.unique (all.map Prod.fst) do throw "V5 rejected physical code"
  return (entry, all.map Prod.snd)

def verifyOnly (jobs : Nat) (arch : ArchId) (p : Prog) (dead : DeadSites) (runOpt : Bool)
    (certLive : CertLivePlan := []) (certified : Bool := false) : Except String Unit := do
  let m ← machine jobs arch p dead runOpt certLive certified
  discard <| lower jobs m (fun _ => pure ())

def parseBoard (arch : ArchId) (board : Option String) (uf2 : Bool) :
    Except String (Option BoardConfig) := do
  if uf2 && board != some "rp2350" then throw "--uf2 requires --board rp2350"
  match arch, board with
  | _, none => return none
  | .thumbv8m, some "mps2-an505" => return some .mps2An505
  | .riscv32, some "qemu-virt-rv32" => return some .qemuVirtRv32
  | .thumbv8m, some "rp2350" | .riscv32, some "rp2350" => return some .rp2350
  | _, some name => throw s!"unsupported board for target: {name}"

-- MMIO pointers are input ports. A main explicitly requesting the board
-- port after its zero word receives SysTick RVR, virt CLINT MSIP, or
-- RP2350 UARTDR. Other signatures pay no address materialization cost.
private def mmioPort (p : Prog) (cfg : BoardConfig) (arch : ArchId) : Option Nat := do
  let f ← p.funcs.find? (·.id == p.main)
  let [(_, .bits (.int .u32)), (_, .mmioPtr .u32)] := f.paramVals | none
  if cfg.ioMode == .uartRp2350 then return 0x40070000
  match arch with
  | .thumbv8m => return 0xe000e014
  | .riscv32 => return 0x02000000
  | _ => none

def image (jobs : Nat) (arch : ArchId) (p : Prog) (dead : DeadSites) (runOpt symbols : Bool)
    (certLive : CertLivePlan := []) (board : Option BoardConfig := none) (uf2 : Bool := false)
    (certified : Bool := false) : Except String ByteArray := do
  if !arch.isBareMetal && board.isSome then throw "board requires a bare-metal target"
  if uf2 && !board.any (·.emitPicobin) then throw "UF2 requires RP2350"
  let m ← machine jobs arch p dead runOpt certLive certified
  let ss := m.statics.map fun s => PhysStatic.mk s.id s.align s.bytes s.relocs
  match arch with
  | .x86_64 =>
    let (entry,fs) ← lower jobs m Phys.xfunc
    emitNativeProg entry ss fs symbols
  | .aarch64 =>
    let (entry,fs) ← lower jobs m Phys.afunc
    emitNativeProgA64 entry ss fs symbols
  | .armv6 =>
    let (entry,fs) ← lower jobs m Phys.a32func
    Elf32Linux.emitArm32 entry ss fs symbols
  | .thumbv8m =>
    let (entry,fs) ← lower jobs m Phys.t2func
    let cfg := board.getD .mps2An505
    Elf32Thumb.emit cfg entry ss fs symbols uf2 (mmioPort p cfg arch)
  | .riscv32 =>
    let (entry,fs) ← lower jobs m Phys.rv32func
    let cfg := board.getD .qemuVirtRv32
    Elf32RiscV.emit cfg entry ss fs symbols uf2 (mmioPort p cfg arch)

def imageDarwinA64 (jobs : Nat) (p : Prog) (dead : DeadSites) (runOpt symbols : Bool)
    (certLive : CertLivePlan := []) : Except String ByteArray := do
  let m ← machine jobs .aarch64 p dead runOpt certLive
  let ss := m.statics.map fun s => PhysStatic.mk s.id s.align s.bytes s.relocs
  let (entry,fs) ← lower jobs m Phys.afunc
  emitNativeMachOA64 entry ss fs symbols

end LambekOracles.ParCompile
