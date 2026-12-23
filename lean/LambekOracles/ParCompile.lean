import LambekOracles.Elf32Linux
import LambekOracles.Elf32Thumb
import LambekOracles.Elf32RiscV
import LambekBackend.Native.V5
import LambekOracles.Elf64A64
import LambekOracles.MachO64A64

/-! Host-side parallel execution of the optimizer and native pipeline. Each wave maps over
immutable inputs. Only the ordered join can affect the next wave's layout. -/
namespace LambekOracles.ParCompile
open LambekSpec LambekBackend

def parseJobs (value : String) : Except String Nat := do
  let some (n+1) := value.toNat? | throw "expected a positive integer for --jobs"
  return n+1

/-- Assign the longest jobs first. Scatter before sequencing the results so
even the first error is independent of task assignment and completion order. -/
private def waveWeighted (jobs : Nat) (weight : α → Nat) (xs : List α) (work : α → Except String β) :
    Except String (List β) := do
  let n := xs.length
  if jobs <= 1 || n <= 1 then return ← xs.mapM work
  let items := xs.zipIdx.map fun (x,i) => (weight x,i,x)
  if items.foldl (fun w item => w + item.1) (0 : Nat) < 512 then return ← xs.mapM work
  let k := min jobs n
  let mut loads := Array.replicate k 0
  let mut bins := Array.replicate k ([] : List (Nat × α))
  for (w,i,x) in items.mergeSort (fun a b => a.1 >= b.1) do
    let mut best := 0
    for j in [1:k] do
      if loads[j]! < loads[best]! then best := j
    loads := loads.modify best (· + max 1 w)
    bins := bins.modify best ((i,x) :: ·)
  -- In a native executable LEAN_NUM_THREADS=1 serializes .default tasks.
  -- Use one dedicated worker per bin so -j remains independent of Lake.
  let tasks := bins.map fun bin =>
    Task.spawn (prio := .dedicated) fun _ => bin.map fun (i,x) => (i, work x)
  let mut out := Array.replicate n (.error "missing wave result" : Except String β)
  for task in tasks do
    for (i,r) in task.get do out := out.set! i r
  out.toList.mapM id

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

private def verifyIn (jobs : Nat) (env : Verify.Env) : Except String Unit := do
  checkDecls env
  let checked ← waveWeighted jobs Func.numVals env.funcs fun f => do
    let some edge := Verify.checkFunc env f | throw "invalid function"
    return edge
  if !env.hasRec && !Verify.acyclic checked then throw "recursive call graph"

private def parVerify (jobs : Nat) (p : Prog) : Except String Verify.Env := do
  let some env := Verify.index p | throw "duplicate ID or invalid pack dependency"
  verifyIn jobs env
  return env

private def parCollectTypes (jobs : Nat) (env : Verify.Env) : Except String ProgTypes := do
  let entries ← waveWeighted jobs Func.numVals env.funcs fun f => do
    let some ft := FuncTypes.build env f | throw "invalid function types"
    return (f.id,ft)
  return entries.foldl (fun t (id,ft) => t.put id ft) Verify.Table.nil

open Passes hiding CertLivePlan

-- The program is env.toProg. Keep its index and collectProgTypes result
-- together, and commit all three only after a successful attempt.
private structure Checked where
  env : Verify.Env
  ts : ProgTypes

private inductive Phase where
  | structural (phase : StructOpt.Phase)
  | memory
  | algebra

-- Replay walks both expressions and compares register contexts at cuts.
-- Value counts alone put several large control-flow graphs in one bin.
private def replayWeight (f d : Func) : Nat :=
  (1 + f.numVals + d.numVals) * (StructOpt.cost f.body + StructOpt.cost d.body)

-- Mirror attempt and the hypotheses of draft_refines. The ordered join
-- selects the same first failing source function as StructOpt.inspect.
private def attempt (jobs : Nat) (phase : Phase) (s : Checked) (edits : StructOpt.Edits)
    (retry : Option Func := none) : Except (List Func) Checked := do
  let p := s.env.toProg
  let q := StructOpt.batch p edits
  if q.funcs = p.funcs then return s
  let some envQ := Verify.index q | throw []
  let .ok us := parCollectTypes jobs envQ | throw []
  let g : StructOpt.World := ⟨p,q,s.ts,us,rfl,rfl,rfl,rfl,rfl,rfl⟩
  -- Dispatch on the whole wave here and in isolated preflight. Lean can
  -- push a function-valued match (including cleanIndex) into each worker.
  let replay (test : Func → Func → Bool) : Except String (List (Option Func)) := do
    -- Only success matters on retry. Recheck a second rejection in the new
    -- world first. If it passes, the whole batch must still pass as usual.
    if let some f := retry then
      unless test f (StructOpt.edit edits f) do return [some f]
    waveWeighted jobs (fun (f,d) => replayWeight f d) (p.funcs.zip q.funcs)
      fun (f,d) => pure (if test f d then none else some f)
  let checked := match phase with
    | .structural _ => replay fun f d =>
      (StructOpt.check g (StructOpt.checkFuel f d) false [] (StructOpt.Start f) (StructOpt.Start d)).ok
    | .memory => replay fun f d =>
      (MemOptConc.Replay.checkMode g (StructOpt.samePC f.body d.body)
        (MemOptConc.Replay.checkFuel f d) false [] (MemOptConc.Replay.Start f) (MemOptConc.Replay.Start d)).ok
    | .algebra =>
      let ci := AlgOpt.Replay.cleanIndex p
      replay fun f d => (AlgOpt.Replay.checkPair g ci (StructOpt.samePC f.body d.body) f d
        (AlgOpt.Replay.checkFuel f d)).ok
  let .ok results := checked | throw []
  let failed := results.filterMap id
  unless failed.isEmpty do throw failed
  let .ok () := verifyIn jobs envQ | throw []
  return ⟨envQ,us⟩

private def validateEdits (jobs : Nat) (phase : Phase) (s : Checked) (edits : StructOpt.Edits) :
    Except String Checked := do
  -- StructOpt.run goes straight to isolated preflight. Only memory and
  -- algebra retry with the first rejected proposal restored.
  let result := match phase, attempt jobs phase s edits with
    | .structural _, r => r
    | _, .error (f::rest) => attempt jobs phase s (edits.put f.id f) rest.head?
    | _, r => r
  if let .ok dst := result then return dst
  let p := s.env.toProg
  let isolated (edit : Func → Func) :=
    waveWeighted jobs (fun f => replayWeight f ((edits.get f.id).getD f))
      p.funcs fun f => pure (edit f)
  let funcs ← match phase with
    | .structural k => isolated (StructOpt.editIn p k (some s.env) (some s.ts))
    | .memory => isolated (MemOptConc.Replay.editIn p edits (some s.env) (some s.ts))
    | .algebra =>
      let ci := AlgOpt.Replay.cleanIndex p
      isolated (AlgOpt.Replay.editIn p ci edits (some s.env) (some s.ts))
  let patch := StructOpt.funcIndex {p with funcs}
  return (attempt jobs phase s patch).toOption.getD s

private def structural (jobs : Nat) (s : Checked) (k : StructOpt.Phase) : Except String Checked := do
  let proposals ← waveWeighted jobs Func.numVals s.env.funcs fun f =>
    pure ((StructOpt.propose k s.env f).map (f.id, ·))
  let edits := proposals.foldl (fun (t : StructOpt.Edits) entry => match entry with
    | some (id,d) => t.put id d
    | none => t) Verify.Table.nil
  validateEdits jobs (.structural k) s edits

-- Replay.runWith constructs both drafts from the same source. Only
-- cleanup starts from the validated intermediate program.
private def memory (jobs : Nat) (s : Checked) : Except String Checked := do
  let p := s.env.toProg
  let plain := !p.usesAtomics
  let draft := fun probes => do
    let funcs ← waveWeighted jobs Func.numVals p.funcs fun f =>
      pure ((MemOptConc.preflight p s.env s.ts plain f probes).getD f)
    pure {p with funcs}
  let proposed ← draft true
  if proposed.funcs = p.funcs then return s
  let mid ← validateEdits jobs .memory s (StructOpt.funcIndex proposed)
  if mid.env.funcs = p.funcs then return mid
  let goal ← draft false
  if mid.env.funcs = goal.funcs then return mid
  let edits := StructOpt.funcIndex goal
  let result ← validateEdits jobs .memory mid edits
  if MemOptConc.Replay.finished p goal result.env.toProg then return result
  validateEdits jobs .memory s edits

private def algebra (jobs : Nat) (s : Checked) : Except String Checked := do
  let p := s.env.toProg
  let plain := !p.usesThreads && !p.usesAtomics
  let funcs ← waveWeighted jobs Func.numVals p.funcs fun f => pure <|
    match s.ts.get f.id with
    | some ft => AlgOpt.propose p.wordWidth ft plain f
    | none => f
  validateEdits jobs .algebra s (StructOpt.funcIndex {p with funcs})

private def fullOptPar (jobs : Nat) (env : Verify.Env) : Except String Verify.Env := do
  let mut s : Checked := ⟨env,← parCollectTypes jobs env⟩
  for k in [StructOpt.Phase.frame, .frame, .inlineLeaf, .rotate, .unfold] do
    s ← structural jobs s k
  -- Fuse the two maps of localOptProg. Its verification follows from
  -- WfProgRefines.of_localOptProg, as in fullOptProg_refines.
  let p := s.env.toProg
  let funcs ← waveWeighted jobs Func.numVals p.funcs fun f =>
    pure (renumberFunc (localPass p.wordWidth f))
  let some env := Verify.index {p with funcs} | throw "invalid local optimization index"
  let m ← memory jobs ⟨env,← parCollectTypes jobs env⟩
  return (← algebra jobs m).env

private def prepare (jobs : Nat) (p : Prog) (runOpt : Bool) (certLive : CertLivePlan) :
    Except String (Verify.Env × CertLivePlan) := do
  -- Keep CertTransport.pipeline and its atomic (program, plan) fallback
  -- intact. Avoid marking the source MT before any sequential optimizer.
  let parallelOpt := jobs > 1 && certLive.isEmpty
  let env ← parVerify (if runOpt && !parallelOpt then 1 else jobs) p
  if !runOpt then return (env, certLive)
  if parallelOpt then return (← fullOptPar jobs env, [])
  -- fullOptWithPlan_refines.verify applies now that the source has passed verification.
  let (q, certQ) := Passes.fullOptWithPlan p certLive
  let some envQ := Verify.index q | throw "invalid declaration index"
  return (envQ, certQ)

def optimize (jobs : Nat) (p : Prog) (certLive : CertLivePlan := []) :
    Except String (Prog × CertLivePlan) := do
  let (env, cert) ← prepare jobs p true certLive
  return (env.toProg, cert)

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
  let funcs ← waveWeighted jobs Func.numVals env.funcs (allocate arch env dead certLive certified)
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
  let fs ← waveWeighted jobs (fun fr => fr.1.classes.size) (p.funcs.zip rs) fun (f,r) => do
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
