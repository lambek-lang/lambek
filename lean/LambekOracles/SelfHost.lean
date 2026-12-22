import LambekSpec.CodecBin
import LambekBackend.Native.V5
import LambekOracles.CodecBinFast
import LambekOracles.MachO64A64
import LambekOracles.Elf32Linux

/-! Solo compiler. Input: target byte (0 = Linux x86-64 ELF, 1 = Linux AArch64 ELF,
2 = Darwin arm64 Mach-O object, 3 = Linux ARMv6 ELF32), flags byte (bit 0 = optimize,
bit 1 = symbols), then one complete LIRB v1 program. Darwin links the object with the
system linker. -/
namespace LambekOracles.SelfHost
open LambekSpec LambekBackend LambekStd

inductive Target where
  | linuxX64 | linuxA64 | darwinA64 | linuxArmv6

def Target.arch : Target → ArchId
  | .linuxX64 => .x86_64
  | .linuxA64 | .darwinA64 => .aarch64
  | .linuxArmv6 => .armv6

-- As in ParCompile, function headers delimit V2 traces. V1 reads the common
-- ABI tables and V3 checks each allocation against its own scheduled tree.
-- Validator witnesses reduce to a Boolean. Reuse their scratch immediately,
-- before building the next representation of the same function.
private def checkPoints (a : TargetABI) (cs : RegAlloc.Classes) (h : RegAlloc.Homes) :
    List RegAlloc.Point → Bool
  | [] => true
  | p :: ps =>
    if withArenaMark p (fun q => q.valid && (RegAlloc.temporaries a cs h q).isSome) then
      checkPoints a cs h ps
    else false

private def shrinkWrapBatch (a : TargetABI) (f : MSSAFunc) (h : RegAlloc.Homes)
    (table : Array (List NativeReg)) : Nat → List RegAlloc.Point → Array (List NativeReg) × List RegAlloc.Point
  | 0, ps => (table, ps)
  | _, [] => (table, [])
  | k+1, p :: ps =>
    let rs := RegAlloc.writes a f.classes h p
    let next := table.modify (p.regions.headD 0) fun old => (rs ++ old).eraseDups
    shrinkWrapBatch a f h next k ps

private def shrinkWrapTable (a : TargetABI) (f : MSSAFunc) (h : RegAlloc.Homes)
    (table : Array (List NativeReg)) (ps : List RegAlloc.Point) : Nat → Array (List NativeReg)
  | 0 => table
  | fuel+1 =>
    match ps with
    | [] => table
    | _ =>
      let (next, rest) := withArenaCompact table fun t => shrinkWrapBatch a f h t 256 ps
      shrinkWrapTable a f h next rest fuel

private def shrinkWrapCompact (a : TargetABI) (f : MSSAFunc) (h : RegAlloc.Homes)
    (ps : List RegAlloc.Point) : ShrinkWrapPlan := Id.run do
  let table := shrinkWrapTable a f h (Array.replicate ps.length []) ps (ps.length / 256 + 2)
  let mut plan : ShrinkWrapPlan := {}
  for p in ps do
    let outer := RegAlloc.regionRegs table p.regions.tail
    if p.regions.head? == some p.site then
      let save := (table[p.site]?.getD []).filter (!outer.contains ·)
      if !save.isEmpty then plan := { plan with saves := (p.site,save)::plan.saves }
    if p.terminal then
      let restore := (RegAlloc.regionRegs table p.regions.reverse).reverse
      if !restore.isEmpty then plan := { plan with restores := (p.site,restore)::plan.restores }
  return { saves := plan.saves.reverse, restores := plan.restores.reverse }

private def allocateCompact (arch : ArchId) (f : MSSAFunc) : Except String MSSAFunc := do
  let ps := withArenaCompact f (RegAlloc.liveness arch)
  let a := withArenaCompact f.cc (targetABI arch)
  let g := withArenaCompact f fun f =>
    let s := withArenaCompact f fun f => RegAlloc.facts f ps
    let ev := withArenaCompact s fun s => RegAlloc.spillFunc a f.classes s ps
    let colors := withArenaCompact ev fun ev => RegAlloc.colorFunc a f.classes s ps ev
    let xs := RegAlloc.assignHomes arch.wordWidth f.classes s ps colors
    let slots := RegAlloc.layout arch.wordWidth f.classes xs
    { f with alloc := xs, spillCount := slots.length, spillLayout := slots
             roRemat := f.roRemat.filter fun (x,q) => (RegAlloc.fact s x).recipe == some q }
  let h := withArenaCompact g RegAlloc.homes
  unless checkPoints a f.classes h ps do
    throw s!"unsatisfied machine constraints in function {f.id}"
  let body := withArenaCompact g fun g => RegAlloc.spillExpr arch g h
  let sw := withArenaCompact g fun g => shrinkWrapCompact a g h ps
  return { g with spilledExpr := body, savedCalleeRegs := RegAlloc.protectedRegs a g, shrinkWrap := sw }

private def allocate (arch : ArchId) (env : Verify.Env) (f : Func) :
    Except String MSSAFunc := do
  let big := f.numVals ≥ 256
  let s ← if big then withArenaCompact f (ISel.function arch env []) else ISel.function arch env [] f
  let src := {env.toProg with funcs := [f]}
  let selected : CapMachProg := ⟨arch, [s], env.statics, env.externs, env.main, []⟩
  unless withArenaMark selected (V1.wellFormed arch src) do throw "V1 rejected instruction selection"
  let t := if big then withArenaCompact s (fun s => {s with body := Schedule.expr s.depRegs {} s.body})
    else {s with body := Schedule.expr s.depRegs {} s.body}
  let scheduled := {selected with funcs := [t]}
  unless withArenaMark scheduled (fun q => V2.replay (V2.trace selected) (V2.trace q)) do throw "V2 rejected schedule"
  -- Only the verdict escapes the mark. eraseFunc may subsequently split
  -- live ranges, so validate the virtual body directly after scheduling.
  if arch == .x86_64 then
    unless withArenaMark scheduled (fun q =>
      if V5.uncoalesced s t then
        (V5.virtualFunc q).toOption.any (V5.checkMachFunc arch env [] [] f)
      else true) do throw "invalid virtual MSSA translation"
  let r ← if big then withArenaCompact t (fun t => allocateCompact arch (eraseFunc t))
    else allocateFunc arch (eraseFunc t)
  unless withArenaMark r (fun f => V3.checkPair arch (t, f)) do throw "V3 rejected spill insertion"
  return r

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

/-- Unary physical well-formedness (frame alignment, jump bounds, instruction
encoding roundtrip, ghost erasure, LSE absence, and ordering events). Does not
prove semantic equivalence against MSSA. -/
private def validate (p : MSSAProg) (src : Option MSSAFunc) (nf : NativeFunc) :
    Except String Unit := do
  let phys : NativePhysProg := ⟨p.arch,[nf],p.statics,p.externs,p.main,none⟩
  unless withArenaMark nf (V5.wellFormedFunc p.arch) && V5.zeroGhosts phys &&
      (p.arch != .aarch64 || (withArenaMark phys V5.zeroLSE &&
        withArenaMark phys (V5.regdepZeroBarrier {p with funcs := src.toList}))) &&
      (p.arch != .armv6 ||
        withArenaMark phys (V5.regdepZeroBarrier {p with funcs := src.toList})) do
    throw "V5 rejected physical code"

private abbrev Bytes := List UInt8
private abbrev Spans := Array (UInt64 × UInt64)
private abbrev Thunks := List (FuncId × FuncId)

open CodecBinFast.Cursor
open CodecBin (putVarNat)

-- Build one record inside the mark. Reserve once and transfer only the
-- bytes into the outer cell. Allocation failure consumes the old cell.
private def copy (b : LinBuf) : Bytes → LinBuf
  | [] => b
  | x::xs => copy (b.push x) xs

private def save (b : LinBuf) : Except String Bytes → Option LinBuf
  | .error _ => b.freeThen none
  | .ok xs =>
    match b.reserve (UInt64.ofNat xs.length) with
    | none => none
    | some out => some (copy out xs)

private def putList (put : α → Bytes → Bytes) (xs : List α) (tail : Bytes) :=
  putVarNat xs.length (xs.foldr put tail)

-- Each pass rereads exactly one span per mark, in declaration order.
private def stream (r : RoBytes) (spans : Spans) (work : Func → Except String Bytes)
    (b : LinBuf) : Nat → Nat → Option LinBuf
  | 0, _ => some b
  | k+1, i =>
    let (start,stop) := spans[i]!
    let out := withArenaMark b fun buf =>
      save buf ((CodecBinFast.decodeFuncAtRo r start stop).bind work)
    match out with
    | none => none
    | some next => stream r spans work next k (i+1)

-- NativeLower.needs conses workers during left-to-right preorder. Local
-- propagation and pure DCE preserve every spawn and its relative order.
mutual
private def workers (acc : List FuncId) : Expr → List FuncId
  | .step _ n | .call _ _ _ _ _ _ _ n | .threadJoin _ _ _ _ _ n | .loop _ _ _ _ _ _ n =>
    workers acc n
  | .jp _ _ _ _ b n => workers (workers acc b) n
  | .branch (.brSpawn fn ..) es => workerArms (fn::acc) es
  | .branch _ es => workerArms acc es
  | _ => acc
private def workerArms (acc : List FuncId) : List Expr → List FuncId
  | [] => acc
  | e::es => workerArms (workers acc e) es
end

private def inspectFunc (env : Verify.Env) (f : Func) : Except String Bytes := do
  let some (id,calls) := Verify.checkFunc env f | throw "invalid function"
  let concurrent := Prog.uses .threads f.body || Prog.uses .atomics f.body
  return (if concurrent then 1 else 0) :: putVarNat id
    (putList putVarNat calls (putList putVarNat (workers [] f.body) []))

private def edge (r : RoBytes) (pos : UInt64) :
    Option ((Bool × (Nat × List Nat) × List FuncId) × UInt64) := do
  let (id,p) ← natural r (pos+1)
  let (calls,p) ← ids r p
  let (ws,p) ← ids r p
  return ((r.getByte pos != 0,(id,calls),ws),p)

private def plan (p : Prog) (r : RoBytes) : Except String (Bool × Thunks) := do
  let mut pos := 0
  let mut graph := []
  let mut solo := true
  let mut ws := []
  let mut first := 0
  for f in p.funcs do
    let some ((concurrent,e,w),next) := edge r pos | throw "missing call graph entry"
    if f.id != e.1 then throw "call graph out of order"
    pos := next
    first := max first (f.id+1)
    if !p.hasRec then graph := e::graph
    solo := solo && !concurrent
    ws := w.reverseAux ws
  if pos != r.len then throw "trailing call graph data"
  if !p.hasRec && !Verify.acyclic graph.reverse then throw "recursive call graph"
  return (solo, ws.reverse.eraseDups.zipIdx first)

private def stub (arch : ArchId) (p : Prog) (f : Func) : MSSAFunc :=
  { id := f.id, cc := f.cc, abi := ISel.funcABI arch p f, params := [], classes := #[],
    numVals := 0, depRegs := [], body := .trap, spilledExpr := .trap, roRemat := [] }



-- Chunk records use LIRB's length prefixes and unbounded numbers. A PC
-- position list is dense by Phys.blockPCs, so only its offsets are stored.
private def putInt (i : Int) (ts : Bytes) : Bytes :=
  match i with
  | .ofNat n => 0 :: putVarNat n ts
  | .negSucc n => 1 :: putVarNat n ts

private def putName (s : String) (ts : Bytes) :=
  putVarNat s.utf8ByteSize (s.toUTF8.toList ++ ts)

private def putPC (p : PC) (ts : Bytes) := putVarNat p.1 (putVarNat p.2 ts)
private def putTable (t : Nat × List PC) (ts : Bytes) :=
  putVarNat t.1 (putList putPC t.2 ts)

private def putTarget (t : RelocTarget) (ts : Bytes) : Bytes :=
  match t with
  | .func id => 0 :: putVarNat id ts
  | .pc p => 1 :: putPC p ts
  | .static id d => 2 :: putVarNat id (putInt d ts)
  | .runtime s => 3 :: putName s ts
  | .extern id s => 4 :: putVarNat id (putName s ts)
  | .jmpTable ps => 5 :: putList putPC ps ts

private def putX (f : Fixup) (ts : Bytes) :=
  putVarNat f.off (putInt f.addend (putTarget f.target ts))

private def putA (f : A64Fixup) (ts : Bytes) : Bytes :=
  let k : UInt8 := match f.kind with
    | .branch26 => 0 | .cond19 => 1 | .adrp21 => 2 | .addLo12 => 3
  let target := match f.target with
    | .func id => putTarget (.func id) ts
    | .pc id i => putTarget (.pc (id,i)) ts
    | .static id d => putTarget (.static id d) ts
    | .runtime s => putTarget (.runtime s) ts
    | .extern id s => putTarget (.extern id s) ts
    | .label id => 6 :: putVarNat id ts
  putVarNat f.off (k :: target)

private def putA32 (f : Arm32Fixup) (ts : Bytes) : Bytes :=
  let k : UInt8 := match f.kind with
    | .call24 => 0 | .branch24 => 1 | .cond24 => 2
    | .pcAdd3 => 3 | .pcAdd2 => 4 | .pcAdd1 => 5 | .pcAdd0 => 6
  let target := match f.target with
    | .func id => putTarget (.func id) ts
    | .pc id i => putTarget (.pc (id,i)) ts
    | .static id d => putTarget (.static id d) ts
    | .runtime s => putTarget (.runtime s) ts
    | .extern id s => putTarget (.extern id s) ts
    | .label id => 6 :: putVarNat id ts
  putVarNat f.off (k :: target)

private def putChunk (id : FuncId) (pos : List (PC × Nat)) (masks : List Nat)
    (code tail : Bytes) :=
  putVarNat id (putList (fun x => putVarNat x.2) pos
    (putList putVarNat masks (putVarNat code.length (code ++ tail))))

private def encode (arch : ArchId) (nf : NativeFunc) : Except String Bytes := do
  match arch with
  | .x86_64 =>
    let (id,pos,ms,c) ← Phys.xfunc nf
    return putChunk id pos ms c.bytes (putList putX c.fixups [])
  | .aarch64 =>
    let (id,pos,ms,ts,c) ← Phys.afunc nf
    return putChunk id pos ms c.bytes (putList putTable ts (putList putA c.fixups []))
  | .armv6 =>
    let (id,pos,ts,c) ← Phys.a32func nf
    let dense := (Elf32Linux.denseBlockOffs pos).zipIdx.map fun (off,k) => ((id,k),off)
    return putChunk id dense [] c.bytes (putList putTable ts (putList putA32 c.fixups []))
  | .thumbv8m | .riscv32 => throw deferredLowering

private def compileOne (env : Verify.Env) (m : MSSAProg) (thunks : Thunks)
    (f : Func) : Except String Bytes := do
  let big := f.numVals ≥ 256
  let r ← if big then withArenaCompact f (allocate m.arch env) else allocate m.arch env f
  unless withArenaMark r (V4.valid m) do throw "V4 rejected register allocation"
  unless withArenaMark r (SW.valid m.arch) do throw "unbalanced shrink wrapping"
  let nf ← if big then withArenaCompact r (fun r =>
      NativeLower.function m thunks r (NativeLower.needs m.arch r.classes (RegAlloc.homes r) {} r.body))
    else NativeLower.function m thunks r (NativeLower.needs m.arch r.classes (RegAlloc.homes r) {} r.body)
  validate m (some r) nf
  encode m.arch nf

private def wrappers (p : MSSAProg) (thunks : Thunks) : Except String (FuncId × List NativeFunc) := do
  let fs ← thunks.mapM fun (fn,id) => do
    let some f := V4.callee p fn | throw "unknown worker"
    let nf ← NativeLower.thunk p.arch id f
    validate p none nf
    return nf
  let some main := V4.callee p p.main | throw "missing main"
  if main.abi.sretBytes == 0 then return (p.main,fs)
  let entry := p.funcs.foldl (fun n f => max n (f.id+1)) 0 + thunks.length
  let nf ← NativeLower.startup p.arch main entry
  validate p none nf
  return (entry,fs ++ [nf])

private def link (target : Target) (m : MSSAProg) (thunks : Thunks) (symtab : Bool) (r : RoBytes) :
    Option LinBuf := do
  let (entry,ws) ← (wrappers m thunks).toOption
  unless Verify.unique (m.funcs.map MSSAFunc.id ++ ws.map NativeFunc.id) do none
  let ss := m.statics.map fun s => PhysStatic.mk s.id s.align s.bytes s.relocs
  match target with
  | .linuxX64 =>
    let ws ← (ws.mapM Phys.xfunc).toOption
    emitNativeProgStream entry ss r m.funcs.length ws symtab
  | .linuxA64 | .darwinA64 =>
    let ws ← (ws.mapM Phys.afunc).toOption
    if let .darwinA64 := target then emitNativeMachOA64Stream entry ss r m.funcs.length ws symtab
    else emitNativeProgA64Stream entry ss r m.funcs.length ws symtab
  | .linuxArmv6 =>
    let ws ← (ws.mapM Phys.a32func).toOption
    Elf32Linux.emitNativeProgArm32Stream entry ss r m.funcs.length ws symtab

private def runPass (r : RoBytes) (spans : Spans) (work : Func → Except String Bytes) :
    Option LinBuf :=
  match LinBuf.alloc 65536 with
  | none => none
  | some b => stream r spans work b spans.size 0

open Passes

private abbrev Stage := LinBuf × Spans
private abbrev LeafIndex := Verify.Table (UInt64 × UInt64)

-- Only bytes and scalar decisions leave a function's mark. The offsets
-- are taken on the owning side, even if reserve moved the buffer.
private def transformLoop (r : RoBytes) (spans : Spans)
    (work : Func → Func × Bool × Bool) (out : LinBuf) (index : List (UInt64 × UInt64))
    (changed valid : Bool) : Nat → Nat → Option (Stage × Bool × Bool)
  | 0, _ => some ((out,index.reverse.toArray),changed,valid)
  | k+1, i =>
    let (a,b) := spans[i]!
    let start := out.len
    let res := withArenaMark out fun buf =>
      match CodecBinFast.decodeFuncAtRo r a b with
      | .error _ => (buf.freeThen none,false,false)
      | .ok f =>
        let (d,edit,ok) := work f
        (save buf (.ok (CodecBinFast.encodeFunc d)),edit,ok)
    match res with
    | (none,_,_) => none
    | (some next,edit,ok) =>
      let stop := next.len
      transformLoop r spans work next ((start,stop)::index) (changed || edit) (valid && ok) k (i+1)

private def streamEdits (r : RoBytes) (spans : Spans) (work : Func → Func × Bool × Bool) :
    Option (Stage × Bool × Bool) :=
  match LinBuf.alloc (max 65536 r.len) with
  | none => none
  | some b => transformLoop r spans work b [] false true spans.size 0

private def streamTransform (r : RoBytes) (spans : Spans) (work : Func → Option Func) :
    Option Stage :=
  match streamEdits r spans (fun f => ((work f).getD f,false,true)) with
  | none => none
  | some (stage,_,_) => some stage

private def typesFor (f : Func) (ft : FuncTypes) : ProgTypes :=
  (Verify.Table.nil : ProgTypes).put f.id ft

-- candidate includes propose, checkFunc, destination types and replay.
-- Frame normalization introduces no calls and needs only the current row.
private def frameOne (env : Verify.Env) (f : Func) : Option Func := do
  let ft ← withArenaCompact f (FuncTypes.build env)
  StructOpt.candidate env.toProg .frame (typesFor f ft) env f

private def leaves (env : Verify.Env) (r : RoBytes) (spans : Spans) : LeafIndex := Id.run do
  let mut t : LeafIndex := .nil
  let mut i := 0
  for f in env.funcs do
    let (a,b) := spans[i]!
    i := i+1
    let small := withArenaMark a fun start =>
      match CodecBinFast.decodeFuncAtRo r start b with
      | .error _ => false
      | .ok g => StructOpt.inlineable g
    if small then t := t.put f.id (a,b)
  return t

mutual
private def directCalls (acc : List FuncId) : Expr → List FuncId
  | .call (.direct id) _ _ _ _ _ _ e => directCalls (id::acc) e
  | .step _ e | .call _ _ _ _ _ _ _ e | .threadJoin _ _ _ _ _ e | .loop _ _ _ _ _ _ e =>
    directCalls acc e
  | .jp _ _ _ _ b e => directCalls (directCalls acc b) e
  | .branch _ es => directArms acc es
  | _ => acc
private def directArms (acc : List FuncId) : List Expr → List FuncId
  | [] => acc
  | e::es => directArms (directCalls acc e) es
end

-- Keep the full signature index for Verify.caller. Only beta and left-side
-- replay read bodies. A trap stub cannot splice, even if its counts are small.
private def inlineOne (env : Verify.Env) (r : RoBytes) (tiny : LeafIndex) (f : Func) :
    Option Func := do
  guard (StructOpt.cost f.body ≤ 1024)
  let mut ts := typesFor f (← withArenaCompact f (FuncTypes.build env))
  let mut fs := [f]
  let mut table := env.functions
  for id in directCalls [] f.body do
    if (ts.get id).isNone then
      if let some (a,b) := tiny.get id then
        let g ← (CodecBinFast.decodeFuncAtRo r a b).toOption
        ts := ts.put id (← withArenaCompact g (FuncTypes.build env))
        table := table.put id g
        fs := g::fs
  StructOpt.candidate {env.toProg with funcs := fs} .inlineLeaf ts {env with functions := table} f

-- toRoBytes transfers ownership to a scoped read-only pool. The extractor
-- redeems and frees it at this function's return, before the next stage.
@[noinline] private def inlineStage (env : Verify.Env) (input : LinBuf) (spans : Spans) :
    Option Stage :=
  let r := input.toRoBytes
  let tiny := leaves env r spans
  streamTransform r spans (inlineOne env r tiny)

private def rotateOne (env : Verify.Env) (f : Func) : Option Func := do
  guard (StructOpt.hasLoop f.body && StructOpt.cost f.body ≤ 1024)
  let ft ← withArenaCompact f (FuncTypes.build env)
  StructOpt.candidate env.toProg .rotate (typesFor f ft) env f

@[noinline] private def rotateStage (env : Verify.Env) (input : LinBuf) (spans : Spans) :
    Option Stage :=
  streamTransform input.toRoBytes spans (rotateOne env)

private def unfoldOne (env : Verify.Env) (f : Func) : Option Func := do
  guard (StructOpt.hasLoop f.body && StructOpt.cost f.body ≤ 1024)
  let ft ← withArenaCompact f (FuncTypes.build env)
  StructOpt.candidate env.toProg .unfold (typesFor f ft) env f

@[noinline] private def unfoldStage (env : Verify.Env) (input : LinBuf) (spans : Spans) :
    Option Stage :=
  streamTransform input.toRoBytes spans (unfoldOne env)

@[noinline] private def localStage (ww : WordWidth) (input : LinBuf) (spans : Spans) : Option Stage :=
  streamTransform input.toRoBytes spans fun f => some (renumberFunc (localPass ww f))

-- Reduce predicates on the actual stage input. Headers alone cannot
-- determine feature use or the global clean-entry relation.
private def firstFailure (r : RoBytes) (spans : Spans) (test : Func → Bool) :
    Nat → Nat → Option (UInt64 × UInt64)
  | 0, _ => none
  | k+1, i =>
    let (a,b) := spans[i]!
    let ok := withArenaMark a fun start =>
      match CodecBinFast.decodeFuncAtRo r start b with
      | .error _ => false
      | .ok f => test f
    if ok then firstFailure r spans test k (i+1) else some (a,b)

private def memAccept (env : Verify.Env) (f : Func) (ft : FuncTypes) (d : Func) : Func :=
  let edits := (Verify.Table.nil : StructOpt.Edits).put f.id d
  (MemOptConc.Replay.candidate env.toProg edits (typesFor f ft) env f).getD f

-- Both drafts start from f. The second replay starts from the accepted
-- probe body. Report the two whole-program tests in Replay.run separately.
private def memOne (env : Verify.Env) (plain : Bool) (f : Func) : Func × Bool × Bool :=
  match withArenaCompact f (FuncTypes.build env) with
  | none => (f,false,false)
  | some ft =>
    let ts := typesFor f ft
    let probe := withArenaCompact f (fun f => (MemOptConc.preflight env.toProg env ts plain f true).getD f)
    let mid := withArenaCompact f (fun f => memAccept env f ft probe)
    let changed := mid != f
    let goal := withArenaCompact f (fun f => (MemOptConc.preflight env.toProg env ts plain f false).getD f)
    if mid == goal then (mid,changed,true) else
    let res := if changed then
        match withArenaCompact mid (FuncTypes.build env) with
        | some mt => memAccept env mid mt goal
        | none => mid
      else memAccept env f ft goal
    (res,changed,res == f || res == goal)

private def plainMem (env : Verify.Env) (plain : Bool) (f : Func) : Option Func := do
  let ft ← withArenaCompact f (FuncTypes.build env)
  return memAccept env f ft (withArenaCompact f (fun f => MemOptConc.propose env.toProg ft plain f))

@[noinline] private def discardStage (stage : Stage) (next : Option Stage) : Option Stage :=
  stage.1.freeThen next

@[noinline] private def memStage (env : Verify.Env) (input : LinBuf) (spans : Spans) :
    Option Stage :=
  let r := input.toRoBytes
  let plain := (firstFailure r spans (fun f => !Prog.uses .atomics f.body) spans.size 0).isNone
  match streamEdits r spans (memOne env plain) with
  | none => none
  | some (stage,changed,finished) =>
    if !changed then discardStage stage (streamTransform r spans (fun _ => none))
    else if finished then some stage
    else discardStage stage (streamTransform r spans (plainMem env plain))

private def algOne (env : Verify.Env) (plain : Bool) (r : RoBytes)
    (dirty : Option (UInt64 × UInt64)) (f : Func) : Option Func := do
  let ft ← withArenaCompact f (FuncTypes.build env)
  let d := withArenaCompact f (fun f => AlgOpt.propose env.wordWidth ft plain f)
  guard (!StructOpt.samePC f.body d.body)
  -- Clean is indexed by the replay program. One counterexample suffices
  -- to reproduce a false conjunction, and the empty conjunction is true.
  let witness : List Func ← match dirty with
    | none => some []
    | some (a,b) => (CodecBinFast.decodeFuncAtRo r a b).toOption.map (fun g => [g])
  let p := {env.toProg with funcs := witness}
  let edits := (Verify.Table.nil : StructOpt.Edits).put f.id d
  AlgOpt.Replay.candidate p (AlgOpt.Replay.cleanIndex p) edits (typesFor f ft) env f

@[noinline] private def algStage (env : Verify.Env) (input : LinBuf) (spans : Spans) :
    Option Stage :=
  let r := input.toRoBytes
  let plain := (firstFailure r spans (fun f =>
    !Prog.uses .threads f.body && !Prog.uses .atomics f.body) spans.size 0).isNone
  let dirty := firstFailure r spans (fun f =>
    AlgOpt.Replay.cleanEntries {env.toProg with funcs := [f]}) spans.size 0
  streamTransform r spans (algOne env plain r dirty)

private def verifyStream (env : Verify.Env) (r : RoBytes) (spans : Spans) :
    Except String Thunks := do
  let some graph := runPass r spans (inspectFunc env) | throw "function verification failed"
  return (← plan env.toProg graph.toRoBytes).2

private def compileStream (target : Target) (symtab : Bool) (env : Verify.Env) (r : RoBytes)
    (spans : Spans) (thunks : Thunks) : Option LinBuf := do
  let arch := target.arch
  let p := env.toProg
  let stubs := p.funcs.map fun f => withArenaCompact f (stub arch p)
  let m : MSSAProg := ⟨arch,stubs,p.statics,p.externs,p.main,[]⟩
  let some code := runPass r spans (compileOne env m thunks) | none
  link target m thunks symtab code.toRoBytes

def compileSelfHost (target : Target) (runOpt symtab : Bool) (r : RoBytes) :
    Option LinBuf := do
  let some (p,spans) := (withArenaCompact r CodecBinFast.indexProgRo).toOption | none
  unless p.wordWidth == target.arch.wordWidth do none
  let some env := withArenaCompact p Verify.index | none
  if !(checkDecls env).isOk then none
  let some thunks := (withArenaCompact env fun e => verifyStream e r spans).toOption | none
  if !runOpt then return ← compileStream target symtab env r spans thunks
  let some (b,s) := streamTransform r spans (frameOne env) | none
  let some (b,s) := inlineStage env b s | none
  let some (b,s) := rotateStage env b s | none
  let some (b,s) := unfoldStage env b s | none
  let some (b,s) := localStage p.wordWidth b s | none
  let some (b,s) := memStage env b s | none
  let some (out,index) := algStage env b s | none
  let optimized := out.toRoBytes
  -- Recheck the final graph, including acyclicity and optimized spawn order.
  let some workers := (withArenaCompact env fun e => verifyStream e optimized index).toOption | none
  compileStream target symtab env optimized index workers

@[noinline] def runMain : BaseIO UInt64 := do
  let some b ← Io.readAllStdin 268435456 | return 1
  if b.len < 2 then return b.freeThen 2
  let input := b.toRoBytes
  let target ← match input.getByte 0 with
    | 0 => pure Target.linuxX64
    | 1 => pure Target.linuxA64
    | 2 => pure Target.darwinA64
    | 3 => pure Target.linuxArmv6
    | _ => return 2
  let flags := input.getByte 1
  let payload := input.slice 2 (input.len - 2)
  match compileSelfHost target (flags &&& 1 != 0) (flags &&& 2 != 0) payload with
  | none => return 1
  | some out =>
    let (out, ok) ← Io.writeAllStdout out
    return out.freeThen (if ok then 0 else 1)

end LambekOracles.SelfHost
