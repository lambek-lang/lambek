import LambekBackend.Native.Lower
import LambekBackend.Native.ValMach
import LambekSpec.Passes.OptPipeline

namespace LambekBackend
open LambekSpec

namespace V5

def emitted (a : ArchId) (i : NativeInstr) : Option (List UInt8) :=
  match a with
  | .x86_64 => (Phys.xchunk i).toOption.map EncodedChunk.bytes
  | .aarch64 => (Phys.achunk i).toOption.map A64Chunk.bytes
  | .thumbv8m => (Phys.t2chunk i).toOption.map T2Chunk.bytes
  | .armv6 => (Phys.a32chunk i).toOption.map Arm32Chunk.bytes
  | .riscv32 => (Phys.rv32chunk i).toOption.map RV32Chunk.bytes

def every (p : NativePhysProg) (pred : NativeInstr → Bool) : Bool :=
  p.funcs.all fun f => f.blocks.all fun b => b.code.all pred

/-- Capability constructors are absent from NativeInstr. The only remaining
ordering annotations must disappear without consuming a byte. -/
def zeroGhosts (p : NativePhysProg) := every p fun i =>
  match i with
  | .dep .. | .barrier .. => (emitted p.arch i).any List.isEmpty
  | _ => true

/-- Check the encoded word too. Exclude the LDADD/SWP group, CAS and CASP. -/
def noLSEWord (w : Nat) :=
  w &&& 0x3f200c00 != 0x38200000 && w &&& 0x3fa07c00 != 0x08a07c00 &&
  w &&& 0xbfa07c00 != 0x08207c00

private def noLSEWords : List UInt8 → Bool
  | [] => true
  | a::b::c::d::rest => noLSEWord (decodeBytesNat [a,b,c,d]) && noLSEWords rest
  | _ => false

def zeroLSE (p : NativePhysProg) := every p fun i =>
  match i with
  | .dep .. | .barrier .. => true
  | _ => (emitted .aarch64 i).any fun bs => bs.length == 4 * Phys.units .aarch64 i && noLSEWords bs

inductive OrderingEvent where
  | dep (xs ys : List MVReg)
  | fenceSy | fenceIsh | fenceIshld | fenceIshst
  | fenceRRw | fenceRwW | fenceWW | fenceRwRw | fenceIorw
  | orderedLoad (w : IntWidth)
  | isb | fenceI | global
deriving DecidableEq

private def fenceEvent (a : ArchId) (k : SyncFenceKind) (s : SyncScope) : OrderingEvent :=
  match a.atomicOrderModel with
  | .fenceBased =>
    if a == .armv6 then .fenceSy else
    if s == .dma then .fenceIorw else match k with
      | .acquire => .fenceRRw | .release => .fenceRwW | .storeStore => .fenceWW | _ => .fenceRwRw
  | .tso | .rcpcLdAr =>
    if s == .dma then .fenceSy
    else if k == .storeStore then .fenceIshst
    else if a == .aarch64 && k == .acquire then .fenceIshld
    else .fenceIsh

-- V5 scans emitted code in layout order, including both CAS exits.
private def exclusiveEvents (a : ArchId) (o fail : SyncOrder) (rest : List OrderingEvent) :=
  if a.hasOrderedLlSc then rest else
  let rest := if NativeLower.acquire fail then fenceEvent a .acquire .system :: rest else rest
  let rest := if NativeLower.acquire o then fenceEvent a .acquire .system :: rest else rest
  if NativeLower.release o then fenceEvent a .release .system :: rest else rest

mutual
def expected (a : ArchId) : MSSAExpr → List OrderingEvent → List OrderingEvent
  | .step i n,t =>
    let rest := expected a n t
    match i with
    | .depPreserve xs ys => .dep xs ys :: rest
    | .atomicLoad w o .. =>
      if o == .relaxed then rest else
      match a.atomicOrderModel with
      | .tso | .rcpcLdAr => .orderedLoad w :: rest
      | .fenceBased =>
        let rest := fenceEvent a .acquire .system :: rest
        if o == .seqCst then fenceEvent a .seqCst .system :: rest else rest
    | .atomicStore _ o .. =>
      match a.atomicOrderModel with
      | .tso | .rcpcLdAr => rest
      | .fenceBased =>
        if o == .relaxed then rest else
        let rest := if o == .seqCst then fenceEvent a .seqCst .system :: rest else rest
        fenceEvent a .release .system :: rest
    | .atomicRmw _ _ o .. => exclusiveEvents a o .relaxed rest
    | .atomicCas _ o fail .. => exclusiveEvents a o fail rest
    | .fence .globalExpedited => match a with
      | .thumbv8m => .fenceSy :: .isb :: rest
      | .riscv32 => .fenceRwRw :: .fenceI :: rest
      | _ => .global :: rest
    | .fence (.mem k s) => fenceEvent a k s :: rest
    | _ => rest
  | .call _ _ _ _ n,t | .loop _ _ n,t | .join _ _ n,t => expected a n t
  | .jp _ _ b n,t => expected a n (expected a b t)
  | .spawn _ _ _ b n,t => expected a b (expected a n t)
  | .branch _ es,t => expectedArms a es t
  | _,t => t

def expectedArms (a : ArchId) : List MSSAExpr → List OrderingEvent → List OrderingEvent
  | [],t => t
  | e::es,t => expected a e (expectedArms a es t)
end

def observe : NativeInstr → Option OrderingEvent
  | .dep xs ys => some (.dep xs ys)
  | .a32 (.word (.dmbCp15 _)) => some .fenceSy
  | .a32 (.word (.isbCp15 _)) => some .isb
  | .a32 (.symBranch _ (.runtime "rt_global_barrier")) => some .global
  | .a (.raw (.dmb .sy)) | .t2 (.raw (.dmb .sy)) => some .fenceSy
  | .a (.raw (.dmb .ish)) | .t2 (.raw (.dmb .ish)) => some .fenceIsh
  | .a (.raw (.dmb .ishst)) | .t2 (.raw (.dmb .ishst)) => some .fenceIshst
  | .a (.raw (.dmb .ishld)) => some .fenceIshld
  | .a (.raw .isb) | .t2 (.raw .isb) => some .isb
  | .a (.raw (.ldar .b8 ..)) | .t2 (.raw (.lda .b8 ..)) => some (.orderedLoad .u8)
  | .a (.raw (.ldar .h16 ..)) | .t2 (.raw (.lda .h16 ..)) => some (.orderedLoad .u16)
  | .a (.raw (.ldar .w32 ..)) | .t2 (.raw (.lda .w32 ..)) => some (.orderedLoad .u32)
  | .a (.raw (.ldar .x64 ..)) => some (.orderedLoad .u64)
  | .rv (.word (.fence .rRw)) => some .fenceRRw
  | .rv (.word (.fence .rwW)) => some .fenceRwW
  | .rv (.word (.fence .wW)) => some .fenceWW
  | .rv (.word (.fence .rwRw)) => some .fenceRwRw
  | .rv (.word (.fence .iorw)) => some .fenceIorw
  | .rv (.word .fenceI) => some .fenceI
  | .a (.symBranch _ (.runtime "rt_global_barrier")) => some .global
  | _ => none

/-- Account for every hardware barrier at its source fence, in order with the dependency
witnesses. Relaxed reads have no fence event, even when marked dependent. -/
def regdepZeroBarrier (src : MSSAProg) (p : NativePhysProg) :=
  src.arch == p.arch && src.funcs.length <= p.funcs.length && (src.funcs.zip p.funcs).all fun (f,g) =>
    expected src.arch f.body [] == g.blocks.flatMap (fun b => b.code.filterMap observe)

def encodeOp : HwOp → EncodedChunk
  | .scalar a => ⟨a.bytes,[]⟩
  | .vector v => ⟨v.bytes,[]⟩
  | .rel op t => (X86.Scalar.rel op t).chunk

/-- The inverse on x86 is at canonical hardware granularity. For instance
different source load orderings can have the same TSO encoding. -/
def roundX (c : EncodedChunk) : Bool :=
  match decodeChunk c with
  | none => false
  | some d => d.ops.foldl (fun out op => out.append (encodeOp op)) (⟨[],[]⟩ : EncodedChunk) == c

-- The seed decoder has no RIP-relative MOV. Invert this one fixed
-- template, including REX.R and the still-unlinked displacement.
private def decodeFeatLoad : List UInt8 → Option X86Reg
  | [rex, op, modrm, z0, z1, z2, z3] =>
    let r := rex.toNat
    if (r == 0x48 || r == 0x4c) && op.toNat == 0x8b &&
       z0.toNat == 0 && z1.toNat == 0 && z2.toNat == 0 && z3.toNat == 0 &&
       modrm.toNat &&& 0xc7 == 5 then
      X86Reg.ofEncoding ((if r == 0x4c then 8 else 0) + modrm.toNat / 8)
    else none
  | _ => none

private def sameSingle (a : ArchId) (i ref : NativeInstr) : Bool :=
  match i,ref with
  | .align16,.align16 => true
  | .dep xs ys,.dep us vs => xs == us && ys == vs
  | .barrier k,.barrier m => k == m && Phys.emptyBarrier a k
  | .t2 u,.t2 v => a == .thumbv8m && u == v &&
    decide ((encodeT2Bytes u.placeholder).toOption.bind decodeT2 = some (u.placeholder,[]))
  | .a32 u,.a32 v => a == .armv6 && u == v &&
    (Phys.a32chunk i).toOption.any fun c => decodeArm32Bytes c.bytes == some u.placeholder
  | .rv u,.rv v => a == .riscv32 && u == v &&
    (encodeRV32Bytes u.placeholder).toOption.bind decodeRV32Bytes == some u.placeholder
  | .a u,.a v => a == .aarch64 && u == v &&
    (Phys.achunk i).toOption.any fun c => decodeBytes c.bytes == some u.placeholder
  | .av u,.av v => a == .aarch64 && u == v &&
    (decodeVecA64Bytes (encodeVecA64Bytes u)).any fun (q,t) => q == u && t.isEmpty
  | .xv u,.xv v => a == .x86_64 && u == v &&
    (decodeVecX86 (encodeVecX86 u)).any fun (q,t) => q == u && t.isEmpty
  | .x _,.x _ =>
    a == .x86_64 && (Phys.xchunk i).toOption.any fun c =>
      (Phys.xchunk ref).toOption == some c && roundX c
  | _,_ => false

def sameInstr (a : ArchId) (i ref : NativeInstr) : Bool :=
  match i,ref with
  | .xFeatLoad r,.xFeatLoad s =>
    a == .x86_64 && r == s && (emitted a i).bind decodeFeatLoad == some r
  | .aFeatLoad r,.aFeatLoad s =>
    a == .aarch64 && r == s && (Phys.aFeatCode r).all fun j => sameSingle a j j
  | .t2JmpTable r ts,.t2JmpTable s us =>
    let j := NativeInstr.t2 (.raw (.tbhPc r))
    a == .thumbv8m && r == s && ts == us && sameSingle a j j
  | .a32JmpTable r ts,.a32JmpTable s us =>
    a == .armv6 && r == s && r != .r10 && r != .r12 && ts == us &&
      (Phys.a32TableCode r).all fun j => sameSingle a j j
  | .rvJmpTable r ts,.rvJmpTable s us =>
    a == .riscv32 && r == s && r != .t0 && r != .t1 && ts == us &&
      (Phys.rvTableCode r).all fun j => sameSingle a j j
  | .aJmpTable r ts,.aJmpTable s us =>
    a == .aarch64 && r == s && r != .x16 && r != .x17 && ts == us &&
      (Phys.aTableCode r).all fun j => sameSingle a j j
  | _,_ => sameSingle a i ref

def frameOK (arch : ArchId) (f : NativeFrame) : Bool := Id.run do
  if f.align < arch.stackAlign || f.align &&& (f.align-1) != 0 || f.bytes%arch.stackAlign != 0 then return false
  let mut last := 0
  for s in f.slots do
    if s.align == 0 || f.align%s.align != 0 || s.offset%s.align != 0 || s.offset < last then return false
    last := s.offset+s.size
  return last <= f.bytes

def localDelta : NativeInstr → Option Int
  | .a32 (.word (.b d)) | .a32 (.word (.bCond _ d)) | .a32 (.word (.bl d)) => some (d+2)
  | .t2 (.raw (.bW d)) | .t2 (.raw (.bCondW _ d)) | .t2 (.raw (.bl d)) => some (d+2)
  | .a (.raw (.b d)) | .a (.raw (.bCond _ d)) | .a (.raw (.cbz _ _ d))
  | .a (.raw (.cbnz _ _ d)) => some d
  | _ => none

def bounds (a : ArchId) (f : NativeFunc) : Bool := Id.run do
  let isX86 := a == .x86_64
  let ids := f.blocks.map NativeBlock.id
  unless ids.head? == some 0 && Verify.unique ids do return false
  let (pos,endPC) := Phys.layout a f
  let mut starts : Verify.Table Unit := .nil
  let mut pc := 0
  if a == .thumbv8m then
    for b in f.blocks do
      for i in b.code do
        let n := Phys.units a i
        if n > 0 then starts := starts.put pc ()
        pc := pc+n
  pc := 0
  let mut bytes := 0
  for b in f.blocks do
    if isX86 then bytes := bytes + Phys.headerPad bytes b
    if b.code.tail.any (fun | .align16 => true | _ => false) then return false
    for i in b.code do
      if let some d := localDelta i then
        let target := Int.ofNat pc + d
        if target < 0 || target >= Int.ofNat endPC then return false
        if a == .thumbv8m && (starts.get target.toNat).isNone then return false
      match i with
      | .rv (.word (.jal _ d)) | .rv (.word (.bCond _ _ _ d)) =>
        let target := Int.ofNat (2*pc) + d
        if target < 0 || target.toNat%2 != 0 || target.toNat >= 2*endPC then return false
      | .a32 (.symBranch _ (.label _)) | .a32 (.symCond _ (.label _))
      | .t2 (.symBranch _ (.label _)) | .t2 (.symCond _ (.label _))
      | .rv (.symJal _ (.label _)) | .rv (.symBranch _ _ _ (.label _)) => return false
      | .t2 (.raw (.tbhPc _)) => return false
      | .t2JmpTable _ ts =>
        let count := ts.length
        if count == 0 || pc%2 != 0 then return false
        for t in ts do
          if t.1 != f.id then return false
          let some d := Phys.tableDelta pos (pc+2) t.2 | return false
          if d < count || (starts.get (pc+2+d)).isNone then return false
      | .x (.jmp (fn,k)) | .x (.jcc _ (fn,k)) =>
        unless fn == f.id && ids.contains k do return false
      | .x (.jmpTable _ ts) | .aJmpTable _ ts | .rvJmpTable _ ts | .a32JmpTable _ ts =>
        unless !ts.isEmpty && ts.all (fun (fn,k) =>
          fn == f.id && (pos.get k).any (· < endPC)) do return false
      | _ => pure ()
      if isX86 then
        let some bs := emitted a i | return false
        bytes := bytes+bs.length
      pc := pc+Phys.units a i
  return endPC > 0 && (!isX86 || (bytes > 0 && bytes + Phys.pad16 bytes < 2^31))

/-- Unary well-formedness: frame alignment, jump bounds, and per-instruction
encoding roundtrip. Does not validate semantic equivalence against MSSA. -/
def wellFormedFunc (a : ArchId) (f : NativeFunc) : Bool :=
  frameOK a f.frame && bounds a f &&
  f.blocks.all fun b => b.code.all fun i => sameInstr a i i

def sameFunc (a : ArchId) (f ref : NativeFunc) : Bool :=
  f.id == ref.id && f.frame == ref.frame && frameOK a f.frame && bounds a f &&
  f.blocks.length == ref.blocks.length && (f.blocks.zip ref.blocks).all fun (b,r) =>
    b.id == r.id && b.code.length == r.code.length &&
      (b.code.zip r.code).all fun (i,j) => sameInstr a i j

/-- Replay the structural layout, including local branch relaxation, exact
save sites and worker adapters. External displacements are checked at link. -/
def replay (a : ArchId) (src : MSSAProg) (p : NativePhysProg) : Bool :=
  a == src.arch && a == p.arch && src.main == p.main && src.statics == p.statics &&
  src.externs == p.externs && (src.funcs.any (·.id == p.main)) && verifySW src &&
  (lowerProg src).toOption.any fun ref =>
    p.startup == ref.startup && p.funcs.length == ref.funcs.length && Verify.unique (p.funcs.map NativeFunc.id) &&
    (p.funcs.zip ref.funcs).all fun (f,g) => sameFunc a f g
private def scalarFunc (env : Verify.Env) (f : Func) : Bool :=
  f.retVals.all ValMach.scalar && (RawFuncTypes.build env f).any fun ft => ft.vs.all ValMach.scalar

private def scalarTarget (arch : ArchId) (p : Prog) (dead : DeadSites) : Bool :=
  arch == .x86_64 && p.wordWidth == .w64 && !p.hasExtern && p.externs.isEmpty && dead.isEmpty

def scalarSoloEligible (arch : ArchId) (p : Prog) (dead : DeadSites) : Bool :=
  scalarTarget arch p dead && !p.usesThreads && !p.usesAtomics &&
    (Verify.index p).any fun env => p.funcs.all (scalarFunc env)

def scalarSoloFunc (arch : ArchId) (env : Verify.Env) (dead : DeadSites) (f : Func) : Bool :=
  scalarTarget arch env.toProg dead && !Prog.uses .threads f.body &&
    !Prog.uses .atomics f.body && scalarFunc env f

def checkMachFunc (arch : ArchId) (env : Verify.Env) (dead : DeadSites)
    (plan : CertLivePlan) (f : Func) (m : MSSAFunc) : Bool :=
  !scalarSoloFunc arch env dead f || ValMach.checkFunc env plan f m

/-- V2's preorder with arities compares the entire scheduled tree before
erasure. Coalescing can forward loads or eliminate stores. -/
def uncoalesced (s t : CapMachFunc) : Bool :=
  V2.events [] t.body [] == V2.events [] (Schedule.expr s.depRegs {} s.body false) []

/-- The singleton drivers must use eraseProg too. eraseFunc additionally
specializes joins and splits live ranges, even when scheduling did nothing. -/
def virtualFunc (scheduled : CapMachProg) : Except String MSSAFunc :=
  match (eraseProg scheduled).funcs with
  | [m] => .ok m
  | _ => .error "expected a single scheduled function"

/-- V3.checkPair replays eraseFunc. For the unsplit path compare against
the original virtual body and its recipes. V4.valid also checks V3.valid. -/
def allocateVirtual (arch : ArchId) (m : MSSAFunc) : Except String MSSAFunc := do
  let r ← allocateFunc arch m
  unless V3.same m.body r.body && (V3.reloads r.spilledExpr).all
      (fun q => V3.recorded q r.roRemat && V3.recorded q m.roRemat) do
    throw "V3 rejected spill insertion"
  return r

def allocateUnsplit (t : CapMachProg) : Except String MSSAProg := do
  let raw := eraseProg t
  return {raw with funcs := ← raw.funcs.mapM (allocateVirtual raw.arch)}

end V5

def checkPhys (arch : ArchId) (src : MSSAProg) (phys : NativePhysProg) : Bool :=
  V5.replay arch src phys && (V5.zeroGhosts phys &&
    match arch with
    | .x86_64 => true
    | .aarch64 => V5.zeroLSE phys && V5.regdepZeroBarrier src phys
    | .thumbv8m | .riscv32 | .armv6 => V5.regdepZeroBarrier src phys)

structure NativeArtifact where
  optimized : Prog
  selected : CapMachProg
  scheduled : CapMachProg
  allocated : MSSAProg
  phys : NativePhysProg

private def checkAllocated (certified : Bool) (q : Prog) (t : CapMachProg) (r : MSSAProg)
    (plan : CertLivePlan) : Bool :=
  if certified then checkMach q r plan else checkSpill t r

private def compileNativeWith (certified : Bool) (arch : ArchId) (p : Prog) (deadArms : DeadSites)
    (runOpt : Bool) (certLive : CertLivePlan) : Except String NativeArtifact :=
  if p.wordWidth != arch.wordWidth then .error "program word width does not match target" else
  match verifyProg p with
  | .error msg => .error msg
  | .ok _ =>
    let (q,plan) := if runOpt then Passes.fullOptWithPlan p certLive else (p,certLive)
    match selectProg arch q deadArms plan with
    | .error msg => .error msg
    | .ok s =>
      if checkISel arch q s plan then
        let t := scheduleProg s (!certified)
        if checkSched arch s t then
          if certified || !V5.scalarSoloEligible arch q deadArms ||
              checkMach q (eraseProg (scheduleProg s false)) plan then
            match (if certified then V5.allocateUnsplit t else allocateProg t) with
            | .error msg => .error msg
            | .ok r =>
              if checkAllocated certified q t r plan then
                if checkAlloc r then
                  if verifySW r then
                    match lowerProg r with
                    | .error msg => .error msg
                    | .ok f =>
                      if checkPhys arch r f then .ok ⟨q,s,t,r,f⟩ else .error "V5 rejected physical code"
                  else .error "unbalanced shrink wrapping"
                else .error "V4 rejected register allocation"
              else .error (if certified then "invalid MSSA translation" else "V3 rejected spill insertion")
          else .error "invalid virtual MSSA translation"
        else .error "V2 rejected schedule"
      else .error "V1 rejected instruction selection"

def compileNative (arch : ArchId) (p : Prog) (deadArms : DeadSites := [])
    (runOpt : Bool := true) (certLive : CertLivePlan := []) : Except String NativeArtifact :=
  compileNativeWith false arch p deadArms runOpt certLive

/-- Require machine validation of the returned allocation itself. Unsupported
programs fail closed, including programs with untrusted dead-arm hints. -/
def compileNativeCertified (arch : ArchId) (p : Prog) (deadArms : DeadSites := [])
    (runOpt : Bool := true) (certLive : CertLivePlan := []) : Except String NativeArtifact :=
  compileNativeWith true arch p deadArms runOpt certLive

variable {arch : ArchId} {p : Prog} {dead : DeadSites} {opt : Bool} {cert : CertLivePlan}
  {out : NativeArtifact}

private theorem compileNativeWith_sound {certified : Bool}
    (h : compileNativeWith certified arch p dead opt cert = .ok out) :
    let res := if opt then Passes.fullOptWithPlan p cert else (p,cert)
    verifyProg p = .ok () ∧ out.optimized = res.1 ∧
    verifyProg out.optimized = .ok () ∧ selectProg arch out.optimized dead res.2 = .ok out.selected ∧
    checkISel arch out.optimized out.selected res.2 = true ∧ out.scheduled = scheduleProg out.selected (!certified) ∧
    checkSched arch out.selected out.scheduled = true ∧
    (if certified then V5.allocateUnsplit out.scheduled else allocateProg out.scheduled) = .ok out.allocated ∧
    checkAllocated certified out.optimized out.scheduled out.allocated res.2 = true ∧
    checkAlloc out.allocated = true ∧
    verifySW out.allocated = true ∧ lowerProg out.allocated = .ok out.phys ∧
    checkPhys arch out.allocated out.phys = true := by
  unfold compileNativeWith at h
  split at h
  · cases h
  split at h
  · cases h
  rename_i u hv
  cases u
  dsimp only at h
  generalize eq : (if opt then Passes.fullOptWithPlan p cert else (p,cert)) = res at h
  rcases res with ⟨q,plan⟩
  dsimp only at h ⊢
  split at h
  · cases h
  rename_i s hs
  split at h
  case isFalse => cases h
  rename_i h1
  split at h
  case isFalse => cases h
  rename_i h2
  split at h
  case isFalse => cases h
  split at h
  · cases h
  rename_i r hr
  split at h
  case isFalse => cases h
  rename_i h3
  split at h
  case isFalse => cases h
  rename_i h4
  split at h
  case isFalse => cases h
  rename_i sw
  split at h
  · cases h
  rename_i f hf
  split at h
  case isFalse => cases h
  rename_i h5
  cases h
  exact ⟨hv,rfl,(checkISel_ok h1).1,hs,h1,rfl,h2,hr,h3,h4,sw,hf,h5⟩

/-- End-to-end translation validation, including the actual intermediate
witnesses, for every successful invocation of the native compiler. -/
theorem compileNative_sound (h : compileNative arch p dead opt cert = .ok out) :
    let res := if opt then Passes.fullOptWithPlan p cert else (p,cert)
    verifyProg p = .ok () ∧ out.optimized = res.1 ∧
    verifyProg out.optimized = .ok () ∧ selectProg arch out.optimized dead res.2 = .ok out.selected ∧
    checkISel arch out.optimized out.selected res.2 = true ∧ out.scheduled = scheduleProg out.selected ∧
    checkSched arch out.selected out.scheduled = true ∧ allocateProg out.scheduled = .ok out.allocated ∧
    checkSpill out.scheduled out.allocated = true ∧ checkAlloc out.allocated = true ∧
    verifySW out.allocated = true ∧ lowerProg out.allocated = .ok out.phys ∧
    checkPhys arch out.allocated out.phys = true :=
  compileNativeWith_sound (certified := false) h

theorem compileNativeCertified_sound (h : compileNativeCertified arch p dead opt cert = .ok out) :
    let res := if opt then Passes.fullOptWithPlan p cert else (p,cert)
    verifyProg p = .ok () ∧ out.optimized = res.1 ∧ verifyProg out.optimized = .ok () ∧
    out.scheduled = scheduleProg out.selected false ∧
    checkMach out.optimized out.allocated res.2 = true ∧ checkPhys arch out.allocated out.phys = true := by
  obtain ⟨v,q,w,_,_,t,_,_,mach,_,_,_,phys⟩ := compileNativeWith_sound (certified := true) h
  exact ⟨v,q,w,t,mach,phys⟩

theorem compileNative_checked (h : compileNative arch p dead opt cert = .ok out) :
    checkPhys arch out.allocated out.phys = true :=
  (compileNative_sound h).2.2.2.2.2.2.2.2.2.2.2.2

theorem compileNative_zero_ghosts (h : compileNative arch p dead opt cert = .ok out) :
    V5.zeroGhosts out.phys = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (compileNative_checked h)).2).1

private theorem armChecks (h : compileNative .aarch64 p dead opt cert = .ok out) :
    V5.zeroLSE out.phys = true ∧ V5.regdepZeroBarrier out.allocated out.phys = true :=
  Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp
    (Bool.and_eq_true_iff.mp (compileNative_checked h)).2).2

theorem compileNative_zero_lse_aarch64 (h : compileNative .aarch64 p dead opt cert = .ok out) :
    V5.zeroLSE out.phys = true := (armChecks h).1

theorem compileNative_regdep_zero_barrier_aarch64 (h : compileNative .aarch64 p dead opt cert = .ok out) :
    V5.regdepZeroBarrier out.allocated out.phys = true := (armChecks h).2

theorem compileNative_regdep_zero_barrier_thumbv8m (h : compileNative .thumbv8m p dead opt cert = .ok out) :
    V5.regdepZeroBarrier out.allocated out.phys = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (compileNative_checked h)).2).2

theorem compileNative_regdep_zero_barrier_riscv32 (h : compileNative .riscv32 p dead opt cert = .ok out) :
    V5.regdepZeroBarrier out.allocated out.phys = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (compileNative_checked h)).2).2

theorem compileNative_regdep_zero_barrier_armv6 (h : compileNative .armv6 p dead opt cert = .ok out) :
    V5.regdepZeroBarrier out.allocated out.phys = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (compileNative_checked h)).2).2

end LambekBackend
