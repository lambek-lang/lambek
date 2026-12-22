import LambekBackend.PhysMachine

/-! Operational TSO. Each instruction runs on the issuing core's byte overlay.
The shared image changes only on FIFO propagation or a serialized instruction.
The overlay is a specification of forwarding, never a global write-back. -/
namespace LambekBackend
open LambekSpec

structure StoreEntry where
  addr : PhysAddr
  bytes : List UInt8
deriving DecidableEq

def StoreEntry.commit (e : StoreEntry) (m : PhysMem) : PhysMem :=
  m.writeSharedBytes e.addr e.bytes

def commitBuf (m : PhysMem) : List StoreEntry → PhysMem
  | [] => m
  | e :: es => commitBuf (e.commit m) es

/-- Later entries shadow earlier ones byte by byte, including partial overlaps. -/
def readTso (m : PhysMem) (buf : List StoreEntry) (a : PhysAddr) (w : IntWidth) :=
  (commitBuf m buf).read a w

/-- External requests suspend at the same boundary as stepPhys. -/
inductive TsoStatus where
  | running
  | returned
  | trapped
  | external (decl : PhysExtern)
  | mmioRead (w : IntWidth) (addr : UInt64) (dst : X86Reg)

structure TsoThread where
  tid : Nat
  phys : PhysState := {}
  buf : List StoreEntry := []
  status : TsoStatus := .running

structure TsoState where
  mem : PhysMem := {}
  threads : List TsoThread
  trace : List UInt64 := []

def TsoState.halted (s : TsoState) : Bool :=
  s.threads.all fun t => t.buf.isEmpty && match t.status with
    | .returned | .trapped => true
    | _ => false

/-- The sequential observation retains the full local event history as well as
the chronological stream of emitted words. -/
structure TsoObservation where
  phys : PhysState
  status : TsoStatus
  trace : List UInt64

def TsoThread.observe (t : TsoThread) (m : PhysMem) (trace : List UInt64) : TsoObservation :=
  let base := { m with privateSpills := t.phys.mem.privateSpills }
  ⟨{ t.phys with mem := commitBuf base t.buf }, t.status, trace⟩

def PhysStep.result : PhysStep → PhysState
  | .next s | .returned s | .trapped s | .external _ s | .mmioRead _ _ _ s => s

def PhysStep.status : PhysStep → TsoStatus
  | .next _ => .running
  | .returned _ => .returned
  | .trapped _ => .trapped
  | .external d _ => .external d
  | .mmioRead w a r _ => .mmioRead w a r

def PhysInstr.output (s : PhysState) (trace : List UInt64) : PhysInstr → List UInt64
  | .ioEmit r => trace ++ [s.gprs.get r]
  | _ => trace

/-- One sequential instruction, without any memory scheduling. -/
def stepSC (p : PhysProg) (o : TsoObservation) : Option TsoObservation := do
  let .running := o.status | none
  let i ← p.fetch o.phys.pc
  let r ← stepPhys p o.phys
  return ⟨r.result, r.status, i.output o.phys o.trace⟩

def PhysInstr.drains : PhysInstr → Bool
  | .fence .seqCst _ | .fence _ .dma | .globalBarrier
  | .atomicStore _ .seqCst .. | .atomicRmw .. | .atomicCas .. | .atomicCas128 .. => true
  | _ => false

/-- Shared write footprints, including implicit pushes. A write of the old
value must still propagate, so a diff of the two memories would be unsound. -/
def PhysInstr.pending (s : PhysState) : PhysInstr → List StoreEntry
  | .storeMem w b d r => [⟨s.addr b d, encodeLE w (s.gprs.get r)⟩]
  | .atomicStore w _ b d r => [⟨s.addr b d, encodeLE w (w.trunc64 (s.gprs.get r))⟩]
  | .storeVec _ b d r => [⟨s.addr b d, s.xmms.get r⟩]
  | .pushReg r => [⟨s.sp - 8, encodeLE .u64 (s.gprs.get r)⟩]
  | .enterFrame _ a =>
    if 16 < a then [⟨s.sp - 8, encodeLE .u64 (s.gprs.get .rbp)⟩] else []
  | .callDirect _ | .callIndirect _ =>
    let rip := (s.mem.codeAddr (s.pc.1, s.pc.2 + 1)).getD 0
    [⟨s.sp - 8, encodeLE .u64 (UInt64.ofNat rip)⟩]
  | _ => []

structure TsoUpdate where
  thread : TsoThread
  mem : PhysMem
  trace : List UInt64

/-- Keep the private spill factor local. Only a draining operation may
publish the sequential result directly. -/
def retireTso (m : PhysMem) (t : TsoThread) (s : PhysState) (i : PhysInstr)
    (o : TsoObservation) : TsoUpdate :=
  let buf := if i.drains then [] else t.buf ++ i.pending s
  let mem := if i.drains then { o.phys.mem with privateSpills := m.privateSpills }
             else m
  let localState := { o.phys with mem := { privateSpills := o.phys.mem.privateSpills } }
  ⟨⟨t.tid, localState, buf, o.status⟩, mem, o.trace⟩

def issueTso (p : PhysProg) (m : PhysMem) (tr : List UInt64) (t : TsoThread) :
    Option TsoUpdate := do
  let o := t.observe m tr
  let i ← p.fetch o.phys.pc
  guard (!i.drains || t.buf.isEmpty)
  let u ← stepSC p o
  return retireTso m t o.phys i u

def flushTso (m : PhysMem) (tr : List UInt64) (t : TsoThread) : Option TsoUpdate :=
  match t.buf with
  | [] => none
  | e :: es => some ⟨{ t with buf := es }, e.commit m, tr⟩

inductive TsoAction where
  | issue (tid : Nat)
  | flush (tid : Nat)
deriving DecidableEq

/-- Each position contributes at most two edges. The scheduler cannot
change a thread ID, duplicate a thread or update two positions at once. -/
def tsoMoves (p : PhysProg) (m : PhysMem) (tr : List UInt64) :
    List TsoThread → List (TsoAction × TsoState)
  | [] => []
  | t :: ts =>
    let wrap := fun (a : TsoAction) (u : TsoUpdate) =>
      (a, TsoState.mk u.mem (u.thread :: ts) u.trace)
    ((issueTso p m tr t).map (wrap (.issue t.tid))).toList ++
    ((flushTso m tr t).map (wrap (.flush t.tid))).toList ++
    (tsoMoves p m tr ts).map fun (a, s) => (a, { s with threads := t :: s.threads })

def TsoState.moves (p : PhysProg) (s : TsoState) := tsoMoves p s.mem s.trace s.threads

def TsoStep (p : PhysProg) (s : TsoState) (a : TsoAction) (u : TsoState) : Prop :=
  (a, u) ∈ s.moves p

inductive TsoSteps (p : PhysProg) : TsoState → TsoState → Prop where
  | refl (s) : TsoSteps p s s
  | cons {s a u v} : TsoStep p s a u → TsoSteps p u v → TsoSteps p s v

def runTso (p : PhysProg) (s : TsoState) : List TsoAction → Option TsoState
  | [] => some s
  | a :: actions => do
    let edge ← (s.moves p).find? fun e => decide (e.1 = a)
    runTso p edge.2 actions

end LambekBackend
