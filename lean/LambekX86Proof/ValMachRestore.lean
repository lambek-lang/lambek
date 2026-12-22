import LambekX86Proof.ValMachPopEvent
import LambekX86Proof.ValMachReenter

/-! Restore the saved register interpretation over a later heap. Calls
can change any bytes. Only the identity, address and size of each old
block enter the interpretation of a saved register. -/
namespace LambekX86Proof.ValMach
open LambekSpec LambekBackend
open LambekBackend.ValMach (Ctx ports)

variable {r : RawState} {s : MSSAState} {x : Verify.Ctx} {c : Ctx} {l : Header}
  {p : Prog} {types : RawProgTypes} {a : MSSAMachine}
  {plan : CertLivePlan} {env : Verify.Env} {g : Func}

def Header.rawResume (l : Header) (r : RawState) (regs : RegEnv) : RawState :=
  {r with funcId := l.raw.funcId, expr := l.body, regs, joins := l.raw.joins,
          joinLoops := l.raw.joinLoops, loopTarget := l.raw.loopTarget, hwStack := l.raw.hwStack,
          callStack := l.raw.callStack, stackUsed := r.stackUsed - rawCallFrameOverhead .w64}

def Header.machResume (l : Header) (s : MSSAState) (regs : RegEnv) : MSSAState :=
  {s with funcId := l.mach.funcId,expr := l.code,regs,joins := l.mach.joins,
          loopTarget := l.mach.loopTarget,stackSlots := l.mach.stackSlots,
          callStack := l.mach.callStack,stackUsed := s.stackUsed - rawCallFrameOverhead .w64}

theorem Header.Valid.restored {vs ws bs rs ts}
    (h : Header.Valid p types plan env g l) (tag : l.retained = false)
    (back : Back p types plan env g l.outer l.ctx l.raw l.mach l.labels)
    (old : Storage l.ctx.frames.size l.raw l.mach.toMSSACore) (mem : Extends l.raw.heap r.heap)
    (rest : Stack p types plan env g l.raw l.mach l.labels)
    (st : Storage 0 r s.toMSSACore) (run : s.status = .running) (io : r.ioLog = s.ioLog)
    (mmio : r.mmioLog = []) (quiet : s.mmioLog = []) (caps : r.caps = s.caps)
    (safe : Safe p types (l.rawResume r rs))
    (raw : RawMachine.bindVals l.raw.regs (l.params.map Prod.fst) vs = some rs)
    (fits : Fits l.params vs) (pair : Matching (vs.filter (· != .zeroSlot)) ws)
    (bits : (vs.filter (· != .zeroSlot)).mapM (mssaBits r.heap) = some bs)
    (bits' : ws.mapM (mssaBits s.heap) = some bs)
    (mach : RawMachine.bindVals l.mach.regs ((LambekBackend.ValMach.ports l.params).map Prod.fst) ws = some ts)
    (reach : CursorAt p types a.stackLimit (l.rawResume r rs) l.path l.labels) :
    Active p types a plan env g (l.rawResume r rs) (l.machResume s ts) := by
  have heap : s.heap = r.heap := st.heap
  rw [heap] at bits'
  obtain ⟨_,verified,upper⟩ := h.valid
  have lim := Nat.le_trans (h.scalar.grows verified) upper
  have bound := (h.saved.extendHeap old.heap mem).bind h.params lim fits pair bits' bits raw mach
  let y := l.rawResume r rs
  let t := l.machResume s ts
  let d := l.ctx.bind ((LambekBackend.ValMach.ports l.params).map Prod.fst)
  have regs : Bank l.entry d y t.toMSSACore g.numVals l.start.tmp :=
    bound.change rfl rfl rfl heap rfl rfl
  have beginEq : l.beginCtx = d.child := by rw [Header.beginCtx,tag]; rfl
  have prefixOk : Current p types a y t l.beginCtx l.entry g.numVals l.start.tmp := by
    have current : Storage l.beginCtx.frames.size y t.toMSSACore :=
      ⟨heap,st.next,congrArg (· - rawCallFrameOverhead .w64) st.used,by
        rw [beginEq,childFrames]; exact old.levels,old.slots,st.status⟩
    have empty : l.beginCtx.pending = .nil ∧ l.beginCtx.effects = [] ∧ l.beginCtx.epoch = 0 := by
      rw [beginEq]
      rcases child d 0 with same|same <;> rw [same] <;> exact h.empty
    have rr : ReadyRoots l.beginCtx := by
      rw [beginEq]
      rcases child d 0 with same|same <;> rw [same] <;>
        exact h.ready.extend rfl (readyBind l.ctx _)
    have bank : Bank l.entry l.beginCtx y t.toMSSACore g.numVals l.start.tmp := by
      rw [beginEq]
      exact regs.child 0
    exact ⟨bank.localState empty current io,safe,h.ft,run,mmio,quiet,current.lag,rr,
      h.range.params h.params lim raw,caps⟩
  have pres : Retains l.ctx l.mach t :=
    Retains.bind h.saved h.params lim mach (by change Extends l.mach.heap s.heap; rw [old.heap,heap]; exact mem)
  refine ⟨_,_,_,l.start,prefixOk,io,h.locate rfl rfl reach,rest.change mem rfl rfl rfl rfl,
    back.next ?_ pres,h.trace,h.scalar,h.valid,h.checked⟩
  have cap := h.params.keep (out := y) raw rfl mem
  refine ⟨?_,rfl,rfl,rfl,rfl,rfl,rfl,?_,?_,⟨rfl,rfl⟩,fun _ => h.trace⟩
  · rw [beginEq]
    exact {cap with}
  · have loop := h.binding
    rw [tag] at loop
    exact Prod.ext loop h.joins
  rw [beginEq,childTag]
  rfl

end LambekX86Proof.ValMach
