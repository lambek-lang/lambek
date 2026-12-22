import LambekX86Proof.ValMachControl

/-! Erasing proof ports and projecting a completed call to ABI words. -/
namespace LambekX86Proof.ValMach
open LambekSpec LambekBackend LambekBackend.ValMach

def represents (c : Ctx) (v : Values) (h : RawHeap) (x : VReg) (value : RawVal) :=
  if c.runtime x then mssaBits h value = some (v (c.reg x)) else value = .zeroSlot

def Represents (c : Ctx) (v : Values) (r : RawState) (xs : List VReg) :=
  ∀ x ∈ xs, ∀ value, r.regs.find? x = some value → represents c v r.heap x value

variable {c : Ctx} {v : Values} {r : RawState} {s : MSSACore}
  {xs : List VReg} {vs : List RawVal}

theorem projected (rep : Represents c v r xs) (get : RawMachine.values r xs = some vs) :
    (vs.filter (· != .zeroSlot)).mapM (mssaBits r.heap) = some ((c.live xs).map v) := by
  unfold RawMachine.values at get
  induction xs generalizing vs with
  | nil => cases get; rfl
  | cons x xs ih =>
    rw [List.mapM_cons] at get
    obtain ⟨a,hit,rest⟩ := option_bind_some get
    obtain ⟨as,tail,out⟩ := option_bind_some rest
    cases out
    have head := rep x (.head _) a hit
    have restEq := ih (fun y m => rep y (.tail _ m)) tail
    unfold represents at head
    split at head
    · rename_i live
      have nz : a ≠ .zeroSlot := by intro eq; rw [eq] at head; cases head
      rw [List.filter_cons_of_pos (by exact bne_iff_ne.mpr nz),List.mapM_cons,head,restEq]
      simp only [Ctx.live,List.filter_cons_of_pos live,List.map_cons]
      rfl
    · rename_i ghost
      subst a
      rw [List.filter_cons_of_neg (by decide)]
      simp only [Ctx.live,List.filter_cons_of_neg ghost]
      exact restEq

theorem words (h : Inputs v s xs) : xs.mapM s.word = some (xs.map v) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.mapM_cons,h x (.head _),ih (fun r mem => h r (.tail _ mem))]
    rfl

theorem values (h : Inputs v s xs) :
    ∃ ys, s.values xs = some ys ∧ ys.mapM (mssaBits s.heap) = some (xs.map v) := by
  unfold MSSACore.values
  induction xs with
  | nil => exact ⟨[],rfl,rfl⟩
  | cons x xs ih =>
    obtain ⟨a,hit,eq⟩ := option_bind_some (h x (.head _))
    obtain ⟨ys,tail,bits⟩ := ih (fun r mem => h r (.tail _ mem))
    exact ⟨a::ys,by rw [List.mapM_cons,hit,tail]; rfl,by rw [List.mapM_cons,eq,bits]; rfl⟩

theorem edgeValues (regs : Available c v s) (available : c.available (c.live xs) = true)
    (rep : Represents c v r xs) (get : RawMachine.values r xs = some vs) :
    ∃ ys, s.values (c.live xs) = some ys ∧
      ys.mapM (mssaBits s.heap) = (vs.filter (· != .zeroSlot)).mapM (mssaBits r.heap) := by
  obtain ⟨ys,read,bits⟩ := values (regs.read available)
  exact ⟨ys,read,bits.trans (projected rep get).symm⟩

def halted (s : MSSACore) (ws : List UInt64) :=
  { s with status := .halted (ws.map RawVal.word) }

theorem resume (st : Storage c.frames.size r s) (empty : c.frames.size = 0)
    (raw : r.callStack = []) (machine : s.callStack = [])
    (regs : Available c v s) (available : c.available (c.live xs) = true)
    (rep : Represents c v r xs) (get : RawMachine.values r xs = some vs) :
    RawMachine.resume .w64 r vs = some {r with status := .halted vs} ∧
    s.resume (c.live xs) = some (halted s ((c.live xs).map v)) ∧
    mssaRawOutcome {r with status := .halted vs} =
      some (.halted (((c.live xs).map v).map RawVal.word) r.ioLog r.mmioLog) := by
  rw [empty] at st
  obtain ⟨hw,slots⟩ := st.empty
  refine ⟨?_,?_,?_⟩
  · rw [RawMachine.resume,hw,raw]
    rfl
  · rw [halted,MSSACore.resume,slots,machine,words (regs.read available)]
    rfl
  · simp only [mssaRawOutcome,RawState.outcome?,Option.bind_eq_bind,Option.bind_some,
      projected rep get]
    rfl

theorem halt {a : MSSAMachine} {t : MSSAState}
    (st : Storage c.frames.size r t.toMSSACore) (empty : c.frames.size = 0)
    (raw : r.callStack = []) (machine : t.callStack = [])
    (regs : Available c v t.toMSSACore) (available : c.available (c.live xs) = true)
    (rep : Represents c v r xs) (get : RawMachine.values r xs = some vs)
    (pc : t.expr = .ret (c.live xs) c.abi) (run : t.status = .running)
    (io : t.ioLog = r.ioLog) (mmio : t.mmioLog = r.mmioLog) :
    ∃ u, MSSAStep a t u ∧ u.ioLog = r.ioLog ∧ u.mmioLog = r.mmioLog ∧
      u.outcome? = mssaRawOutcome {r with status := .halted vs} := by
  obtain ⟨_,go,out⟩ := resume st empty raw machine regs available rep get
  refine ⟨⟨halted t.toMSSACore ((c.live xs).map v),r.ioLog,r.mmioLog⟩,?_,rfl,rfl,?_⟩
  · simp only [MSSAStep,stepMSSA,run,MSSACore.transition,pc,MSSACore.control,go,
      Option.bind_eq_bind,Option.bind_some,Option.pure_def,Option.map_some,List.append_nil,io,mmio]
  · rw [out]; rfl

end LambekX86Proof.ValMach
