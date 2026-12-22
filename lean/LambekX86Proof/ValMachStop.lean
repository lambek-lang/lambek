import LambekX86Proof.ValMachShadow
import LambekX86Proof.ValMachOutput

/-! Terminating control edges. Exits carry the selected word, and traps
do not inspect registers or require an empty stack. -/
namespace LambekX86Proof.ValMach
open LambekSpec LambekBackend
open LambekBackend.ValMach (Ctx Cursor checkExpr)

variable {c d : Ctx} {u z : Cursor} {me : MSSAExpr} {p : Prog} {types : RawProgTypes}
  {a : MSSAMachine} {r : RawState} {s : MSSAState} {R : RawState → MSSAState → Prop}
  {v : Values}

theorem exitChecked {j cap} (chk : checkExpr c u (.exit j cap) me = some z) :
    ∃ t, c.flush me = some (t,.exit (t.reg j)) ∧ t.available [t.reg j] = true := by
  rw [checkExpr] at chk <;> try (intros; contradiction)
  obtain ⟨⟨t,e⟩,flush,rest⟩ := option_bind_some chk
  obtain ⟨_,ok,_⟩ := option_bind_some rest
  have good := guarded ok
  cases e <;> try contradiction
  simp only [Bool.and_eq_true,beq_iff_eq] at good
  obtain ⟨rfl,ready⟩ := good
  exact ⟨t,flush,ready⟩

theorem trapChecked {cap} (chk : checkExpr c u (.trap cap) me = some z) :
    ∃ t, c.flush me = some (t,.trap) := by
  rw [checkExpr] at chk <;> try (intros; contradiction)
  obtain ⟨⟨t,e⟩,flush,rest⟩ := option_bind_some chk
  obtain ⟨_,ok,_⟩ := option_bind_some rest
  have good := guarded ok
  cases e <;> try contradiction
  exact ⟨t,flush⟩

theorem stop {status : RawStatus}
    (terminal : ∀ r t, Observed r t → t.status ≠ .running → R r t)
    (last : status = .trapped ∨ ∃ w, status = .exited w)
    (live : r.status = .running) (run : s.status = .running)
    (io : r.ioLog = s.ioLog) (mmio : r.mmioLog = []) (quiet : s.mmioLog = [])
    (raw : RawMachine.transition p types zeroMmio noRawExtern a.stackLimit {} r =
      some {r with status})
    (mach : s.control a = some {s.toMSSACore with status})
    (ctrl : ∀ i e, s.expr ≠ .step i e) :
    Replay (source p types a.stackLimit) a R r s 0 := by
  let t := {s with status}
  have go : MSSAStep a s t := by
    rw [MSSAStep,stepMSSA,run]
    dsimp only
    rw [MSSACore.transition]
    split
    · rename_i eq
      exact False.elim (ctrl _ _ eq)
    rw [mach]
    simp only [Option.bind_eq_bind,Option.bind_some,Option.pure_def,Option.map_some,List.append_nil]
    rfl
  have stopped : t.status ≠ .running := by
    change status ≠ .running
    rcases last with rfl|⟨_,rfl⟩ <;> simp
  have obs : Observed {r with status} t := by
    refine ⟨?_,mmio,io,fun h => False.elim (stopped h),?_⟩
    · change status ≠ .stuck
      rcases last with rfl|⟨_,rfl⟩ <;> simp
    · intro out
      unfold t
      rcases last with rfl|⟨_,rfl⟩ <;>
        simp [MSSAState.outcome?,mssaRawOutcome,RawState.outcome?,mmio,quiet,io]
  exact .edge (running live run io mmio) (c := {}) ⟨live,raw,mmio,List.prefix_refl _⟩ go
    (terminal _ _ obs stopped)

theorem stopBlock {root : RawState}
    (terminal : ∀ r t, Observed r t → t.status ≠ .running → R r t)
    (trail : Trail (source p types a.stackLimit) root r) (io : root.ioLog = s.ioLog)
    {n : Nat} (block : Block (model a v) v (Within s) ⟨s,0⟩ (finish (shadow s r n) c) c)
    (avail : Available c v s.toMSSACore)
    (reads : Reads c v r) (ty : types.get r.funcId = some c.ft)
    (live : r.status = .running) (run : s.status = .running)
    (mmio : r.mmioLog = []) (quiet : s.mmioLog = [])
    (chk : checkExpr c u r.expr s.expr = some z)
    (safe : Safe p types r) (closed : p.hasExtern = false)
    (last : (∃ j cap, r.expr = .exit j cap) ∨ ∃ cap, r.expr = .trap cap) :
    ∃ k, Replay (source p types a.stackLimit) a R root s k := by
  have endCheck : ∃ t e, c.flush s.expr = some (t,e) ∧
      ((∃ j cap, r.expr = .exit j cap ∧ e = .exit (t.reg j) ∧ t.available [t.reg j] = true) ∨
       (∃ cap, r.expr = .trap cap ∧ e = .trap)) := by
    rcases last with ⟨j,cap,pc⟩|⟨cap,pc⟩ <;> rw [pc] at chk
    · obtain ⟨t,act,ready⟩ := exitChecked chk
      exact ⟨_,_,act,.inl ⟨_,_,pc,rfl,ready⟩⟩
    obtain ⟨t,act⟩ := trapChecked chk
    exact ⟨_,_,act,.inr ⟨_,pc,rfl⟩⟩
  obtain ⟨t,e,check,pc⟩ := endCheck
  have sched := block.scan check
  obtain ⟨y,path,done,runY,atY,regs⟩ := sched.execute rfl run rfl avail
  have log : r.ioLog = y.ioLog := (congrArg MSSAState.ioLog atY).symm
  have silentY : y.mmioLog = [] := (mssaStar_mmioLog_eq path).trans quiet
  apply trail.zip path io runY live (k := 0)
  rcases pc with ⟨j,cap,raw,rfl,ready⟩|⟨cap,raw,rfl⟩
  · obtain ⟨_,act,_⟩ := safe.step closed live a.stackLimit (c := {})
      (by unfold Placement; rw [raw]; trivial)
    rw [RawMachine.transition,raw,ty] at act
    dsimp only [Option.bind_eq_bind,Option.bind_some] at act
    obtain ⟨value,read,_⟩ := option_bind_some act
    have result := regs.read ready (t.reg j) (.head _)
    rw [sched.context.2.2,reads.word read] at result
    refine stop (status := .exited value) terminal (.inr ⟨_,rfl⟩) live runY log mmio silentY ?_ ?_ ?_
    · simp [RawMachine.transition,raw,ty,read]
    · simp [MSSACore.control,done,sched.context.2.2,result]
    · simp [done]
  refine stop (status := .trapped) terminal (.inl rfl) live runY log mmio silentY ?_ ?_ ?_
  · simp [RawMachine.transition,raw,ty]
  · simp [MSSACore.control,done]
  · simp [done]

end LambekX86Proof.ValMach
