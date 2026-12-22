import LambekX86Proof.ValFlatTemplatesAluArithmetic

namespace LambekX86Proof.Flat.Alu
open LambekBackend hiding Flags
open LambekSpec hiding Instr
open _root_.X86 _root_.X86.User _root_.X86.User.Linux RuntimeWP
open LambekBackend.X86 (Atom)

variable {ctx : NativeLower.Ctx} {s s' : MSSACore} {log : List UInt64} {machine : MSSAMachine}
  {t : FileRegs} {z : X86Reg} {a b d : MVReg} {v : V} {c : Context} {i j : Nat} {xs : NativeLower.Code}

theorem movImm_step {word : UInt64} (env : Setup c v t ctx s)
    (dst : ctx.reg d true = .ok (.x86Gpr z))
    (lower : NativeLower.simple ctx (.movImm word d) = .ok xs)
    (span : Span c (native xs) i j)
    (step : stepMSSAInstr machine s (.movImm word d) = some (s',log)) :
    Done c i j v t ctx (.movImm word d) s s' log := by
  simp only [NativeLower.simple,dst,bind,Except.bind] at lower
  cases Except.ok.inj lower
  have work := Effect.literal t z word.toNat
  rw [show BitVec.ofNat 64 word.toNat = word.toBitVec from
    (BitVec.ofNat_toNat 64 word.toBitVec).trans (BitVec.setWidth_eq _)] at work
  exact doneWord rfl rfl rfl dst (w := word) step ((Writes.ofEffect work).exec span env.room)

theorem movReg_step (env : Setup c v t ctx s)
    (input : Inputs ctx t s (.movReg a d))
    (dst : ctx.reg d true = .ok (.x86Gpr z))
    (lower : NativeLower.simple ctx (.movReg a d) = .ok xs)
    (span : Span c (native xs) i j)
    (step : stepMSSAInstr machine s (.movReg a d) = some (s',log)) :
    Done c i j v t ctx (.movReg a d) s s' log := by
  obtain ⟨x,l,rx,_,left,lx⟩ := input a (List.mem_cons_self ..)
  simp only [NativeLower.simple,dst,rx,bind,Except.bind,move_ok] at lower
  cases Except.ok.inj lower
  obtain ⟨val,hit,bits⟩ := Option.bind_eq_some_iff.mp left
  rw [stepMSSAInstr,hit] at step
  have work := Effect.move t z x
  rw [lx] at work
  exact donePut rfl dst bits step ((Writes.ofEffect work).exec span env.room)

theorem slotCast_step (env : Setup c v t ctx s)
    (input : Inputs ctx t s (.slotCast a d))
    (dst : ctx.reg d true = .ok (.x86Gpr z))
    (lower : NativeLower.simple ctx (.slotCast a d) = .ok xs)
    (span : Span c (native xs) i j)
    (step : stepMSSAInstr machine s (.slotCast a d) = some (s',log)) :
    Done c i j v t ctx (.slotCast a d) s s' log := by
  obtain ⟨x,l,rx,_,left,lx⟩ := input a (List.mem_cons_self ..)
  simp only [NativeLower.simple,dst,rx,bind,Except.bind,move_ok] at lower
  cases Except.ok.inj lower
  obtain ⟨val,hit,bits⟩ := Option.bind_eq_some_iff.mp left
  rw [stepMSSAInstr,hit] at step
  have work := Effect.move t z x
  rw [lx] at work
  exact donePut rfl dst bits step ((Writes.ofEffect work).exec span env.room)

theorem select_step {w : IntWidth} {cond : MVReg} (env : Setup c v t ctx s)
    (input : Inputs ctx t s (.select w cond a b d))
    (dst : ctx.reg d true = .ok (.x86Gpr z))
    (lower : NativeLower.simple ctx (.select w cond a b d) = .ok xs)
    (span : Span c (native xs) i j)
    (step : stepMSSAInstr machine s (.select w cond a b d) = some (s',log)) :
    Done c i j v t ctx (.select w cond a b d) s s' log := by
  obtain ⟨k,p,rk,_,test,kp⟩ := input cond (List.mem_cons_self ..)
  obtain ⟨x,l,rx,_,left,lx⟩ := input a (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  obtain ⟨y,r,ry,_,right,ry'⟩ := input b
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
  simp only [NativeLower.simple,dst,rk,rx,ry,bind,Except.bind] at lower
  rw [stepMSSAInstr,test,left,right] at step
  have work := Effect.choose lower t
  have eq : p.toBitVec = 0#64 ↔ p.toNat = 0 := BitVec.toNat_inj.symm
  simp only [kp,lx,ry',eq] at work
  apply doneWord rfl rfl rfl dst (w := evalSelect w p l r) step
  rw [evalSelect,← clip_word,apply_ite UInt64.toBitVec]
  exact (Writes.ofEffect work).exec span env.room

theorem hasFeat_step {feat : IsaFeat} (env : Setup c v t ctx s)
    (dst : ctx.reg d true = .ok (.x86Gpr z))
    (lower : NativeLower.simple ctx (.hasFeat feat d) = .ok xs)
    (span : Span c (native xs) i j)
    (step : stepMSSAInstr machine s (.hasFeat feat d) = some (s',log)) :
    Done c i j v t ctx (.hasFeat feat d) s s' log := by
  simp only [NativeLower.simple,dst,bind,Except.bind] at lower
  split at lower
  · cases Except.ok.inj lower
    rw [stepMSSAInstr,env.caps] at step
    exact doneWord rfl rfl rfl dst (w := 0) step
      ((Writes.ofEffect (Effect.literal t z 0)).exec span env.room)
  · cases Except.ok.inj lower
    obtain ⟨_,bad,_⟩ := span
    simp [native,List.mapM_cons,template] at bad

theorem depPreserve_step {srcs dsts : List MVReg} (env : Setup c v t ctx s)
    (lower : NativeLower.simple ctx (.depPreserve srcs dsts) = .ok xs)
    (span : Span c (native xs) i j)
    (step : stepMSSAInstr machine s (.depPreserve srcs dsts) = some (s',log)) :
    Done c i j v t ctx (.depPreserve srcs dsts) s s' log := by
  change Except.ok [.dep srcs dsts] = Except.ok xs at lower
  cases Except.ok.inj lower
  change some (s,[]) = some (s',log) at step
  cases step
  have eq : j = i := Span.empty span
  subst j
  refine ⟨rfl,rfl,?_⟩
  intro Q f next
  exact next t v f env.room.code ⟨⟨by simp [MSSAInstr.defs],fun _ _ _ => rfl⟩,Changes.refl⟩

end LambekX86Proof.Flat.Alu
