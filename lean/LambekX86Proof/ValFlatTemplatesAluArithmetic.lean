import LambekX86Proof.ValFlatTemplatesAluAddresses

namespace LambekX86Proof.Flat.Alu
open LambekBackend hiding Flags
open LambekSpec hiding Instr
open _root_.X86 _root_.X86.User _root_.X86.User.Linux RuntimeWP
open LambekBackend.X86 (Atom)

variable {ctx : NativeLower.Ctx} {s s' : MSSACore} {log : List UInt64} {machine : MSSAMachine}
  {t : FileRegs} {z : X86Reg} {a b d : MVReg} {v : V} {c : Context} {i j : Nat} {xs : NativeLower.Code}
  {op : AluOp} {w : IntWidth}

theorem alu_step (env : Setup c v t ctx s)
    (input : Inputs ctx t s (.alu op w a b d))
    (dst : ctx.reg d true = .ok (.x86Gpr z)) (hz : Usable z)
    (lower : NativeLower.simple ctx (.alu op w a b d) = .ok xs)
    (span : Span c (native xs) i j)
    (step : stepMSSAInstr machine s (.alu op w a b d) = some (s',log)) :
    Done c i j v t ctx (.alu op w a b d) s s' log := by
  obtain ⟨x,l,rx,hx,left,lx⟩ := input a (List.mem_cons_self ..)
  obtain ⟨y,r,ry,hy,right,ry'⟩ := input b (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  simp only [NativeLower.simple,dst,rx,ry,bind,Except.bind,NativeLower.alu] at lower
  cases Except.ok.inj lower
  rw [stepMSSAInstr,left,right] at step
  have work := Writes.xalu op w t hz hx hy.1 hy.2.2
  rw [lx,ry'] at work
  exact doneWord rfl rfl rfl dst (w := evalAluOp op w l r) step (work.exec span env.room)

theorem ptrEq_step (env : Setup c v t ctx s)
    (input : Inputs ctx t s (.ptrEq a b d))
    (dst : ctx.reg d true = .ok (.x86Gpr z)) (hz : Usable z)
    (lower : NativeLower.simple ctx (.ptrEq a b d) = .ok xs)
    (span : Span c (native xs) i j)
    (step : stepMSSAInstr machine s (.ptrEq a b d) = some (s',log)) :
    Done c i j v t ctx (.ptrEq a b d) s s' log := by
  obtain ⟨x,l,rx,hx,left,lx⟩ := input a (List.mem_cons_self ..)
  obtain ⟨y,r,ry,hy,right,ry'⟩ := input b (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  simp only [NativeLower.simple,dst,rx,ry,bind,Except.bind,NativeLower.alu,env.arch] at lower
  cases Except.ok.inj lower
  rw [stepMSSAInstr,left,right] at step
  have work := Writes.xalu .eq .u64 t hz hx hy.1 hy.2.2
  rw [lx,ry'] at work
  exact doneWord rfl rfl rfl dst (w := evalAluOp .eq .u64 l r) step (work.exec span env.room)

theorem aluImm_step {n : Int} (env : Setup c v t ctx s)
    (input : Inputs ctx t s (.aluImm op w n a d))
    (dst : ctx.reg d true = .ok (.x86Gpr z)) (hz : Usable z)
    (lower : NativeLower.simple ctx (.aluImm op w n a d) = .ok xs)
    (span : Span c (native xs) i j)
    (step : stepMSSAInstr machine s (.aluImm op w n a d) = some (s',log)) :
    Done c i j v t ctx (.aluImm op w n a d) s s' log := by
  obtain ⟨x,l,rx,hx,left,lx⟩ := input a (List.mem_cons_self ..)
  have work := Writes.immediate env.arch rx dst hz hx lower t
  rw [stepMSSAInstr,left] at step
  rw [lx] at work
  exact doneWord rfl rfl rfl dst (w := evalAluOp op w l (w.trunc64 (mssaImm n))) step
    (work.exec span env.room)

theorem unop_step {u : UnOp} (env : Setup c v t ctx s)
    (input : Inputs ctx t s (.unop u a d))
    (dst : ctx.reg d true = .ok (.x86Gpr z))
    (lower : NativeLower.simple ctx (.unop u a d) = .ok xs)
    (span : Span c (native xs) i j)
    (step : stepMSSAInstr machine s (.unop u a d) = some (s',log)) :
    Done c i j v t ctx (.unop u a d) s s' log := by
  obtain ⟨x,l,rx,_,left,lx⟩ := input a (List.mem_cons_self ..)
  simp only [NativeLower.simple,dst,rx,bind,Except.bind] at lower
  cases Except.ok.inj lower
  rw [stepMSSAInstr,left] at step
  have work := Writes.unary u t z x
  rw [lx] at work
  exact doneWord rfl rfl rfl dst (w := evalUnOp .w64 u l) step (work.exec span env.room)

theorem divNz_step {r sign : Bool} (env : Setup c v t ctx s)
    (input : Inputs ctx t s (.divNz r sign a b d))
    (dst : ctx.reg d true = .ok (.x86Gpr z)) (hz : Usable z)
    (lower : NativeLower.simple ctx (.divNz r sign a b d) = .ok xs)
    (span : Span c (native xs) i j)
    (step : stepMSSAInstr machine s (.divNz r sign a b d) = some (s',log)) :
    Done c i j v t ctx (.divNz r sign a b d) s s' log := by
  obtain ⟨x,l,rx,hx,left,lx⟩ := input a (List.mem_cons_self ..)
  obtain ⟨y,n,ry,hy,right,ny⟩ := input b (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  simp only [NativeLower.simple,dst,rx,ry,bind,Except.bind,NativeLower.divide] at lower
  cases Except.ok.inj lower
  rw [stepMSSAInstr,left,right] at step
  by_cases nz : n.toNat ≠ 0
  · have work := Writes.divide r sign z x y t hz hx hy (by
      rw [ny]; exact fun h => nz (congrArg BitVec.toNat h))
    rw [lx,ny] at work
    simp only [bind,Option.bind,guard,pure] at step
    rw [ite_eq_left nz] at step
    exact doneWord rfl rfl rfl dst (w := evalDivNz .w64 r sign l n) step (work.exec span env.room)
  · simp only [bind,Option.bind,guard] at step
    rw [ite_eq_right nz] at step
    contradiction

theorem divConst_step {r sign : Bool} {n m k : UInt64} {e : MSSAExpr}
    (env : Setup c v t ctx s)
    (input : Inputs ctx t s (.divConst n m k r sign a d))
    (dst : ctx.reg d true = .ok (.x86Gpr z))
    (lower : NativeLower.simple ctx (.divConst n m k r sign a d) = .ok xs)
    (span : Span c (native xs) i j)
    (path : Inside (.step (.divConst n m k r sign a d) e) ctx.f.body)
    (temp : sign = true → Temp c v t ctx.fr.temp)
    (step : stepMSSAInstr machine s (.divConst n m k r sign a d) = some (s',log)) :
    Done c i j v t ctx (.divConst n m k r sign a d) s s' log := by
  obtain ⟨x,l,rx,_,left,lx⟩ := input a (List.mem_cons_self ..)
  obtain ⟨_,_,_,stack,_⟩ := env.stack
  obtain ⟨_,_,frame,_⟩ := stack.frames
  have valid := scalarDivConst c.valid frame.member path
  simp only [NativeLower.simple,dst,rx,bind,Except.bind] at lower
  have work := divConst_block valid lower span env.room temp
  rw [lx] at work
  rw [stepMSSAInstr,left] at step
  by_cases nz : n.toNat ≠ 0
  · simp only [bind,Option.bind,guard,pure] at step
    rw [ite_eq_left nz] at step
    exact donePut rfl dst (val := .word (evalDivConst n m k r sign l)) (w := evalDivConst n m k r sign l) rfl step work
  · simp only [bind,Option.bind,guard] at step
    rw [ite_eq_right nz] at step
    contradiction

end LambekX86Proof.Flat.Alu
