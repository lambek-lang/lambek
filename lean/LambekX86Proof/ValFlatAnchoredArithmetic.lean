import LambekX86Proof.ValFlatAnchoredMask
import LambekX86Proof.ValFlatTemplatesAluResult

/-! Lift the balanced templates to Linux stack accesses. The register
effects and arithmetic facts are the ones proved by Flat.Alu. -/
namespace LambekX86Proof.Flat.Stitch.ScratchAlu
open LambekBackend hiding Flags
open LambekSpec hiding Instr
open _root_.X86 _root_.X86.User _root_.X86.User.Linux RuntimeWP Alu
open LambekBackend.X86 (Atom push pop copy extend mov tmp)

variable {c : Site} {v : V} {t : FileRegs} {i j off : Nat} {xs : NativeLower.Code}

theorem divConst_block {d m k : UInt64} {r s : Bool} {z x : X86Reg}
    (valid : divConstValid d m k s = true)
    (lower : NativeLower.magicDiv off d m k r s (.x86Gpr z) (.x86Gpr x) = .ok xs)
    (span : Span c.ctx (native xs) i j) (room : c.space v t)
    (temp : s = true → Temp c t off) :
    Exec c i j v t (fun u y =>
      u.get (reg z) = (ISel.evalDivConst .w64 d m k r s ⟨t.get (reg x)⟩).toBitVec ∧
      Framed t u (reg z :: temps d s) ∧ dirty c (t.get .rsp).toNat off s v y) := by
  rw [magicLower] at lower
  cases Except.ok.inj lower
  intro Q f next
  simp only [divConstValid_eval valid,show (evalDivNz .w64 r s ⟨t.get (reg x)⟩ d).toBitVec =
    quotient r s (t.get (reg x)) d.toBitVec from (div_eval r s _ _).symm] at next
  cases s
  · simp only [Bool.false_eq_true,↓reduceIte] at span
    split at span
    · rename_i h
      have work := Effect.powerDiv r z x d.toNat h d.toNat_lt t
      have eq : BitVec.ofNat 64 d.toNat = d.toBitVec :=
        (BitVec.ofNat_toNat 64 d.toBitVec).trans (BitVec.setWidth_eq _)
      rw [eq] at work
      apply liftEffect work span room.code
      intro flags
      refine next _ _ flags room.code ⟨Table.get_set_self ..,?_,Stores.refl⟩
      intro g ng
      simp [temps,h] at ng
      simp [Table.get_set',ng.1]
    · rename_i h
      obtain ⟨u,work,eq,rest⟩ := unsignedMagic valid r z x t
      exact liftEffect work span room.code fun flags => next u v flags room.code
        ⟨eq,by simpa [temps,h] using rest,Stores.refl⟩
  · exact signed_block valid span room (temp rfl) fun u y flags code mem eq rest =>
      next u y flags code ⟨eq,rest,mem⟩

variable {ctx : NativeLower.Ctx} {s s' : MSSACore} {log : List UInt64} {machine : MSSAMachine}
  {t : FileRegs} {z : X86Reg} {a b d : MVReg} {v : V} {c : Site} {i j : Nat} {xs : NativeLower.Code}
  {op : AluOp} {w : IntWidth}

theorem alu_step (env : Setup c v t ctx s)
    (input : Inputs ctx t s (.alu op w a b d))
    (dst : ctx.reg d true = .ok (.x86Gpr z)) (hz : Usable z)
    (lower : NativeLower.simple ctx (.alu op w a b d) = .ok xs)
    (span : Span c.ctx (native xs) i j)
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
    (span : Span c.ctx (native xs) i j)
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
    (span : Span c.ctx (native xs) i j)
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
    (span : Span c.ctx (native xs) i j)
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
    (span : Span c.ctx (native xs) i j)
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
    (span : Span c.ctx (native xs) i j)
    (path : Inside (.step (.divConst n m k r sign a d) e) ctx.f.body)
    (temp : sign = true → Temp c t ctx.fr.temp)
    (step : stepMSSAInstr machine s (.divConst n m k r sign a d) = some (s',log)) :
    Done c i j v t ctx (.divConst n m k r sign a d) s s' log := by
  obtain ⟨x,l,rx,_,left,lx⟩ := input a (List.mem_cons_self ..)
  have valid := scalarDivConst c.run.valid env.member path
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

end LambekX86Proof.Flat.Stitch.ScratchAlu
