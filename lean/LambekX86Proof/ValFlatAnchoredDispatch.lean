import LambekX86Proof.ValFlatAnchoredArithmetic
import LambekX86Proof.ValFlatTemplatesAluResult

/-! Lift the balanced templates to Linux stack accesses. The register
effects and arithmetic facts are the ones proved by Flat.Alu. -/
namespace LambekX86Proof.Flat.Stitch.ScratchAlu
open LambekBackend hiding Flags
open LambekSpec hiding Instr
open _root_.X86 _root_.X86.User _root_.X86.User.Linux RuntimeWP Alu
open LambekBackend.X86 (Atom push pop copy extend mov tmp)

variable {ctx : NativeLower.Ctx} {s s' : MSSACore} {log : List UInt64} {machine : MSSAMachine}
  {t : FileRegs} {z : X86Reg} {a b d : MVReg} {v : V} {c : Site} {i j : Nat} {xs : NativeLower.Code}

theorem movImm_step {word : UInt64} (env : Setup c v t ctx s)
    (dst : ctx.reg d true = .ok (.x86Gpr z))
    (lower : NativeLower.simple ctx (.movImm word d) = .ok xs)
    (span : Span c.ctx (native xs) i j)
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
    (span : Span c.ctx (native xs) i j)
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
    (span : Span c.ctx (native xs) i j)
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
    (span : Span c.ctx (native xs) i j)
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
    (span : Span c.ctx (native xs) i j)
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
    (span : Span c.ctx (native xs) i j)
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
  exact next t v f env.room.code ⟨⟨by simp [MSSAInstr.defs],fun _ _ _ => rfl⟩,Stores.refl⟩

theorem leaAddr_block {mode : AddrMode} (env : Setup c v t ctx s)
    (input : Inputs ctx t s (.leaAddr mode d))
    (dst : ctx.reg d true = .ok (.x86Gpr z))
    (lower : NativeLower.simple ctx (.leaAddr mode d) = .ok xs)
    (span : Span c.ctx (native xs) i j)
    (step : stepMSSAInstr machine s (.leaAddr mode d) = some (s',log)) :
    Done c i j v t ctx (.leaAddr mode d) s s' log := by
  rw [NativeLower.simple] at lower
  simp only [dst,bind,Except.bind] at lower
  rw [stepMSSAInstr] at step
  cases mode with
  | baseDisp b n =>
    obtain ⟨x,a,src,ok,word,get⟩ := input b (List.mem_cons_self ..)
    rw [evalAddr_baseDisp word] at step
    obtain ⟨u,h,rest⟩ := Effect.baseDisp env.arch src ok.2.2 lower t
    rw [get] at h
    apply doneWord rfl rfl rfl dst (w := a + mssaImm n) step
    apply Writes.exec _ span env.room
    refine ⟨_,effect h,Table.get_set_self ..,?_⟩
    intro g ng
    simp at ng
    rw [Table.get_set',ite_eq_right ng.1,rest g ng.2.2]
  | sib b q scale n =>
    obtain ⟨x,a,src,_,word,get⟩ := input b (List.mem_cons_self ..)
    obtain ⟨y,e,idx,_,word',get'⟩ := input q (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    cases hscale : [1,2,4,8].contains scale
    · rw [evalAddr,hscale] at step
      contradiction
    rw [evalAddr_sib word word' hscale] at step
    obtain ⟨u,h,rest⟩ := Effect.indexed env.arch src idx hscale lower t
    rw [get,get'] at h
    apply doneWord rfl rfl rfl dst (w := a + e * UInt64.ofNat scale + mssaImm n) step
    apply Writes.exec _ span env.room
    refine ⟨_,effect h,Table.get_set_self ..,?_⟩
    intro g ng
    simp at ng
    rw [Table.get_set',ite_eq_right ng.1,rest g ng.2.1 ng.2.2]
  | stackSlot k n =>
    rw [evalAddr] at step
    cases hit : s.stackSlots.lookup k with
    | none => rw [hit] at step; contradiction
    | some pair =>
      obtain ⟨l,sz⟩ := pair
      obtain ⟨off,lookup,bits⟩ := env.localAddr hit
      simp only [hit,bind,Option.bind,bits] at step
      rw [NativeLower.addr,lookup,env.arch] at lower
      cases Except.ok.inj lower
      exact doneWord rfl rfl rfl dst
        (w := UInt64.ofNat ((t.get .rsp).toNat + off) + mssaImm n) step
        ((Writes.ofEffect (Effect.stackAddr t z off n)).exec span env.room)
  | ripStatic id n =>
    cases Except.ok.inj lower
    obtain ⟨img,raw,live⟩ := env.image
    rw [evalAddr] at step
    cases hit : s.heap.staticLocs.lookup id with
    | none => rw [hit] at step; contradiction
    | some l =>
      obtain ⟨b,_,_,_,_,_,_,alive,_⟩ := live.statics id l hit
      have bits : mssaBits s.heap (.ptr l 0) = some (UInt64.ofNat b.baseAddr) := by
        rw [mssaBits,alive.1]; rfl
      simp only [hit,bind,Option.bind,bits] at step
      apply doneWord rfl rfl rfl dst (w := UInt64.ofNat b.baseAddr + mssaImm n) step
      exact ValueExec.direct env.room.code (fun k => ripStatic_block span raw live hit bits env.room.code k)

theorem fnAddr_step {id : FuncId} (env : Setup c v t ctx s)
    (dst : ctx.reg d true = .ok (.x86Gpr z))
    (lower : NativeLower.simple ctx (.fnAddr id d) = .ok xs)
    (span : Span c.ctx (native xs) i j)
    (step : stepMSSAInstr machine s (.fnAddr id d) = some (s',log)) :
    Done c i j v t ctx (.fnAddr id d) s s' log := by
  simp only [NativeLower.simple,dst,bind,Except.bind,NativeLower.symbol] at lower
  cases Except.ok.inj lower
  obtain ⟨img,raw,live⟩ := env.image
  rw [stepMSSAInstr] at step
  cases hit : s.heap.codeAddrs.lookup id with
  | none => rw [hit] at step; contradiction
  | some val =>
    rw [hit] at step
    apply doneWord rfl rfl rfl dst (w := UInt64.ofNat val) step
    exact ValueExec.direct env.room.code (fun k => fnAddr_block span raw live hit env.room.code k)

variable {ctx : NativeLower.Ctx} {s s' : MSSACore} {log : List UInt64} {machine : MSSAMachine}
  {t : FileRegs} {op : MSSAInstr} {v : V} {c : Site} {i j : Nat} {xs : NativeLower.Code}
  {e : MSSAExpr}

theorem dispatch (family : PureInstr op) (env : Setup c v t ctx s)
    (input : Inputs ctx t s op) (output : Outputs ctx op)
    (lower : NativeLower.simple ctx op = .ok xs) (span : Span c.ctx (native xs) i j)
    (path : Inside (.step op e) ctx.f.body)
    (temp : needsTemp op = true → Temp c t ctx.fr.temp)
    (step : stepMSSAInstr machine s op = some (s',log)) :
    Done c i j v t ctx op s s' log := by
  cases op <;> try contradiction
  case depPreserve => exact depPreserve_step env lower span step
  all_goals obtain ⟨z,dst,hz⟩ := output _ (List.mem_cons_self ..)
  case movImm => exact movImm_step env dst lower span step
  case movReg => exact movReg_step env input dst lower span step
  case slotCast => exact slotCast_step env input dst lower span step
  case leaAddr => exact leaAddr_block env input dst lower span step
  case alu => exact alu_step env input dst hz lower span step
  case aluImm => exact aluImm_step env input dst hz lower span step
  case unop => exact unop_step env input dst lower span step
  case divNz => exact divNz_step env input dst hz lower span step
  case divConst => exact divConst_step env input dst lower span path temp step
  case select => exact select_step env input dst lower span step
  case ptrEq => exact ptrEq_step env input dst hz lower span step
  case fnAddr => exact fnAddr_step env dst lower span step
  case hasFeat => exact hasFeat_step env dst lower span step

end LambekX86Proof.Flat.Stitch.ScratchAlu
