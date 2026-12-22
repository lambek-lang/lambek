import LambekX86Proof.ValFlatTemplatesAluResult

namespace LambekX86Proof.Flat.Alu
open LambekBackend hiding Flags
open LambekSpec hiding Instr
open _root_.X86 _root_.X86.User _root_.X86.User.Linux RuntimeWP
open LambekBackend.X86 (Atom)

structure Setup (c : Context) (v : V) (t : FileRegs) (ctx : NativeLower.Ctx)
    (s : MSSACore) : Prop where
  arch : ctx.arch = .x86_64
  room : Space c v (t.get .rsp).toNat headroom
  image : ∃ img, AddressRel c.view 0 img c.layout.heap ∧ AddressRel c.view c.base img s.heap
  stack : ∃ pt a root, StackRel c.prog c.fp v s ctx.f pt ctx.fr a root ∧ a.gpr.get .rsp = t.get .rsp
  caps : s.caps = fun _ => false

variable {ctx : NativeLower.Ctx} {s s' : MSSACore} {log : List UInt64} {machine : MSSAMachine}
  {t : FileRegs} {z : X86Reg} {d : MVReg} {v : V} {c : Context} {i j : Nat} {xs : NativeLower.Code}

theorem Setup.localAddr (env : Setup c v t ctx s)
    {k l sz : Nat} (hit : s.stackSlots.lookup k = some (l,sz)) :
    ∃ n, ctx.stackOff k = .ok n ∧ mssaBits s.heap (.ptr l 0) =
      some (UInt64.ofNat ((t.get .rsp).toNat+n)) := by
  obtain ⟨_,_,_,stack,sp⟩ := env.stack
  obtain ⟨_,_,frame,_⟩ := stack.frames
  obtain ⟨left,right,eq,_⟩ := List.lookup_eq_some_iff.mp hit
  obtain ⟨n,b,off,live,_,base,_⟩ := frame.locals k l sz (by rw [eq]; simp)
  refine ⟨n,by rw [NativeLower.Ctx.stackOff,off]; rfl,?_⟩
  rw [mssaBits,live.1]
  change some (UInt64.ofNat b.baseAddr) = _
  rw [base,sp]

theorem Setup.tempOfLayout (env : Setup c v t ctx s)
    (bound : ctx.fr.temp + 8 ≤ ctx.fr.spec.bytes) (align : ctx.fr.temp % 8 = 0) :
    Temp c v t ctx.fr.temp := by
  obtain ⟨_,a,_,stack,sp⟩ := env.stack
  obtain ⟨entry,_,frame,_⟩ := stack.frames
  have space := frame.frame
  rw [sp] at space
  refine Temp.ofFrame space ?_ env.room.align bound align
  have low := frame.ret.low
  cases link : ctx.fr.link
  · have := (frame.leaf link).1
    omega
  · obtain ⟨base,_,_,pad,_,top⟩ := frame.linked link
    rw [sp] at top
    omega

theorem leaAddr_block {mode : AddrMode} (env : Setup c v t ctx s)
    (input : Inputs ctx t s (.leaAddr mode d))
    (dst : ctx.reg d true = .ok (.x86Gpr z))
    (lower : NativeLower.simple ctx (.leaAddr mode d) = .ok xs)
    (span : Span c (native xs) i j)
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
    refine ⟨_,h.saves,Table.get_set_self ..,?_⟩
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
    refine ⟨_,h.saves,Table.get_set_self ..,?_⟩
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
    (span : Span c (native xs) i j)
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

end LambekX86Proof.Flat.Alu
