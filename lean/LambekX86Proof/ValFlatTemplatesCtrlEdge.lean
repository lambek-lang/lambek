import LambekX86Proof.ValFlatTemplatesCtrlRoom

namespace LambekX86Proof.Flat
open LambekBackend hiding Flags
open LambekSpec hiding Instr
open _root_.X86 _root_.X86.User _root_.X86.User.Linux RuntimeWP
open Alu

namespace Ctrl
variable {c : Context} {t u : FileRegs} {f : Flags} {v : V} {Q : Post}
  {i j n dest : Nat} {a : IntRegs} {r : X86Reg}

variable {s : MSSAState} {dst : MSSACore} {limit : Nat} {ctx : NativeLower.Ctx}
  {p : Plan} {args : List MVReg} {ps : MPorts} {body next : MSSAExpr} {id : Nat}
  {fn : MSSAFunc} {env : NativeLower.Scope} {key : JoinId}


private theorem arm_ids {body : MSSAExpr} {es : List MSSAExpr} (mem : body ∈ es) :
    (joinIds body).Sublist (joinIdsArms es) := by
  induction mem with
  | head => rw [joinIdsArms]; exact List.sublist_append_left ..
  | tail _ _ ih => rw [joinIdsArms]; exact ih.trans (List.sublist_append_right ..)

theorem join_fresh (hf : fn ∈ c.prog.funcs)
    (path : Inside (.jp key ps body next) fn.body) :
    key ∉ joinIds body ++ joinIds next := by
  obtain ⟨tab,ok⟩ := Option.isSome_iff_exists.mp (scalarJoinIds c.valid hf)
  have unique := Verify.Table.make_keys_unique ok
  simp only [List.map_map,Function.comp_def,List.map_id_fun'] at unique
  have inside {e root} (h : Inside e root) : (joinIds e).Sublist (joinIds root) := by
    induction h with
    | here => exact List.Sublist.refl _
    | step _ ih | call _ ih | loop _ ih | join _ ih => rw [joinIds]; exact ih
    | jpLeft _ ih => rw [joinIds]; exact (ih.trans (List.sublist_append_left ..)).cons _
    | jpRight _ ih => rw [joinIds]; exact (ih.trans (List.sublist_append_right ..)).cons _
    | spawnLeft _ ih => rw [joinIds]; exact ih.trans (List.sublist_append_left ..)
    | spawnRight _ ih => rw [joinIds]; exact ih.trans (List.sublist_append_right ..)
    | arm mem _ ih => rw [joinIds]; exact ih.trans (arm_ids mem)
  have nd := unique.sublist (inside path)
  rw [joinIds] at nd
  exact (List.nodup_cons.mp nd).1

def install (s : MSSAState) (key : JoinId) (ps : MPorts) (body next : MSSAExpr) : MSSAState :=
  {s with joins := s.joins.insert key ((ps.map Prod.fst,body),s.loopTarget),expr := next}

theorem jp_step (hf : fn ∈ c.prog.funcs) (path : Inside (.jp key ps body next) fn.body)
    (run : s.status = .running) (expr : s.expr = .jp key ps body next)
    (env : NativeLower.Scope) (id limit : Nat) :
    let out := install s key ps body next
    MSSAStep ⟨c.prog,limit⟩ s out ∧
    out.joins.find? key = some ((ps.map Prod.fst,body),s.loopTarget) ∧
    (env.joins.put key (id,ps)).get key = some (id,ps) ∧
    ∀ j ∈ joinIds body ++ joinIds next, out.joins.find? j = s.joins.find? j ∧
      (env.joins.put key (id,ps)).get j = env.joins.get j := by
  refine ⟨?_,SortedMap.find?_insert_same ..,Verify.Table.get_put_same ..,?_⟩
  · simp only [MSSAStep,stepMSSA,run,MSSACore.transition,MSSACore.control,expr,
      bind,pure,Option.bind_some,Option.map_some,List.append_nil,install]
  intro j hj
  have ne : j ≠ key := fun eq => join_fresh hf path (eq ▸ hj)
  exact ⟨SortedMap.find?_insert_ne _ _ ne,Verify.Table.get_put_ne _ _ ne⟩

theorem jmp_step {back : MSSALoop} (run : s.status = .running) (expr : s.expr = .jmp key args)
    (lookup : s.joins.find? key = some ((ps.map Prod.fst,body),back))
    (jump : MSSACore.jump {s.toMSSACore with loopTarget := back} (ps.map Prod.fst,body) args =
      some dst) : MSSAStep ⟨c.prog,limit⟩ s ⟨dst,s.ioLog,s.mmioLog⟩ := by
  simp only [run,expr] at jump
  simp only [MSSAStep,stepMSSA,run,MSSACore.transition,MSSACore.control,expr,lookup,jump,
    bind,pure,Option.bind_some,Option.map_some,List.append_nil]

theorem loop_step (run : s.status = .running) (expr : s.expr = .loop args ps body)
    (jump : MSSACore.jump {s.toMSSACore with loopTarget := some (ps.map Prod.fst,body)}
      (ps.map Prod.fst,body) args = some dst) :
    MSSAStep ⟨c.prog,limit⟩ s ⟨dst,s.ioLog,s.mmioLog⟩ := by
  simp only [run,expr] at jump
  simp only [MSSAStep,stepMSSA,run,MSSACore.transition,MSSACore.control,expr,jump,
    bind,pure,Option.bind_some,Option.map_some,List.append_nil]

theorem contLoop_step (run : s.status = .running) (expr : s.expr = .contLoop args)
    (back : s.loopTarget = some (ps.map Prod.fst,body))
    (jump : s.jump (ps.map Prod.fst,body) args = some dst) :
    MSSAStep ⟨c.prog,limit⟩ s ⟨dst,s.ioLog,s.mmioLog⟩ := by
  simp only [MSSAStep,stepMSSA,run,MSSACore.transition,MSSACore.control,expr,back,jump,
    bind,pure,Option.bind_some,Option.map_some,List.append_nil]

theorem resume_step {abi} (run : s.status = .running) (expr : s.expr = .ret args abi)
    (resume : s.resume args = some dst) :
    MSSAStep ⟨c.prog,limit⟩ s ⟨dst,s.ioLog,s.mmioLog⟩ := by
  simp only [MSSAStep,stepMSSA,run,MSSACore.transition,MSSACore.control,expr,resume,
    bind,pure,Option.bind_some,Option.map_some,List.append_nil]

theorem transfer_suffix {before after : NativeLower.Out} (arch : ctx.arch = .x86_64)
    (owner : ctx.f.id = p.fn)
    (lower : NativeLower.transferCode ctx env before id ps args = .ok after) :
    ∃ moves zero, NativeLower.edgeMoves ctx args ps = .ok moves ∧
      (zero = [] ∨ zero = NativeLower.upper ctx) ∧
      after = before.emit (moves ++ zero ++ [.x (.jmp (p.fn,id))]) := by
  unfold NativeLower.transferCode at lower
  split at lower
  · rename_i pt hit
    cases run : NativeLower.edgeMoves ctx args ps with
    | error => rw [run] at lower; contradiction
    | ok moves =>
      simp only [run,jump_eq arch owner,bind,Except.bind] at lower
      cases Except.ok.inj lower
      refine ⟨moves,_,rfl,?_,rfl⟩
      split <;> simp
  · contradiction

theorem edge_block {nextState : MSSAState} {img : ImageOffsets}
    (step : MSSAStep ⟨c.prog,limit⟩ s nextState)
    (image : AddressRel c.view c.base img s.heap)
    (label : Label c p id) (layout : Layout c p j)
    (span : AtCode c i j (p.finish [.x (.jmp (p.fn,id))]))
    (room : ∀ y, Changes (t.get .rsp) v y → Room c (t.get .rsp) y)
    (k : ∀ off u f' y, MSSAStep ⟨c.prog,limit⟩ s nextState →
      AddressRel c.view c.base img nextState.heap → Target c (p.dest id) off →
      Keeps t u → Changes (t.get .rsp) v y → c.wp Q ⟨u,c.pcAt off,f'⟩ y) :
    c.wp Q ⟨t,c.pcAt i,f⟩ v :=
  go label layout span room fun off u g y =>
    k off u g y step (imagePreserved (s := s) (t := nextState) image (KeepsImage.step step))

end Ctrl
end LambekX86Proof.Flat
