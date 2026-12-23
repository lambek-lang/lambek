import LambekX86Proof.ValMachCurrentStep
import LambekX86Proof.ValMachLea
import LambekX86Proof.ValMachMakePack

/-! Static data addresses come from the installed image. A static
register pair is an address and an element count, in that order. -/
namespace LambekX86Proof.ValMach
open LambekSpec LambekBackend
open LambekBackend.ValMach (Ctx Cursor checkExpr)

variable {p : Prog} {types : RawProgTypes} {r : RawState} {s : MSSAState}
  {env : Verify.Env} {x y : Verify.Ctx} {c : Ctx} {u z : Cursor} {d : VReg}
  {a : MSSAMachine} {f : Func} {e : Expr} {ptr len lo hi id : Nat}

theorem Safe.statics (safe : Safe p types r) (run : r.status = .running) :
    r.heap.staticsOk p = true := by
  obtain ⟨_,state,_,ss,proj,wf⟩ := safe
  have running : state.status = .running := by
    rw [proj.status] at run
    cases h : state.status <;> rw [h] at run <;> first | rfl | cases run
  obtain ⟨_,get,_,_⟩ := ss.thread
  obtain ⟨_,_,_,valid⟩ := wf.model running
  unfold RawEquiv projectRawState at proj
  rw [get] at proj
  cases proj
  exact (valid.heap _ (packLogExt_refl _) valid.history).heap.statics

theorem Batch.static {l n w} (seg : Segment x y [ptr,len])
    (loc : r.heap.staticLocs.lookup id = some l) (bits : mssaBits r.heap (.ptr l 0) = some w) :
    Batch x c r y ((c.add (.leaAddr (.ripStatic id 0) ptr)).add (.movImm n len))
      (RawMachine.put (RawMachine.put r ptr (.ptr l 0)) len (.word n)) := by
  have ids := seg.names
  have size := seg.size
  simp only [List.length_cons,List.length_nil,List.range'_succ,List.cons.injEq] at ids size
  have le : ptr < (frontier len).vs.size := by rw [frontier_size]; omega
  apply (Batch.localOp (i := .leaAddr (.ripStatic id 0) ptr) (by omega) le bits (.no (by rintro _ _ (eq|eq|⟨_,eq⟩) <;> cases eq))
    (fun _ _ _ _ eq _ _ => LocalOp.static loc bits eq)).trans
  exact Batch.slot (by rw [frontier_size]; exact Nat.le_refl _) (by omega) (w := n)
    rfl (.word rfl) (fun _ _ _ _ eq => .literal eq)

variable {low : Nat}

theorem Current.staticPtr
    (h : Current p types a r s c x low u.tmp) (closed : p.hasExtern = false)
    (width : p.wordWidth = .w64) (img : c.p = p)
    (bound : y.vs.size ≤ low) (grows : Grows env f e)
    (pc : r.expr = .step (.mem (.staticPtr ptr len lo hi id)) e)
    (valid : Verify.verifyExpr env f x r.expr = some y)
    (chk : checkExpr c u r.expr s.expr = some z) :
    ∃ r' c' x', r'.expr = e ∧ Current p types a r' s c' x' low u.tmp ∧
      Advance (source p types a.stackLimit) r r' {} ∧ r'.ioLog.length ≤ r.ioLog.length + 1 ∧
      Verify.verifyExpr env f x' r'.expr = some y ∧
      checkExpr c' u r'.expr s.expr = some z ∧
      Flow env f x c r s x' c' r' s ∧
      ∀ plan lp, Located p types a.stackLimit plan r c lp → Located p types a.stackLimit plan r' c' lp := by
  have placement : Placement p r {} := by unfold Placement; rw [pc]; trivial
  obtain ⟨_,go,safe⟩ := h.safe.step closed h.raw a.stackLimit placement
  have step := go
  rw [pc,Verify.verifyExpr] at valid
  obtain ⟨x',act,tail⟩ := option_bind_some valid
  have mem := act
  rw [Verify.step] at mem
  have seg := staticSegment mem
  rw [pc,checkExpr] at chk
  case x_1 => intros; rename_i impossible; cases impossible
  case x_2 => intros; rename_i impossible; cases impossible
  obtain ⟨⟨t,v⟩,select,next⟩ := option_bind_some chk
  rw [RawMachine.transition,pc,h.table] at go
  dsimp only [Option.bind_eq_bind,Option.bind_some] at go
  obtain ⟨_,run,result⟩ := option_bind_some go
  rw [RawMachine.memory,width] at run
  obtain ⟨decl,lookup,run⟩ := option_bind_some run
  obtain ⟨l,loc,run⟩ := option_bind_some run
  obtain ⟨stride,strideEq,run⟩ := option_bind_some run
  obtain ⟨_,_,run⟩ := option_bind_some run
  cases run
  cases result
  rw [Ctx.step,img,lookup] at select
  dsimp only [Option.bind_eq_bind,Option.bind_some] at select
  rw [strideEq] at select
  cases select
  have ident : decl.id = id := by
    unfold Prog.lookupStatic? at lookup
    have ok := List.find?_some lookup
    exact beq_iff_eq.mp ok
  obtain ⟨_,b,_,block⟩ := Verify.Static.block (h.safe.statics h.raw) (List.mem_of_find?_eq_some lookup)
  have key := block.loc
  rw [ident,loc] at key
  cases key
  have bits : mssaBits r.heap (.ptr l 0) = some (.ofNat b.baseAddr) := by
    simp [mssaBits,block.get,guard]
  let n := UInt64.ofNat (decl.bytes.length / stride)
  let out := RawMachine.put (RawMachine.put r ptr (.ptr l 0)) len (.word n)
  have batch := Batch.static (n := n) (c := c) seg loc bits
  have adv : Advance (source p types a.stackLimit) r {out with expr := e} {} :=
    ⟨h.raw,step,h.mmio,List.prefix_refl _⟩
  refine ⟨_,_,_,rfl,(batch.current h (e := e) (Nat.le_trans (grows tail) bound) safe).descend 0,adv,Nat.le_succ _,tail,next,?_,
    fun _ _ loc => loc.step batch.same adv pc rfl rfl⟩
  exact Flow.instr pc rfl rfl act (batch.cap.child 0) rfl rfl rfl rfl
    seg.ctrl ((childTag _ _).trans batch.tag)

end LambekX86Proof.ValMach
