import LambekX86Proof.ValMachCurrentStep
import LambekX86Proof.ValMachMode
import LambekX86Proof.ValMachFieldTypes
import LambekX86Proof.ValMachMakePack

/-! Synchronize field projection with folded address formation. -/
namespace LambekX86Proof.ValMach
open LambekSpec LambekBackend
open LambekBackend.ValMach (Ctx Cursor checkExpr)

variable {p : Prog} {types : RawProgTypes} {r : RawState} {s : MSSAState}
  {env : Verify.Env} {x y : Verify.Ctx} {c : Ctx} {u z : Cursor}
  {a : MSSAMachine} {f : Func} {e : Expr}
  {d witness k i j ptr one l o off : Nat}

theorem ptrAt {b} (read : r.heap.getBlock l = some b) (le : o+off ≤ b.size) :
    mssaBits r.heap (.ptr l o) = some (UInt64.ofNat (b.baseAddr+o)) ∧
    mssaBits r.heap (.ptr l (o+off)) = some (UInt64.ofNat (b.baseAddr+o)+UInt64.ofNat off) := by
  simp only [mssaBits,read,Option.bind_eq_bind,Option.bind_some,guard,
    ite_eq_left le,ite_eq_left (show o ≤ b.size by omega),← Nat.add_assoc,UInt64.ofNat_add]
  exact ⟨rfl,rfl⟩

theorem Batch.field {fld : FieldLayout} {b : AllocBlock}
    (names : Segment x y [d,witness]) (rt : c.runtime witness = false)
    (live : ptr < x.vs.size) (raw : r.regs.find? ptr = some (.ptr l o))
    (read : r.heap.getBlock l = some b) (le : o+fld.off ≤ b.size) :
    Batch x c r y (c.add (.leaAddr (c.addr ptr fld.off) d)) (RawMachine.field r l o fld d witness) := by
  obtain ⟨old,bits⟩ := ptrAt (r := r) read le
  have ids := names.names
  have size := names.size
  simp only [List.length_cons,List.length_nil,List.range'_succ,List.cons.injEq] at ids size
  have lt : d < (frontier witness).vs.size := by rw [frontier_size]; omega
  apply (Batch.localOp (i := .leaAddr (c.addr ptr fld.off) d) (by omega) lt bits (.no (by rintro _ _ (eq|eq|⟨_,eq⟩) <;> cases eq)) _).trans
  · exact Batch.proof (by rw [frontier_size]; exact Nat.le_refl _) (by omega) (by rw [Ctx.runtime,(sameAdd ..).ft]; exact rt)
  intro v sc al bd dst tr facts _ _
  rw [← sc.bits al bd raw old live] at dst
  exact (tr.addrMode facts).op dst

variable {low : Nat}

theorem Current.field
    (h : Current p types a r s c x low u.tmp) (closed : p.hasExtern = false)
    (trace : Traced env f c x r.expr) (img : c.p = p)
    (bound : y.vs.size ≤ low) (grows : Grows env f e)
    (pc : r.expr = .step (.mem (.ptrField d witness k i j ptr one)) e)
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
  obtain ⟨seg,live,_,_,_,erased⟩ := fieldTypes mem
  rw [pc,checkExpr] at chk
  case x_1 => intros; rename_i impossible; cases impossible
  case x_2 => intros; rename_i impossible; cases impossible
  obtain ⟨⟨t,v⟩,select,next⟩ := option_bind_some chk
  rw [RawMachine.transition,pc,h.table] at go
  dsimp only [Option.bind_eq_bind,Option.bind_some] at go
  obtain ⟨_,run,result⟩ := option_bind_some go
  rw [RawMachine.memory] at run
  obtain ⟨⟨l,o⟩,get,run⟩ := option_bind_some run
  have raw : r.regs.find? ptr = some (.ptr l o) := by
    obtain ⟨val,hit,eq⟩ := option_bind_some get
    cases val <;> cases eq
    exact hit
  obtain ⟨cl,layout,run⟩ := option_bind_some run
  obtain ⟨arm,sel,run⟩ := option_bind_some run
  obtain ⟨fld,field,eq⟩ := option_bind_some run
  cases eq
  cases result
  obtain ⟨_,_,_,ty⟩ := h.safe.typed h.raw h.table
  obtain ⟨_,read,le⟩ := ty.field (h.safe.schema ty.index) pc raw layout sel field
  rw [Verify.listGet_eq] at sel field
  rw [Ctx.step,img,layout] at select
  simp only [Option.bind_eq_bind,Option.bind_some,sel,field] at select
  cases select
  have rt : c.runtime witness = false := by
    obtain ⟨ft,fromFt,tr⟩ := trace
    rw [pc] at tr
    obtain ⟨_,checked,_,child⟩ := tr.step_inv
    rw [act] at checked
    cases checked
    have tr' : Traced env f c x' e := ⟨ft,fromFt,child⟩
    simp [Ctx.runtime,tr'.values erased,ValTy.isZeroSlot]
  let out := RawMachine.field r l o fld d witness
  have batch := Batch.field (fld := fld) seg rt live raw read le
  have adv : Advance (source p types a.stackLimit) r {out with expr := e} {} :=
    ⟨h.raw,step,h.mmio,List.prefix_refl _⟩
  refine ⟨_,_,_,rfl,(batch.current h (e := e) (Nat.le_trans (grows tail) bound) safe).descend 0,adv,Nat.le_succ _,tail,next,?_,
    fun _ _ loc => loc.step batch.same adv pc rfl rfl⟩
  exact Flow.instr pc rfl rfl act (batch.cap.child 0) rfl rfl rfl rfl
    seg.ctrl ((childTag _ _).trans batch.tag)

end LambekX86Proof.ValMach
