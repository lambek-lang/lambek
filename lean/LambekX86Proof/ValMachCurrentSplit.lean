import LambekX86Proof.ValMachCurrent
import LambekX86Proof.ValMachLine

/-! Synchronize a split with the executable source machine. -/
namespace LambekX86Proof.ValMach
open LambekSpec LambekBackend
open LambekBackend.ValMach (Ctx Cursor checkExpr)

variable {p : Prog} {types : RawProgTypes} {r : RawState} {s : MSSAState}
  {env : Verify.Env} {x y : Verify.Ctx} {c : Ctx} {u z : Cursor}
  {a : MSSAMachine} {f : Func} {e : Expr} {low : Nat}
  {lo hi stride ptr n k l o : Nat} {w : UInt64}

variable {out : RawState} {t : Ctx} {high next : Nat}

theorem Line.finish (line : Line x c r high y t out next)
    (h : Current p types a r s c x low high) (lim : y.vs.size ≤ low)
    (range : RawRange out low) (safe : Safe p types {out with expr := e}) :
    Current p types a {out with expr := e} s t y low next := by
  obtain ⟨al,bd,words,rt,sup⟩ := line.run lim h.toLocal
  have id := congrArg RawState.funcId line.state
  have mmio := congrArg RawState.mmioLog line.state
  have st : Lag c.frames.size {out with regs := r.regs} s.toMSSACore := line.state.symm ▸ h.stack
  refine ⟨⟨al.change rfl rfl rfl,bd,words,rt.stay rfl rfl,sup.fits,sup.room,?_⟩,safe,?_,h.run,
    mmio.trans h.mmio,h.quiet,{st with levels := by rw [line.frames]; exact st.levels},
    h.roots.extend line.frames line.cap.ready,range,
    (congrArg RawState.caps line.state).trans h.caps⟩
  · intro v hv
    obtain ⟨w,fill,real⟩ := sup.realize v hv
    exact ⟨w,fill,real.tracked.replace rfl rfl rfl (.refl _),real.equations,real.available⟩
  change types.get out.funcId = _
  rw [show out.funcId = r.funcId from id,line.same.ft,h.table]

theorem Current.partition
    (h : Current p types a r s c x low u.tmp) (closed : p.hasExtern = false)
    (bound : y.vs.size ≤ low) (grows : Grows env f e)
    (pc : r.expr = .step (.mem (.ptrSplit lo hi stride ptr n k)) e)
    (valid : Verify.verifyExpr env f x r.expr = some y)
    (chk : checkExpr c u r.expr s.expr = some z) :
    ∃ r' c' x' u', r'.expr = e ∧ Current p types a r' s c' x' low u'.tmp ∧
      Advance (source p types a.stackLimit) r r' {} ∧ r'.ioLog.length ≤ r.ioLog.length + 1 ∧
      Verify.verifyExpr env f x' r'.expr = some y ∧
      checkExpr c' u' r'.expr s.expr = some z ∧
      Flow env f x c r s x' c' r' s ∧
      ∀ plan lp, Located p types a.stackLimit plan r c lp → Located p types a.stackLimit plan r' c' lp := by
  have placement : Placement p r {} := by unfold Placement; rw [pc]; trivial
  obtain ⟨_,go,safe⟩ := h.safe.step closed h.raw a.stackLimit placement
  have step := go
  rw [pc,Verify.verifyExpr] at valid
  obtain ⟨x',act,tail⟩ := option_bind_some valid
  have mem := act
  rw [Verify.step] at mem
  obtain ⟨seg,src,len⟩ := partitionTypes mem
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
  obtain ⟨w,read,run⟩ := option_bind_some run
  cases run
  cases result
  obtain ⟨_,_,_,ty⟩ := h.safe.typed h.raw h.table
  obtain ⟨_,blk,le⟩ := ty.partition pc raw read
  have lim := Nat.le_trans (grows tail) bound
  have ids := seg.names
  have size := seg.size
  simp only [List.range'_succ,List.length_cons,List.length_nil,List.cons.injEq] at ids size
  have l₁ : lo < low := Nat.lt_of_lt_of_le (by rw [size]; omega) lim
  have l₂ : hi < low := Nat.lt_of_lt_of_le (by rw [size]; omega) lim
  have line := Line.partition (c := c) (cur := u) seg src len raw read blk le (Option.some.inj select)
  let out := splitPtr r lo hi l o (stride*w.toNat)
  have adv : Advance (source p types a.stackLimit) r {out with expr := e} {} :=
    ⟨h.raw,step,h.mmio,List.prefix_refl _⟩
  refine ⟨_,_,_,_,rfl,(line.finish h (e := e) lim ((h.range.put l₁).put l₂) safe).descend 0,adv,Nat.le_succ _,tail,next,?_,
    fun _ _ loc => loc.step line.same adv pc rfl rfl⟩
  exact Flow.instr pc rfl rfl act (line.cap.child 0) rfl rfl rfl rfl
    seg.ctrl ((childTag _ _).trans line.tag)

theorem Current.index {pre one post m i} (trace : Traced env f c x r.expr)
    (h : Current p types a r s c x low u.tmp) (closed : p.hasExtern = false)
    (bound : y.vs.size ≤ low) (grows : Grows env f e)
    (pc : r.expr = .step (.mem (.splitIdxPos pre one post m k i n)) e)
    (valid : Verify.verifyExpr env f x r.expr = some y)
    (chk : checkExpr c u r.expr s.expr = some z) :
    ∃ r' c' x' u', r'.expr = e ∧ Current p types a r' s c' x' low u'.tmp ∧
      Advance (source p types a.stackLimit) r r' {} ∧ r'.ioLog.length ≤ r.ioLog.length + 1 ∧
      Verify.verifyExpr env f x' r'.expr = some y ∧
      checkExpr c' u' r'.expr s.expr = some z ∧
      Flow env f x c r s x' c' r' s ∧
      ∀ plan lp, Located p types a.stackLimit plan r c lp → Located p types a.stackLimit plan r' c' lp := by
  have placement : Placement p r {} := by unfold Placement; rw [pc]; trivial
  obtain ⟨_,go,safe⟩ := h.safe.step closed h.raw a.stackLimit placement
  have step := go
  rw [pc,Verify.verifyExpr] at valid
  obtain ⟨x',act,tail⟩ := option_bind_some valid
  have mem := act
  rw [Verify.step] at mem
  obtain ⟨_,_,_,_,_,seg,_⟩ := idxTypes mem
  have child : Traced env f c x' e := by
    obtain ⟨ft,ty,tr⟩ := trace
    rw [pc] at tr
    obtain ⟨_,checked,_,child⟩ := tr.step_inv
    rw [act] at checked
    cases checked
    exact ⟨ft,ty,child⟩
  rw [pc,checkExpr] at chk
  case x_1 => intros; rename_i impossible; cases impossible
  case x_2 => intros; rename_i impossible; cases impossible
  obtain ⟨⟨t,v⟩,select,next⟩ := option_bind_some chk
  rw [RawMachine.transition,pc,h.table] at go
  dsimp only [Option.bind_eq_bind,Option.bind_some] at go
  obtain ⟨_,run,result⟩ := option_bind_some go
  rw [RawMachine.memory] at run
  obtain ⟨k',idx,run⟩ := option_bind_some run
  obtain ⟨w,read,run⟩ := option_bind_some run
  rw [splitIndex_eq] at run
  cases run
  cases result
  cases select
  obtain ⟨_,_,_,ty⟩ := h.safe.typed h.raw h.table
  have lt := ty.indexBound pc idx read
  have lim := Nat.le_trans (grows tail) bound
  have ids := seg.names
  have size := seg.size
  simp only [List.range'_succ,List.length_cons,List.length_nil,List.cons.injEq] at ids size
  have l₁ : pre < low := Nat.lt_of_lt_of_le (by rw [size]; omega) lim
  have l₂ : one < low := Nat.lt_of_lt_of_le (by rw [size]; omega) lim
  have l₃ : post < low := Nat.lt_of_lt_of_le (by rw [size]; omega) lim
  have line := Line.splitIndex (high := u.tmp) mem child idx read lt
  let out := idxResult r k' w pre one post
  have adv : Advance (source p types a.stackLimit) r {out with expr := e} {} :=
    ⟨h.raw,step,h.mmio,List.prefix_refl _⟩
  refine ⟨_,_,_,_,rfl,(line.finish h (e := e) lim (((h.range.put l₁).put l₂).put l₃) safe).descend 0,adv,Nat.le_succ _,tail,next,?_,
    fun _ _ loc => loc.step line.same adv pc rfl rfl⟩
  exact Flow.instr pc rfl rfl act (line.cap.child 0) rfl rfl rfl rfl
    seg.ctrl ((childTag _ _).trans line.tag)

end LambekX86Proof.ValMach
