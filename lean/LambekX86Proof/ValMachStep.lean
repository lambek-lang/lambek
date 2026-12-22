import LambekX86Proof.ValMachSchedule

/-! Materialize an SSA schedule. Values constrain the bits of a register,
so a register move can retain a location even for ptrAddr. -/
namespace LambekX86Proof.ValMach
open LambekSpec LambekBackend
open LambekBackend.ValMach (Ctx)

structure World where
  state : MSSAState
  epoch : Nat

def erase (s : MSSAState) : MSSAState := { s with expr := .trap, regs := .empty }
def At (w : World) (s : MSSAState) := erase s = erase w.state

def Inputs (v : Values) (s : MSSACore) (xs : List Nat) :=
  ∀ r ∈ xs, s.word r = some (v r)

def Available (c : Ctx) (v : Values) (s : MSSACore) :=
  ∀ r, c.ready.get r = some () → s.word r = some (v r)

def Update (v : Values) (s u : MSSACore) (ds : List Nat) :=
  Inputs v u ds ∧ ∀ r, r ∉ ds → s.word r = some (v r) → u.word r = some (v r)

def Emits (a : MSSAMachine) (v : Values) (w z : World) (i : MSSAInstr) :=
  ∀ s : MSSAState, At w s → Inputs v s.toMSSACore i.uses →
    ∃ u out, stepMSSAInstr a s.toMSSACore i = some (u,out) ∧
      At z ⟨u,s.ioLog ++ out,s.mmioLog⟩ ∧ Update v s.toMSSACore u i.defs ∧
      u.status = s.status

def World.view (w : World) :=
  (w.state.stackSlots,w.state.heap.staticLocs,fun l => mssaBits w.state.heap (.ptr l 0))

def model (a : MSSAMachine) (v : Values) : Model World :=
  ⟨fun w z i => Emits a v w z i,World.epoch,World.view⟩

variable {a : MSSAMachine} {v : Values} {w z : World} {s : MSSAState} {c : Ctx}
  {i : MSSAInstr} {x y : MSSACore}

theorem Available.read (h : Available c v x) {rs} (ok : c.available rs = true) :
    Inputs v x rs := by
  intro r mem
  have some := List.all_eq_true.mp ok r mem
  obtain ⟨u,get⟩ := Option.isSome_iff_exists.mp some
  exact h r get

private theorem readyBind {rs : List Nat} {t : Verify.Table Unit} {r : Nat}
    (h : (rs.foldl (·.put · ()) t).get r = some ()) :
    r ∈ rs ∨ t.get r = some () := by
  induction rs generalizing t with
  | nil => exact .inr h
  | cons d ds ih =>
    rw [List.foldl_cons] at h
    rcases ih h with mem|hit
    · exact .inl (.tail _ mem)
    by_cases eq : r = d
    · exact .inl (eq ▸ List.mem_cons_self ..)
    rw [Verify.Table.get_put_ne _ _ eq] at hit
    exact .inr hit

theorem Available.bind (h : Available c v x) {ds} (write : Update v x y ds) :
    Available (c.bind ds) v y := by
  intro r get
  by_cases mem : r ∈ ds
  · exact write.1 r mem
  exact write.2 r mem (h r ((readyBind (t := c.ready) (rs := ds) get).resolve_left mem))

theorem updatePut {r : Nat} {val} (eq : mssaBits x.heap val = some (v r)) :
    Update v x (x.put r val) [r] := by
  constructor
  · intro j mem
    obtain rfl := List.mem_singleton.mp mem
    simp only [MSSACore.word,MSSACore.put,SortedMap.find?_insert_same]
    exact eq
  · intro j ne old
    have ne' : j ≠ r := fun eq => ne (List.mem_singleton.mpr eq)
    simp only [MSSACore.word,MSSACore.put,SortedMap.find?_insert_ne _ _ ne']
    exact old

theorem emitsPut {d} (defs : i.defs = [d])
    (step : ∀ s : MSSAState, At w s → Inputs v s.toMSSACore i.uses →
      ∃ val, mssaBits s.heap val = some (v d) ∧
        stepMSSAInstr a s.toMSSACore i = some (s.put d val,[])) :
    Emits a v w w i := by
  intro s atS read
  obtain ⟨val,bits,go⟩ := step s atS read
  refine ⟨_,_,go,?_,defs.symm ▸ updatePut bits,rfl⟩
  rw [List.append_nil]
  exact atS

theorem emitsWord {d} (defs : i.defs = [d])
    (step : ∀ s : MSSAState, At w s → Inputs v s.toMSSACore i.uses →
        stepMSSAInstr a s.toMSSACore i = some (s.put d (.word (v d)),[])) :
    Emits a v w w i :=
  emitsPut defs (fun s atS read => ⟨_,rfl,step s atS read⟩)

private theorem move {r d : Nat} (eq : v d = v r) (op : i = .movReg r d ∨ i = .slotCast r d) :
    Emits a v w w i := by
  rcases op with rfl|rfl
  all_goals
    apply emitsPut (d := d) rfl
    intro s _ read
    have get := read r (by simp [MSSAInstr.uses,MSSAInstr.address,MSSAInstr.operands])
    obtain ⟨val,found,bits⟩ := option_bind_some get
    exact ⟨val,eq.symm ▸ bits,by rw [stepMSSAInstr,found]; rfl⟩

theorem Event.emits (h : Event (model a v) v true w i z) : Emits a v w z i := by
  obtain ⟨eq,sil,clock⟩ := h
  clear clock
  cases i <;> try exact eq
  all_goals
    have e := sil rfl
    subst z
    rw [Equation] at eq
  case movReg => exact move eq (.inl rfl)
  case slotCast => exact move eq (.inr rfl)
  case alu op width r t d =>
    apply emitsWord (d := d) rfl
    intro s _ read
    change Inputs _ _ [r,t] at read
    rw [stepMSSAInstr,read r (by simp),read t (by simp),eq]
    rfl
  case aluImm op width n r d =>
    apply emitsWord (d := d) rfl
    intro s _ read
    change Inputs _ _ [r] at read
    rw [stepMSSAInstr,read r (by simp),eq]
    rfl
  case unop op r d =>
    apply emitsWord (d := d) rfl
    intro s _ read
    change Inputs _ _ [r] at read
    rw [stepMSSAInstr,read r (by simp),eq]
    rfl
  case divNz rem signed r t d =>
    apply emitsWord (d := d) rfl
    intro s _ read
    change Inputs _ _ [r,t] at read
    rw [stepMSSAInstr,read t (by simp),read r (by simp),eq.2]
    simp [guard,eq.1]
  case divConst n m k rem signed r d =>
    apply emitsWord (d := d) rfl
    intro s _ read
    change Inputs _ _ [r] at read
    rw [stepMSSAInstr,read r (by simp),eq.2]
    simp [guard,eq.1]

theorem Emits.step {n} (act : Emits a v w z i) (ready : Ready c i)
    (pc : s.expr = .step i n) (run : s.status = .running)
    (atS : At w s) (regs : Available c v s.toMSSACore) :
    ∃ t, MSSAStep a s t ∧ t.expr = n ∧ t.status = .running ∧ At z t ∧
      Available (c.bind i.defs) v t.toMSSACore := by
  obtain ⟨u,out,go,atU,write,status⟩ := act s atS (regs.read ready.1)
  exact ⟨⟨{u with expr := n},s.ioLog ++ out,s.mmioLog⟩,
    by simp only [MSSAStep,stepMSSA,run,MSSACore.transition,pc,go]; rfl,
    rfl,status.trans run,atU,by exact regs.bind write⟩

theorem Schedule.execute {b d e} (sched : Schedule (model a v) v c w b d z e)
    (pc : s.expr = b) (run : s.status = .running)
    (atS : At w s) (regs : Available c v s.toMSSACore) :
    ∃ t, MSSAStar a s t ∧ t.expr = e ∧ t.status = .running ∧ At z t ∧ Available d v t.toMSSACore := by
  induction sched generalizing s with
  | stop => exact ⟨s,.refl _,pc,run,atS,regs⟩
  | step ready act _ ih =>
    obtain ⟨_,go,pc',run',atU,regs'⟩ := act.emits.step ready pc run atS regs
    obtain ⟨t,path,done⟩ := ih pc' run' atU regs'
    exact ⟨t,.cons go path,done⟩

theorem flush {body d e} {domain : World → Prop}
    (chk : c.flush body = some (d,e)) (facts : Facts c v)
    (eqs : Equations (model a v) v c domain)
    (inside : domain w)
    (ops : Pending (model a v) v domain w c.effects.reverse z)
    (clock : w.epoch = 0) (pc : s.expr = body) (run : s.status = .running)
    (atS : At w s) (regs : Available c v s.toMSSACore) :
    ∃ t, MSSAStar a s t ∧ t.expr = e ∧ t.status = .running ∧ At z t ∧ Available d v t.toMSSACore := by
  unfold Ctx.flush at chk
  rw [← clock] at chk
  exact (scan facts eqs inside ops chk).execute pc run atS regs

end LambekX86Proof.ValMach
