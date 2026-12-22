import LambekProof.RawWP
import LambekSpec.ConcSoloCollapse

/-! A block is a pure state transformer. Static continuations compose by
structural recursion. Dynamic transfers yield their remaining schedule to
the Elgot iterator. A cut retains the whole store, including the frame stack,
so the same formula also specifies incomplete and failed executions. -/

namespace LambekProof
open LambekSpec RawMachine

structure LiftEnv where
  state : RawState
  fuel : Fuel

abbrev LiftExpr := LiftEnv → LiftEnv

/-- The four primitive algebras share the raw value representation. In
particular, access threads the heap once and unpack binds all slots at once. -/
def liftInstr (m : Machine) (t : RawFuncTypes) (c : RawChoice) (s : RawState) :
    Instr → Option RawState
  | .pure op args d => (evalPure m.prog.wordWidth t s op args).map (put s d)
  | .ghost op => ghost s op
  | .mem op => memory m.prog t m.limit c s op
  | .effect op => effect m.mmio s op

/-- Dynamic exits from a block. Jumps use parallel substitution. A direct
call saves the caller's lexical join and loop environments until resume. -/
def transfer (m : Machine) (s : RawState) : Expr → Option RawState
  | .call target rs _ ds _ _ _ next => call m.prog m.ext m.limit s target rs ds next
  | .jmp j rs .. => do
    jump {s with loopTarget := (s.joinLoops.find? j).getD none} (← s.joins.find? j) rs
  | .contLoop rs .. => do jump s (← s.loopTarget) rs
  | .tailCall target rs .. => do
    guard s.hwStack.isEmpty
    enter m.prog s target (← values s rs)
  | .ret rs .. => do resume m.prog.wordWidth s (← values s rs)
  | .exit r _ => do return {s with status := .exited (← word s r)}
  | .trap _ => some {s with status := .trapped}
  | _ => none

def failed (s : RawState) : LiftEnv := ⟨{s with status := .stuck},[]⟩

mutual
def liftExpr (m : Machine) (e : Expr) (x : LiftEnv) : LiftEnv :=
  let s := x.state
  match e, x.fuel, s.status, m.types.get s.funcId with
  | .step i next, c::cs, .running, some t =>
    match liftInstr m t c s i with
    | none => failed s
    | some y => liftExpr m next ⟨{y with expr := next},cs⟩
  | .jp j vs _ _ body next, _::cs, .running, some _ =>
    liftExpr m next ⟨{s with
      joins := s.joins.insert j (vs.map Prod.fst,body),
      joinLoops := s.joinLoops.insert j s.loopTarget, expr := next},cs⟩
  | .loop rs _ _ vs _ _ body, _::cs, .running, some _ =>
    let dest := (vs.map Prod.fst,body)
    match jump {s with loopTarget := some dest} dest rs with
    | none => failed s
    | some y => liftExpr m body ⟨y,cs⟩
  | .branch test arms, c::cs, .running, some t =>
    match narrow m.prog t c s test with
    | none => failed s
    | some (i,y) => liftArms m s arms i ⟨y,cs⟩
  | _, _::cs, .running, some _ =>
    match transfer m s e with
    | none => failed s
    | some y => ⟨y,cs⟩
  | _, _::_, .running, none => failed s
  | _, _, _, _ => ⟨s,[]⟩

def liftArms (m : Machine) (before : RawState) (es : List Expr) (idx : Nat) (env : LiftEnv) : LiftEnv :=
  match es, idx, env with
  | [], _, _ => failed before
  | e::_, 0, ⟨s,cs⟩ => liftExpr m e ⟨{s with expr := e},cs⟩
  | _::es, i+1, x => liftArms m before es i x
end

namespace LiftEnv

def finish (x : LiftEnv) (m : Machine) := m.run x.fuel x.state

/-- Each nonempty block consumes at least one choice. -/
def Correct (m : Machine) (cs : Fuel) (s : RawState) (x : LiftEnv) : Prop :=
  WP m cs s (fun u => u = x.finish m) ∧ x.fuel.length ≤ cs.length.pred

variable {m : Machine} {s y : RawState} {c : RawChoice} {cs : Fuel} {x : LiftEnv}

theorem advance (run : s.status = .running)
    (go : transition m.prog m.types m.mmio m.ext m.limit c s = some y)
    (rest : Correct m cs y x) : Correct m (c::cs) s x :=
  ⟨WP.step run go rest.1,Nat.le_trans rest.2 (Nat.pred_le _)⟩

theorem stop (run : s.status = .running)
    (go : transition m.prog m.types m.mmio m.ext m.limit c s = none) :
    Correct m (c::cs) s (failed s) := by
  refine ⟨?_,Nat.zero_le _⟩
  unfold WP Machine.run
  rw [runRaw,run,stepRaw,run,go]
  rfl

theorem yieldStep (run : s.status = .running)
    (go : transition m.prog m.types m.mmio m.ext m.limit c s = transfer m s e) :
    Correct m (c::cs) s (match transfer m s e with
      | none => failed s
      | some y => ⟨y,cs⟩) := by
  cases h : transfer m s e with
  | none => exact stop run (go.trans h)
  | some y => exact ⟨WP.step run (go.trans h) rfl,Nat.le_refl _⟩

end LiftEnv

private def ArmsSound (m : Machine) (es : List Expr) :=
  ∀ (s y : RawState) (cs : Fuel) (i : Nat),
    match listGet es i with
    | none => liftArms m s es i ⟨y,cs⟩ = failed s
    | some e => LiftEnv.Correct m cs {y with expr := e} (liftArms m s es i ⟨y,cs⟩)

private theorem jumpExpr {s y : RawState} {dest : List VReg × Expr}
    (h : jump s dest rs = some y) : y.expr = dest.2 := by
  unfold jump at h
  obtain ⟨_,_,h⟩ := option_bind_some h
  unfold RawMachine.bind at h
  obtain ⟨_,_,h⟩ := option_bind_some h
  cases h
  rfl

/-- Structural simulation up to the next dynamic transfer. The forest
motive tracks the selected arm without a second evaluation of its test. -/
theorem liftExpr_sound (m : Machine) (e : Expr) :
    ∀ (s : RawState) (cs : Fuel), s.expr = e →
      LiftEnv.Correct m cs s (liftExpr m e ⟨s,cs⟩) := by
  induction e using Expr.rec (motive_2 := ArmsSound m)
  case nil => intro s y cs i; rfl
  case cons e es ih tail =>
    intro s y cs i
    cases i with
    | zero => exact ih _ _ rfl
    | succ i => exact tail s y cs i
  all_goals
    intro s cs pc
    cases cs
    · exact ⟨rfl,Nat.le_refl _⟩
    rename_i c cs
    all_goals
      rw [liftExpr.eq_def]
      dsimp only
      cases run : s.status <;> try (solve | refine ⟨?_,Nat.zero_le _⟩; unfold WP Machine.run; rw [runRaw,run]; rfl)
      cases ty : m.types.get s.funcId
      ·
        apply LiftEnv.stop run
        rw [transition,ty]; rfl
      rename_i t
      all_goals
        dsimp only
        try rw [← run]
        try
          have h := @LiftEnv.yieldStep m s c cs s.expr run
          rw [pc] at h
          apply h
          rw [transition,ty,pc]
          first | rfl | rw [transfer,pc]; rfl
  case step i next ih =>
    cases h : liftInstr m t c s i with
    | none =>
      apply LiftEnv.stop run
      rw [transition,ty,pc]
      dsimp only [Option.bind_eq_bind,Option.bind_some]
      cases i <;> dsimp only [liftInstr] at h ⊢ <;> rw [h] <;> rfl
    | some y =>
      refine LiftEnv.advance run ?_ (ih {y with expr := next} cs rfl)
      rw [transition,ty,pc]
      dsimp only [Option.bind_eq_bind,Option.bind_some]
      cases i <;> dsimp only [liftInstr] at h ⊢ <;> rw [h] <;> rfl
  case jp j vs caps q body next _ ih =>
    have rest := ih {s with joins := s.joins.insert j (vs.map Prod.fst,body),
                            joinLoops := s.joinLoops.insert j s.loopTarget, expr := next} cs rfl
    exact ⟨WP.jp run ty pc rest.1,Nat.le_trans rest.2 (Nat.pred_le _)⟩
  case loop rs caps wit vs outs q body ih =>
    cases h : jump {s with loopTarget := some (vs.map Prod.fst,body)} (vs.map Prod.fst,body) rs with
    | none =>
      apply LiftEnv.stop run
      rw [transition,ty,pc]
      exact h
    | some y =>
      have rest := ih y cs (jumpExpr h)
      exact ⟨WP.loop run ty pc h rest.1,Nat.le_trans rest.2 (Nat.pred_le _)⟩
  case branch test arms ih =>
    cases h : narrow m.prog t c s test with
    | none =>
      apply LiftEnv.stop run
      rw [transition,ty,pc]
      simp only [Option.bind_eq_bind,Option.bind_some,h,Option.bind_none]
    | some pair =>
      obtain ⟨i,y⟩ := pair
      have rest := ih s y cs i
      cases arm : listGet arms i with
      | none =>
        rw [arm] at rest
        dsimp only at rest ⊢
        rw [rest]
        apply LiftEnv.stop run
        rw [transition,ty,pc]
        dsimp only [Option.bind_eq_bind,Option.bind_some]
        rw [h,Option.bind_some,arm]; rfl
      | some next =>
        rw [arm] at rest
        dsimp only at rest
        exact ⟨WP.branch run ty pc h arm rest.1,Nat.le_trans rest.2 (Nat.pred_le _)⟩

/-- The extra natural is a structural bound on the number of transfers.
Only the schedule controls observable execution. -/
def iterateLift (m : Machine) : Nat → LiftEnv → RawState
  | 0, x => x.state
  | _+1, ⟨s,[]⟩ => s
  | n+1, ⟨s,c::cs⟩ => iterateLift m n (liftExpr m s.expr ⟨s,c::cs⟩)

theorem iterateLift_sound (m : Machine) (n : Nat) (x : LiftEnv)
    (bound : x.fuel.length ≤ n) : x.finish m = iterateLift m n x := by
  induction n generalizing x with
  | zero =>
    rcases x with ⟨s,_|⟨c,cs⟩⟩
    · rfl
    · exact False.elim (Nat.not_succ_le_zero _ bound)
  | succ n ih =>
    rcases x with ⟨s,_|⟨c,cs⟩⟩
    · rfl
    · have h := liftExpr_sound m s.expr s (c::cs) rfl
      exact Eq.trans h.1 (ih _ (Nat.le_trans h.2 (Nat.le_of_succ_le_succ bound)))

/-- Apply the model to the entry store, including the Cartesian arguments
and any initial linear heap. -/
def liftFunc (m : Machine) (f : Func) (cs : Fuel) (s : RawState) : RawState :=
  iterateLift m cs.length ⟨{s with funcId := f.id, expr := f.body},cs⟩

theorem liftFunc_sound (m : Machine) (f : Func) (cs : Fuel) (s : RawState)
    (id : s.funcId = f.id) (pc : s.expr = f.body) :
    WP m cs s (fun u => u = liftFunc m f cs s) := by
  unfold liftFunc
  rw [← id,← pc]
  exact iterateLift_sound m cs.length ⟨s,cs⟩ (Nat.le_refl _)

/-- A verified program exports a model together with its characteristic
formula for arbitrary postconditions, including heap and trace assertions. -/
structure CertifiedFunc (m : Machine) (f : Func) where
  verified : verifyProg m.prog = .ok ()
  solo : Solo.Program m.prog
  built : RawProgTypes.build m.prog = some m.types
  member : m.prog.lookupFunc? f.id = some f
  model : Fuel → RawState → RawState
  refines : ∀ cs s, s.funcId = f.id → s.expr = f.body → ∀ Q,
    WP m cs s Q ↔ Q (model cs s)

def certifyFunc (m : Machine) (f : Func)
    (verified : verifyProg m.prog = .ok ()) (solo : Solo.Program m.prog)
    (built : RawProgTypes.build m.prog = some m.types)
    (member : m.prog.lookupFunc? f.id = some f) : CertifiedFunc m f :=
  ⟨verified,solo,built,member,liftFunc m f,by
    intro cs s id pc Q
    have eq : m.run cs s = liftFunc m f cs s := liftFunc_sound m f cs s id pc
    unfold WP
    rw [eq]⟩

end LambekProof
