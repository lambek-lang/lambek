import LambekX86Proof.ValMachSingle
import LambekX86Proof.ValMachCurrentStep
import LambekX86Proof.ValMachIdentity
import LambekX86Proof.ValMachSlot

/-! Replay of capability-only edits, witness construction and casts. -/
namespace LambekX86Proof.ValMach
open LambekSpec LambekBackend
open LambekBackend.ValMach (Ctx Cursor checkExpr)

variable {x y z : Verify.Ctx} {r out : RawState} {s : MSSAState} {c t : Ctx} {e : Expr}
  {p : Prog} {types : RawProgTypes} {a : MSSAMachine} {op : GhostOp}
  {env : Verify.Env} {f : Func} {u w : Cursor} {k : GhostKind}

def GhostKind.ctx (c : Ctx) : GhostKind → Ctx
  | .copy i d => if c.runtime d then c.add (.movReg (c.reg i) d) else c
  | _ => c

theorem ghostCheck (chk : c.step u (.ghost op) = some (t,w)) :
    t = (kind op).ctx c ∧ w = u := by
  cases op <;> cases chk <;> exact ⟨rfl,rfl⟩

def GhostKind.eval (r out : RawState) : GhostKind → Prop
  | .silent => out = r
  | .proof d => out = RawMachine.put r d .zeroSlot
  | .copy i d => ∃ a, r.regs.find? i = some a ∧ out = RawMachine.put r d a

theorem ghostEval (go : RawMachine.ghost r op = some out) :
    (kind op).eval r out := by
  cases op <;> rw [RawMachine.ghost.eq_def] at go
  case castPosVal | castMem | uncastMem =>
    obtain ⟨_,get,go⟩ := option_bind_some go
    cases go
    exact ⟨_,get,rfl⟩
  case deposit =>
    obtain ⟨⟨_,_⟩,ptr,go⟩ := option_bind_some go
    obtain ⟨b,get,eq⟩ := option_bind_some ptr
    cases b <;> try contradiction
    cases eq
    cases go
    exact ⟨_,get,rfl⟩
  all_goals cases go <;> rfl

theorem ghostCtx (c : Ctx) (k : GhostKind) :
    SameSite c (k.ctx c) ∧ (k.ctx c).ready = c.ready ∧ marks (k.ctx c) = marks c := by
  cases k <;> try exact ⟨⟨rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl⟩
  simp only [GhostKind.ctx]
  split
  · exact ⟨sameAdd ..,(stable ..).2.2.1,addTag ..⟩
  exact ⟨⟨rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl⟩

theorem ghostMeta (ev : k.eval r out) :
    out.funcId = r.funcId ∧ out.ioLog = r.ioLog ∧ out.loopTarget = r.loopTarget ∧
    out.joins = r.joins ∧ out.joinLoops = r.joinLoops ∧ out.callStack = r.callStack := by
  cases k with
  | silent | proof => rw [GhostKind.eval] at ev; subst out; exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
  | copy => obtain ⟨_,_,rfl⟩ := ev; exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem ghostCapture (ev : k.eval r out) (ok : GhostOK x y k) (c : Ctx) (e : Expr) :
    Captures x c r y (k.ctx c).child {out with expr := e} := by
  have ft : (k.ctx c).child.ft = c.ft := by
    rcases child (k.ctx c) 0 with same|same <;> rw [same] <;> exact (ghostCtx c k).1.ft
  have ready : (k.ctx c).child.ready = c.ready := by
    rcases child (k.ctx c) 0 with same|same <;> rw [same] <;> exact (ghostCtx c k).2.1
  have le := ok.grows.1
  cases k with
  | silent =>
    rw [GhostKind.eval] at ev
    subst out
    exact ⟨ft,le,fun _ _ => rfl,.refl _,by rw [ready]; exact fun _ h => h⟩
  | proof =>
    rw [GhostKind.eval] at ev
    subst out
    obtain ⟨_,defn,_⟩ := ok
    exact Captures.install ft defn.fresh (by rw [defn.size]; exact Nat.lt_succ_self _) rfl (.refl _) ready
  | copy =>
    obtain ⟨_,_,rfl⟩ := ev
    obtain ⟨_,_,_,defn,_⟩ := ok
    exact Captures.install ft defn.fresh (by rw [defn.size]; exact Nat.lt_succ_self _) rfl (.refl _) ready

variable {low : Nat}

theorem Batch.hidden {d val w} (fresh : d = x.vs.size) (le : d < y.vs.size)
    (bits : mssaBits r.heap val = some w) : Batch x c r y c (RawMachine.put r d val) := by
  refine ⟨⟨rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl,.install rfl fresh le rfl (.refl _) rfl,rfl,
    fun lim old => old.put (Nat.lt_of_lt_of_le le lim),?_⟩
  intro a s low high lim h
  obtain ⟨_,hb⟩ := h.words
  have nz : val ≠ .zeroSlot := by intro eq; rw [eq] at bits; cases bits
  have grow : x.vs.size ≤ y.vs.size := by rw [← fresh]; exact Nat.le_of_lt le
  have before := h.bound.new (i := d) (by rw [fresh]; exact Nat.le_refl _)
  refine ⟨h.aliases.install h.bound fresh (a := val) rfl rfl (fun _ _ => rfl)
    (.inl before) (fun eq => False.elim (nz eq)),h.bound.change rfl grow,hb.put bits d,h.routed.put (Nat.le_of_eq fresh.symm) le,lim,h.supply.room,?_⟩
  intro v hv
  obtain ⟨w,fill,real⟩ := h.supply.realize v (Scoped.put (r := r) (val := val) fresh le hv).1
  exact ⟨w,fill,real.tracked.replace rfl rfl rfl (.refl _),real.equations,real.available⟩

theorem Current.ghostBody {u : Cursor} (lim : y.vs.size ≤ low) (h : Current p types a r s c x low u.tmp)
    (trace : Traced env f c x r.expr) (childTrace : Traced env f c y e)
    (ok : GhostOK x y k) (ev : k.eval r out)
    (safe : Safe p types {out with expr := e}) :
    Current p types a {out with expr := e} s (k.ctx c).child y low u.tmp := by
  have grow := ok.grows.1
  cases k with
  | silent =>
    rw [GhostKind.eval] at ev
    subst out
    exact ((Batch.grow r c grow).current h (e := e) lim safe).descend 0
  | proof d =>
    rw [GhostKind.eval] at ev
    subst out
    obtain ⟨_,defn,zero⟩ := ok
    have rt : c.runtime d = false := by simp [Ctx.runtime,childTrace.values defn.get,zero]
    exact ((Batch.proof (y := y) (Nat.le_of_eq defn.fresh.symm) (by rw [defn.size]; exact Nat.lt_succ_self _) rt).current h (e := e) lim safe).descend _
  | copy i d =>
    obtain ⟨src,ty,get,defn,slot⟩ := ok
    obtain ⟨val,read,rfl⟩ := ev
    have same : c.runtime d = c.runtime i := by
      simp only [Ctx.runtime,trace.values get,childTrace.values defn.get,Option.any_some,slot]
    have lt : d < y.vs.size := by rw [defn.size]; exact Nat.lt_succ_self _
    obtain ⟨_,words⟩ := h.words
    apply Current.descend
    rw [GhostKind.ctx]
    rcases words i val read with bits|rfl
    · split
      · apply h.slotWith defn.fresh lt lim bits safe (.copy read (valBound get))
        intro v hv eq
        exact (Arithmetic.mov (eq.trans (hv.bits h.aliases h.bound read bits (valBound get)).symm)).localOp
      exact (Batch.hidden defn.fresh lt bits).current h (e := e) lim safe
    have rt := same.trans (h.aliases.proof i read)
    rw [rt]
    exact (Batch.proof (Nat.le_of_eq defn.fresh.symm) lt rt).current h (e := e) lim safe

theorem Current.ghost (h : Current p types a r s c x low u.tmp) (closed : p.hasExtern = false)
    (bound : z.vs.size ≤ low) (grows : Grows env f e)
    (trace : Traced env f c x r.expr) (pc : r.expr = .step (.ghost op) e)
    (valid : Verify.verifyExpr env f x r.expr = some z)
    (chk : checkExpr c u r.expr s.expr = some w) :
    ∃ r' c' x', r'.expr = e ∧ Current p types a r' s c' x' low u.tmp ∧
      Advance (source p types a.stackLimit) r r' {} ∧ r'.ioLog.length ≤ r.ioLog.length + 1 ∧
      Verify.verifyExpr env f x' r'.expr = some z ∧
      checkExpr c' u r'.expr s.expr = some w ∧
      Flow env f x c r s x' c' r' s ∧
      ∀ plan lp, Located p types a.stackLimit plan r c lp → Located p types a.stackLimit plan r' c' lp := by
  obtain ⟨_,step,safe⟩ := h.safe.step closed h.raw a.stackLimit (c := {})
    (by unfold Placement; rw [pc]; trivial)
  have go := step
  rw [RawMachine.transition,pc,h.table] at go
  simp only [Option.bind_eq_bind,Option.bind_some] at go
  obtain ⟨out,run,res⟩ := option_bind_some go
  cases res
  have ev := ghostEval run
  obtain ⟨fid,io,raw,js,restore,frames⟩ := ghostMeta ev
  rw [pc,Verify.verifyExpr] at valid
  obtain ⟨x',act,tail⟩ := option_bind_some valid
  have ok : GhostOK x x' (kind op) := ghostOK act
  rw [pc,checkExpr] at chk
  case x_1 => intros; rename_i impossible; cases impossible
  case x_2 => intros; rename_i impossible; cases impossible
  obtain ⟨⟨_,_⟩,select,checked⟩ := option_bind_some chk
  obtain ⟨rfl,rfl⟩ := ghostCheck select
  obtain ⟨site,_,tag⟩ := ghostCtx c (kind op)
  have adv : Advance (source p types a.stackLimit) r {out with expr := e} {} :=
    ⟨h.raw,step,h.mmio,by change r.ioLog <+: out.ioLog; rw [io]; exact List.prefix_refl _⟩
  have flow : Flow env f x c r s x' ((kind op).ctx c).child {out with expr := e} s :=
    .instr pc rfl frames act (ghostCapture ev ok c e) fid raw js restore ok.grows.2 ((childTag ..).trans tag)
  refine ⟨_,_,_,rfl,?_,adv,by change out.ioLog.length ≤ _; rw [io]; exact Nat.le_succ _,tail,checked,
    flow,fun _ _ loc => loc.step site adv pc fid rfl⟩
  obtain ⟨ft,eq,tr⟩ := flow.trace trace
  exact h.ghostBody (Nat.le_trans (grows tail) bound) trace ⟨ft,eq.trans flow.captures.ft,tr⟩ ok ev safe

end LambekX86Proof.ValMach
