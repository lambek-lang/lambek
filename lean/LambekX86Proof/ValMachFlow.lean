import LambekX86Proof.ValMachLocation

/-! The verifier context, machine readiness and lexical control bindings
preserved along an ordinary instruction or unstructured branch path. -/
namespace LambekX86Proof.ValMach
open LambekSpec LambekBackend
open LambekBackend.ValMach (Ctx)

structure Captures (x : Verify.Ctx) (c : Ctx) (r : RawState)
    (y : Verify.Ctx) (t : Ctx) (u : RawState) : Prop where
  ft : t.ft = c.ft
  grows : x.vs.size ≤ y.vs.size
  regs : ∀ i, i < x.vs.size → u.regs.find? i = r.regs.find? i
  heap : Extends r.heap u.heap
  ready : ∀ i, c.ready.get i = some () → t.ready.get i = some ()

variable {x y z : Verify.Ctx} {c t d : Ctx} {r u b : RawState} {s m : MSSAState}
  {p : Prog} {types : RawProgTypes} {a : MSSAMachine}

theorem Captures.refl (x c r) : Captures x c r x c r :=
  ⟨rfl,Nat.le_refl _,fun _ _ => rfl,.refl _,fun _ h => h⟩

theorem Captures.trans (first : Captures x c r y t u) (last : Captures y t u z d b) :
    Captures x c r z d b :=
  ⟨last.ft.trans first.ft,Nat.le_trans first.grows last.grows,
   fun i lt => (last.regs i (Nat.lt_of_lt_of_le lt first.grows)).trans (first.regs i lt),
   first.heap.trans last.heap,fun i found => last.ready i (first.ready i found)⟩

theorem Captures.install {j v} (ft : t.ft = c.ft)
    (fresh : j = x.vs.size) (le : j < y.vs.size)
    (put : u.regs = r.regs.insert j v) (heap : Extends r.heap u.heap) (ready : t.ready = c.ready) :
    Captures x c r y t u := by
  refine ⟨ft,by rw [← fresh]; exact Nat.le_of_lt le,?_,heap,by rw [ready]; exact fun _ h => h⟩
  intro i lt
  have ne : i ≠ j := by rw [fresh]; exact Nat.ne_of_lt lt
  rw [put,SortedMap.find?_insert_ne _ _ ne]

theorem readyBind (c : Ctx) (xs : List Nat) (i) (hit : c.ready.get i = some ()) :
    (c.bind xs).ready.get i = some () := by
  induction xs generalizing c with
  | nil => exact hit
  | cons j xs ih =>
    apply ih (c.bind [j])
    change (c.ready.put j ()).get i = some ()
    by_cases eq : i = j
    · subst i; exact Verify.Table.get_put_same ..
    rw [Verify.Table.get_put_ne _ _ eq,hit]

theorem Schedule.ready {W} {model : Model W} {v w body endW e}
    (sc : Schedule model v c w body t endW e) :
    ∀ i, c.ready.get i = some () → t.ready.get i = some () := by
  intro i hit
  induction sc with
  | stop => exact hit
  | step _ _ _ ih => exact ih (readyBind _ _ _ hit)

variable {env : Verify.Env} {f : Func}
def Traced (env : Verify.Env) (f : Func) (c : Ctx) (x : Verify.Ctx) (e : Expr) :=
  ∃ ft : FuncTypes, ft.toRaw = c.ft ∧ TypeReplay.CheckedExpr env f ft x e

theorem Traced.values {e} (h : Traced env f c x e) {j ty} (hit : x.val j = some ty) :
    c.ft.valTy j = some ty := by
  obtain ⟨ft,eq,checked⟩ := h
  rw [← eq,FuncTypes.toRaw_valTy]
  exact checked.agrees.values _ _ hit


def marks (c : Ctx) := (c.loopFrames, c.joinFrames)

structure Flow (env : Verify.Env) (f : Func)
    (x : Verify.Ctx) (c : Ctx) (r : RawState) (s : MSSAState)
    (y : Verify.Ctx) (t : Ctx) (u : RawState) (m : MSSAState) : Prop where
  captures : Captures x c r y t u
  fid : u.funcId = r.funcId
  raw : u.loopTarget = r.loopTarget
  mach : m.loopTarget = s.loopTarget
  joins : u.joins = r.joins
  restore : u.joinLoops = r.joinLoops
  saved : m.joins = s.joins
  loop : targets y = targets x
  tag : marks t = marks c
  calls : u.callStack = r.callStack ∧ m.callStack = s.callStack
  trace : Traced env f c x r.expr → Traced env f t y u.expr

theorem Flow.refl (env f x c r s) : Flow env f x c r s x c r s :=
  ⟨Captures.refl ..,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,⟨rfl,rfl⟩,id⟩

theorem Flow.trans {n : MSSAState} (first : Flow env f x c r s y t u m)
    (last : Flow env f y t u m z d b n) : Flow env f x c r s z d b n :=
  ⟨first.captures.trans last.captures,last.fid.trans first.fid,last.raw.trans first.raw,
   last.mach.trans first.mach,last.joins.trans first.joins,last.restore.trans first.restore,
   last.saved.trans first.saved,last.loop.trans first.loop,last.tag.trans first.tag,
   ⟨last.calls.1.trans first.calls.1,last.calls.2.trans first.calls.2⟩,fun h => last.trace (first.trace h)⟩

theorem Flow.instr {i e} (pc : r.expr = .step i e) (dest : u.expr = e)
    (frames : u.callStack = r.callStack) (act : Verify.step env x i = some y)
    (keep : Captures x c r y t u) (fid : u.funcId = r.funcId)
    (raw : u.loopTarget = r.loopTarget) (joins : u.joins = r.joins) (restore : u.joinLoops = r.joinLoops)
    (loop : targets y = targets x) (tag : marks t = marks c) :
    Flow env f x c r s y t u s := by
  refine ⟨keep,fid,raw,rfl,joins,restore,rfl,loop,tag,⟨frames,rfl⟩,?_⟩
  rintro ⟨ft,eq,h⟩
  rw [pc] at h
  obtain ⟨_,checked,_,trace⟩ := h.step_inv
  rw [act] at checked
  cases checked
  rw [dest]
  exact ⟨ft,eq.trans keep.ft.symm,trace⟩

theorem addTag (c : Ctx) (i : MSSAInstr) : marks (c.add i) = marks c := by
  unfold Ctx.add
  dsimp only
  generalize i.defs = ds
  match ds with
  | [] | _::_::_ => split <;> rfl
  | [_] => dsimp only; split <;> split <;> rfl

theorem childTag (c : Ctx) (k) : marks (c.child k) = marks c := by
  rcases child c k with same|same <;> rw [same] <;> rfl

theorem childLoop (c : Ctx) (k) : (c.child k).loopFrames = c.loopFrames :=
  congrArg Prod.fst (childTag c k)

theorem childJoins (c : Ctx) (k) : (c.child k).joinFrames = c.joinFrames :=
  congrArg Prod.snd (childTag c k)

theorem Schedule.tag {W} {model : Model W} {v w body endW e}
    (sc : Schedule model v c w body t endW e) : marks t = marks c := by
  induction sc with
  | stop => rfl
  | step _ _ _ ih => exact ih

theorem addFrames (c : Ctx) (i : MSSAInstr) : (c.add i).frames = c.frames := by
  unfold Ctx.add
  dsimp only
  generalize i.defs = ds
  match ds with
  | [] | _::_::_ => split <;> rfl
  | [_] => dsimp only; split <;> split <;> rfl

theorem childFrames (c : Ctx) (k) : (c.child k).frames = c.frames := by
  rcases child c k with same|same <;> rw [same] <;> rfl

theorem Schedule.frames {W} {model : Model W} {v w body endW e}
    (sc : Schedule model v c w body t endW e) : t.frames = c.frames := by
  induction sc with
  | stop => rfl
  | step _ _ _ ih => exact ih

theorem addChild (c : Ctx) (i : MSSAInstr) :
    (c.add i).child.ft = c.ft ∧ (c.add i).child.ready = c.ready := by
  obtain ⟨_,ft,ready,_⟩ := stable c i
  rcases child (c.add i) 0 with same|same <;> rw [same] <;> exact ⟨ft,ready⟩

end LambekX86Proof.ValMach
