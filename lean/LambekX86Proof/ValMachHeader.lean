import LambekX86Proof.ValMachCurrentJump
import LambekX86Proof.ValMachJump
import LambekX86Proof.ValMachRefine

/-! A retained loop carries its lexical entry context and the outer
register interpretation. No dynamic allocation or caller is saved here. -/
namespace LambekX86Proof.ValMach
open LambekSpec LambekBackend
open LambekBackend.ValMach (Ctx ports checkExpr)

variable {x y : Verify.Ctx} {c t : Ctx} {r old out : RawState} {s m : MSSAState}
  {p : Prog} {types : RawProgTypes} {a : MSSAMachine} {ps : ValPorts}
  {env : Verify.Env} {f : Func} {plan : CertLivePlan} {lp : Labels}

theorem loopSame (c : Ctx) (ps : ValPorts) : SameSite c.child (loopCtx c ps) := by
  unfold loopCtx Ctx.child Ctx.bind
  dsimp only
  split <;> exact ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem Parameters.keep {xs rs}
    (params : Parameters c x ps y) (bound : RawMachine.bindVals r.regs (ps.map Prod.fst) xs = some rs)
    (raw : out.regs = rs) (heap : Extends r.heap out.heap) : Captures x c r y (loopCtx c ps) out := by
  have before {xs : List VReg} {rs ts : RegEnv} {vs} (j)
      (notIn : j ∉ xs) (run : RawMachine.bindVals rs xs vs = some ts) :
      ts.find? j = rs.find? j := by
    induction xs generalizing rs vs with
    | nil => cases vs <;> cases run; rfl
    | cons i xs ih =>
      cases vs with
      | nil => contradiction
      | cons a vs =>
        simp only [List.mem_cons,not_or] at notIn
        rw [ih (rs := rs.insert i a) (vs := vs) notIn.2 run,SortedMap.find?_insert_ne _ _ notIn.1]
  have ok := params.bounds
  have keep : ∀ i, i < x.vs.size → out.regs.find? i = r.regs.find? i := by
    intro i lt
    rw [raw]
    exact before i (fun mem => Nat.not_lt_of_ge (ok.2 i mem) lt) bound
  unfold loopCtx
  rcases child (c.bind ((ports ps).map Prod.fst)) 0 with same|same <;> rw [same] <;>
    exact ⟨rfl,ok.1,keep,heap,readyBind c _⟩

structure Header where
  outer : Verify.Ctx
  ctx : Ctx
  raw : RawState
  mach : MSSAState
  params : ValPorts
  entry : Verify.Ctx
  target : Verify.Ports
  body : Expr
  code : MSSAExpr
  path : BranchPath
  labels : Labels
  retained : Bool
  start : LambekBackend.ValMach.Cursor

def Header.rawTarget (l : Header) : JoinTarget := (l.params.map Prod.fst,l.body)
def Header.machTarget (l : Header) : MSSATarget := ((ports l.params).map Prod.fst,l.code)
def Header.beginCtx (l : Header) := if l.retained then loopCtx l.ctx l.params else
  (l.ctx.bind ((ports l.params).map Prod.fst)).child

structure Header.Valid (p : Prog) (types : RawProgTypes) (plan : CertLivePlan)
    (env : Verify.Env) (f : Func) (l : Header) : Prop where
  ports : l.target.vs = l.params.map Prod.snd
  binding : l.entry.loop = if l.retained then some l.target else l.outer.loop
  joins : l.entry.joins = l.outer.joins
  saved : Bank l.outer l.ctx l.raw l.mach.toMSSACore f.numVals l.start.tmp
  ready : ReadyRoots l.ctx
  range : RawRange l.raw f.numVals
  params : Parameters l.ctx l.outer l.params l.entry
  empty : l.ctx.pending = .nil ∧ l.ctx.effects = [] ∧ l.ctx.epoch = 0
  scalar : ScalarTree l.body
  trace : Traced env f l.beginCtx l.entry l.body
  checked : ∃ v, checkExpr l.beginCtx l.start l.body l.code = some v
  valid : ∃ y, Verify.verifyExpr env f l.entry l.body = some y ∧ y.vs.size ≤ f.numVals
  fid : l.beginCtx.fid = l.raw.funcId
  sites : l.beginCtx.plan = plan.filter (·.1 == l.beginCtx.fid)
  path : l.beginCtx.plan ≠ [] → l.beginCtx.path.reverse = l.path
  lookup : ∃ g, p.lookupFunc? l.raw.funcId = some g ∧ LambekProof.subtree l.path g.body = some l.body
  ft : types.get l.raw.funcId = some l.beginCtx.ft
  image : l.beginCtx.p = p

structure Held (l : Header) (x : Verify.Ctx) (c : Ctx) (r : RawState) (s : MSSAState) : Prop where
  cap : Captures l.outer l.ctx l.raw x c r
  pres : Retains l.ctx l.mach s
  fid : r.funcId = l.raw.funcId
  raw : r.loopTarget = some l.rawTarget
  mach : s.loopTarget = some l.machTarget
  bind : x.loop = some l.target
  roots : c.loopFrames = some l.ctx.frames


structure Includes (x : Verify.Ctx) (r : RawState) (s : MSSAState) (lp : Labels)
    (y : Verify.Ctx) (out : RawState) (m : MSSAState) (after : Labels) : Prop where
  agree : ∀ j t, x.joins.get j = some t → y.joins.get j = some t ∧
    out.joins.find? j = r.joins.find? j ∧ out.joinLoops.find? j = r.joinLoops.find? j ∧
    m.joins.find? j = s.joins.find? j ∧ after.joins.find? j = lp.joins.find? j

theorem Includes.refl (x r s lp) : Includes x r s lp x r s lp :=
  ⟨fun _ _ h => ⟨h,rfl,rfl,rfl,rfl⟩⟩

theorem Includes.trans {z : Verify.Ctx} {endR : RawState} {endM : MSSAState} {mid last : Labels}
    (a : Includes x r s lp y out m mid) (b : Includes y out m mid z endR endM last) :
    Includes x r s lp z endR endM last := by
  constructor
  intro j t get
  obtain ⟨hit,r₁,l₁,m₁,p₁⟩ := a.agree _ _ get
  obtain ⟨eq,r₂,l₂,m₂,p₂⟩ := b.agree _ _ hit
  exact ⟨eq,r₂.trans r₁,l₂.trans l₁,m₂.trans m₁,p₂.trans p₁⟩

structure ReachableHeader (l : Header) (x : Verify.Ctx) (c : Ctx)
    (r : RawState) (s : MSSAState) (lp : Labels) : Prop where
  cap : Captures l.outer l.ctx l.raw x c r
  pres : Retains l.ctx l.mach s
  fid : r.funcId = l.raw.funcId
  outer : Includes l.outer l.raw l.mach l.labels x r s lp

structure Installed (l : Header) (j : JoinId) (x : Verify.Ctx) (c : Ctx)
    (r : RawState) (s : MSSAState) (lp : Labels) : Prop extends ReachableHeader l x c r s lp where
  raw : r.joins.find? j = some l.rawTarget
  restore : r.joinLoops.find? j = some l.raw.loopTarget
  machine : s.joins.find? j = some (l.machTarget,l.mach.loopTarget)
  path : lp.joins.find? j = some (l.path,l.labels.loop)
  roots : c.joinFrames.get j = some l.ctx.frames

def LoopOK (p : Prog) (types : RawProgTypes) (plan : CertLivePlan) (env : Verify.Env)
    (f : Func) (x : Verify.Ctx) (c : Ctx) (r : RawState) (s : MSSAState) (lp : Labels)
    (prev : Header → Prop) :=
  x.loop = none ∨ c.loopFrames = none ∨
    ∃ l : Header, Header.Valid p types plan env f l ∧ l.retained = true ∧
      lp.loop = some l.path ∧ Held l x c r s ∧ Includes l.outer l.raw l.mach l.labels x r s lp ∧ prev l

def JoinOK (p : Prog) (types : RawProgTypes) (plan : CertLivePlan) (env : Verify.Env)
    (f : Func) (x : Verify.Ctx) (c : Ctx) (r : RawState) (s : MSSAState) (lp : Labels)
    (prev : Header → Prop) :=
  ∀ j t, x.joins.get j = some t →
    ∃ l : Header, Header.Valid p types plan env f l ∧ l.retained = false ∧ t = l.target ∧
      Installed l j x c r s lp ∧ prev l

inductive Back (p : Prog) (types : RawProgTypes) (plan : CertLivePlan) (env : Verify.Env)
    (f : Func) : Verify.Ctx → Ctx → RawState → MSSAState → Labels → Prop where
  | mk {x : Verify.Ctx} {c : Ctx} {r : RawState} {s : MSSAState} {lp : Labels} (prev : Header → Prop)
    (ok : ∀ l, prev l → Back p types plan env f l.outer l.ctx l.raw l.mach l.labels)
    (loop : LoopOK p types plan env f x c r s lp prev)
    (joins : JoinOK p types plan env f x c r s lp prev) :
    Back p types plan env f x c r s lp

def Saved (p : Prog) (types : RawProgTypes) (plan : CertLivePlan) (env : Verify.Env)
    (f : Func) (l : Header) := Back p types plan env f l.outer l.ctx l.raw l.mach l.labels

theorem Back.parts (h : Back p types plan env f x c r s lp) :
    LoopOK p types plan env f x c r s lp (Saved p types plan env f) ∧
    JoinOK p types plan env f x c r s lp (Saved p types plan env f) := by
  obtain ⟨_,ok,loop,js⟩ := h
  constructor
  · rcases loop with none|gone|⟨l,h,b,path,held,inc,prev⟩
    · exact .inl none
    · exact .inr (.inl gone)
    exact .inr (.inr ⟨l,h,b,path,held,inc,ok l prev⟩)
  intro j t get
  obtain ⟨l,h,b,eq,held,prev⟩ := js _ _ get
  exact ⟨l,h,b,eq,held,ok l prev⟩

theorem Back.pack (loop : LoopOK p types plan env f x c r s lp (Saved p types plan env f))
    (joins : JoinOK p types plan env f x c r s lp (Saved p types plan env f)) :
    Back p types plan env f x c r s lp := .mk _ (fun _ h => h) loop joins

variable {after : Labels} {prev : Header → Prop}

theorem LoopOK.extend (h : LoopOK p types plan env f x c r s lp prev)
    (cap : Captures x c r y t out) (pres : Retains c s m) (fid : out.funcId = r.funcId)
    (inc : Includes x r s lp y out m after) (cursor : after.loop = lp.loop)
    (raw : out.loopTarget = r.loopTarget) (mach : m.loopTarget = s.loopTarget)
    (loop : y.loop = x.loop) (tag : t.loopFrames = c.loopFrames) :
    LoopOK p types plan env f y t out m after prev := by
  rcases h with none|gone|⟨l,ok,b,path,held,sub,save⟩
  · exact .inl (loop.trans none)
  · exact .inr (.inl (tag.trans gone))
  exact .inr (.inr ⟨l,ok,b,cursor.trans path,⟨held.cap.trans cap,held.pres.trans pres held.cap.ready,fid.trans held.fid,
    raw.trans held.raw,mach.trans held.mach,loop.trans held.bind,tag.trans held.roots⟩,sub.trans inc,save⟩)

theorem Installed.extend {l j} (h : Installed l j x c r s lp) {target}
    (get : x.joins.get j = some target) (cap : Captures x c r y t out) (pres : Retains c s m)
    (fid : out.funcId = r.funcId) (inc : Includes x r s lp y out m after)
    (sites : t.joinFrames.get j = c.joinFrames.get j) :
    Installed l j y t out m after := by
  obtain ⟨_,one,two,three,four⟩ := inc.agree _ _ get
  exact ⟨⟨h.cap.trans cap,h.pres.trans pres h.cap.ready,fid.trans h.fid,h.outer.trans inc⟩,one.trans h.raw,two.trans h.restore,
    three.trans h.machine,four.trans h.path,sites.trans h.roots⟩

theorem JoinOK.extend (h : JoinOK p types plan env f x c r s lp prev)
    (cap : Captures x c r y t out) (pres : Retains c s m) (fid : out.funcId = r.funcId)
    (inc : Includes x r s lp y out m after) (equal : y.joins = x.joins)
    (sites : t.joinFrames = c.joinFrames) :
    JoinOK p types plan env f y t out m after prev := by
  intro j target get
  rw [equal] at get
  obtain ⟨l,ok,b,eq,held,save⟩ := h _ _ get
  exact ⟨l,ok,b,eq,held.extend get cap pres fid inc (by rw [sites]),save⟩

theorem Back.next (h : Back p types plan env f x c r s lp)
    (flow : Flow env f x c r s y t out m) (pres : Retains c s m) : Back p types plan env f y t out m lp := by
  have eq : y.joins = x.joins := congrArg Prod.snd flow.loop
  have inc : Includes x r s lp y out m lp := by
    constructor
    intro j target get
    rw [eq,flow.joins,flow.restore,flow.saved]
    exact ⟨get,rfl,rfl,rfl,rfl⟩
  exact .pack (h.parts.1.extend flow.captures pres flow.fid inc rfl flow.raw flow.mach
    (congrArg Prod.fst flow.loop) (congrArg Prod.fst flow.tag))
    (h.parts.2.extend flow.captures pres flow.fid inc eq (congrArg Prod.snd flow.tag))

/-- A suspended continuation is a lexical header with a return address.
The result types may change nominally through a tail call. Their physical
port layout is invariant. -/
def Header.returnPc (l : Header) : LambekProof.Cursor := ⟨l.path,l.labels.loop,l.labels.joins⟩

def Header.rawFrame (l : Header) : RawFrame :=
  ⟨l.raw.funcId,l.raw.regs,l.raw.joins,l.raw.joinLoops,l.raw.loopTarget,l.raw.hwStack,
   l.params.map Prod.fst,l.body⟩

def Header.machineFrame (l : Header) : MSSAFrame :=
  ⟨l.mach.funcId,l.mach.regs,l.mach.joins,l.mach.loopTarget,l.mach.stackSlots,
    (ports l.params).map Prod.fst,l.code⟩

def layout (ts : List Verify.V) := ts.map ValTy.isZeroSlot

inductive Chain (p : Prog) (types : RawProgTypes) (plan : CertLivePlan) (env : Verify.Env) :
    List Bool → RawHeap → List RawFrame → List MSSAFrame → List LambekProof.Cursor → Prop where
  | nil {ts heap} : Chain p types plan env ts heap [] [] []
  | push {ts heap g} (l : Header) (typed : l.retained = false)
      (body : Header.Valid p types plan env g l)
      (back : Back p types plan env g l.outer l.ctx l.raw l.mach l.labels)
      (slots : layout (l.params.map Prod.snd) = ts)
      (storage : Storage l.ctx.frames.size l.raw l.mach.toMSSACore)
      (memory : Extends l.raw.heap heap)
      (rest : Chain p types plan env (layout g.retVals) l.raw.heap l.raw.callStack
        l.mach.callStack l.labels.callers) :
      Chain p types plan env ts heap (l.rawFrame :: l.raw.callStack)
        (l.machineFrame :: l.mach.callStack) (l.returnPc :: l.labels.callers)

def Stack (p : Prog) (types : RawProgTypes) (plan : CertLivePlan) (env : Verify.Env)
    (f : Func) (r : RawState) (s : MSSAState) (lp : Labels) :=
  Chain p types plan env (layout f.retVals) r.heap r.callStack s.callStack lp.callers

theorem Stack.change {g : Func} {lp' : Labels}
    (h : Stack p types plan env f r s lp) (heap : Extends r.heap out.heap)
    (raw : out.callStack = r.callStack) (target : m.callStack = s.callStack)
    (pc : lp'.callers = lp.callers) (ret : layout g.retVals = layout f.retVals) :
    Stack p types plan env g out m lp' := by
  unfold Stack at *
  rw [raw,target,pc,ret]
  generalize layout f.retVals = ts at *
  generalize r.callStack = rs at *
  generalize s.callStack = ms at *
  generalize lp.callers = pcs at *
  cases h with
  | nil => exact .nil
  | push l keep body back slots st memory rest =>
    exact .push l keep body back slots st (memory.trans heap) rest

theorem Stack.next (h : Stack p types plan env f r s lp)
    (flow : Flow env f x c r s y t out m) : Stack p types plan env f out m lp :=
  h.change flow.captures.heap flow.calls.1 flow.calls.2 rfl rfl

def Active (p : Prog) (types : RawProgTypes) (a : MSSAMachine) (plan : CertLivePlan)
    (env : Verify.Env) (f : Func) (r : RawState) (s : MSSAState) :=
  ∃ x c lp, ∃ u : LambekBackend.ValMach.Cursor, Current p types a r s c x f.numVals u.tmp ∧ r.ioLog = s.ioLog ∧
    Located p types a.stackLimit plan r c lp ∧ Stack p types plan env f r s lp ∧
    Back p types plan env f x c r s lp ∧
    Traced env f c x r.expr ∧ ScalarTree r.expr ∧
    (∃ y, Verify.verifyExpr env f x r.expr = some y ∧ y.vs.size ≤ f.numVals) ∧
    (∃ z, checkExpr c u r.expr s.expr = some z)

end LambekX86Proof.ValMach
