import LambekX86Proof.ValMachLoop

/-! The two children of a join see different lexical scopes. Only the
continuation can jump to the newly declared target. -/
namespace LambekX86Proof.ValMach
open LambekSpec LambekBackend
open LambekBackend.ValMach (Ctx Cursor checkExpr atLoop ports)

variable {x y : Verify.Ctx} {c d : Ctx} {r root : RawState} {s : MSSAState}
  {p : Prog} {types : RawProgTypes} {a : MSSAMachine}
  {env : Verify.Env} {f : Func} {plan : CertLivePlan} {lp : Labels}
  {R : RawState → MSSAState → Prop} {u z : Cursor}
  {l : Header} {j : JoinId} {e : Expr} {b : MSSAExpr}

theorem joinTypes {ps ks q body}
    (pc : r.expr = .jp j ps ks q body e) (shape : ScalarTree body)
    (trace : Traced env f c x r.expr)
    (valid : Verify.verifyExpr env f x r.expr = some y) :
    ∃ (a b k : Verify.Ctx) (t : Verify.Ports), t.vs = ps.map Prod.snd ∧ targets a = targets x ∧
      Parameters c x ps a ∧ Traced env f c a body ∧ Verify.verifyExpr env f a body = some b ∧
      b.vs.size = k.vs.size ∧ x.joins.get j = none ∧ x.vs.size ≤ k.vs.size ∧ k.loop = x.loop ∧ k.joins = x.joins.put j t ∧
      Traced env f c k e ∧ Verify.verifyExpr env f k e = some y := by
  obtain ⟨ft,eq,tr⟩ := trace
  rw [pc] at tr
  obtain ⟨a,b,tc,tp,rfl,rfl,bind,_,child,run,_,cont⟩ := tr.jp_inv
  rw [pc,Verify.verifyExpr] at valid
  obtain ⟨_,empty,valid⟩ := option_bind_some valid
  obtain ⟨_,start,valid⟩ := option_bind_some valid
  rw [bind] at start
  cases start
  obtain ⟨_,go,valid⟩ := option_bind_some valid
  rw [run] at go
  cases go
  have next : Traced env f c a body := ⟨ft,eq,child⟩
  have size := Nat.le_trans (bindLoop bind).1 (shape.grows run)
  let target := Verify.ports ps ks q (if x.names.stackCells.isEmpty then [] else q.cells)
    (if x.stackPos.isEmpty then [] else q.pos)
  let k := b.unwind {x.toScope with joins := x.joins.put j target} x.undo
  have params := Parameters.of_bind bind next
  refine ⟨a,b,k,target,rfl,(bindLoop bind).2,params,next,run,by unfold k; rw [unwindSize],
    Option.isNone_iff_eq_none.mp (guarded empty),?_,rfl,rfl,⟨ft,eq,cont⟩,valid⟩
  unfold k
  rw [unwindSize]
  exact size

def Header.rawNext (l : Header) (j : JoinId) (e : Expr) :=
  {l.raw with
    joins := l.raw.joins.insert j l.rawTarget,
    joinLoops := l.raw.joinLoops.insert j l.raw.loopTarget, expr := e}

def Header.machNext (l : Header) (j : JoinId) (b : MSSAExpr) :=
  {l.mach with joins := l.mach.joins.insert j (l.machTarget,l.mach.loopTarget), expr := b}

def Header.labelsNext (l : Header) (j : JoinId) :=
  {l.labels with joins := l.labels.joins.insert j (l.path,l.labels.loop)}

def Header.ctxNext (l : Header) (j : JoinId) :=
  {l.ctx.child 1 with joinFrames := l.ctx.joinFrames.put j l.ctx.frames}

theorem Header.keep (l : Header) (j e) (le : l.outer.vs.size ≤ x.vs.size) :
    Captures l.outer l.ctx l.raw x (l.ctxNext j) (l.rawNext j e) := by
  unfold ctxNext
  rcases child l.ctx 1 with same|same <;> rw [same] <;> exact ⟨rfl,le,fun _ _ => rfl,.refl _,fun _ h => h⟩

theorem Header.extend (l : Header) (e b)
    (fresh : l.outer.joins.get j = none) (eq : x.joins = l.outer.joins.put j l.target) :
    Includes l.outer l.raw l.mach l.labels x (l.rawNext j e) (l.machNext j b) (l.labelsNext j) := by
  constructor
  intro i t get
  have ne : i ≠ j := by intro id; subst i; rw [fresh] at get; cases get
  rw [eq,Verify.Table.get_put_ne _ _ ne]
  simp only [rawNext,machNext,labelsNext,SortedMap.find?_insert_ne _ _ ne,get,and_self]

theorem Header.Valid.install (h : Header.Valid p types plan env f l) (isJoin : l.retained = false)
    (old : Back p types plan env f l.outer l.ctx l.raw l.mach l.labels)
    (fresh : l.outer.joins.get j = none) (le : l.outer.vs.size ≤ x.vs.size)
    (loop : x.loop = l.outer.loop) (eq : x.joins = l.outer.joins.put j l.target) :
    Back p types plan env f x (l.ctxNext j) (l.rawNext j e) (l.machNext j b) (l.labelsNext j) := by
  have sub := l.extend e b fresh eq
  have cap := l.keep j e le
  refine Back.pack (old.parts.1.extend cap (fun _ _ => rfl) rfl sub rfl rfl rfl loop (childLoop ..)) ?_
  intro i t get
  rw [eq] at get
  by_cases same : i = j
  · subst i
    rw [Verify.Table.get_put_same] at get
    cases get
    exact ⟨l,h,isJoin,rfl,⟨⟨cap,(fun _ _ => rfl),rfl,sub⟩,SortedMap.find?_insert_same ..,SortedMap.find?_insert_same ..,
      SortedMap.find?_insert_same ..,SortedMap.find?_insert_same ..,Verify.Table.get_put_same ..⟩,old⟩
  rw [Verify.Table.get_put_ne _ _ same] at get
  obtain ⟨z,ok,kind,ty,held,prev⟩ := old.parts.2 _ _ get
  exact ⟨z,ok,kind,ty,held.extend get cap (fun _ _ => rfl) rfl sub (Verify.Table.get_put_ne _ _ same),prev⟩

theorem Header.Valid.next (h : Header.Valid p types plan env f l)
    (now : Current p types a l.raw l.mach l.ctx l.outer f.numVals l.start.tmp)
    (stored : Storage l.ctx.frames.size l.raw l.mach.toMSSACore)
    (safe : Safe p types (l.rawNext j e)) (le : l.outer.vs.size ≤ x.vs.size)
    (io : l.raw.ioLog = l.mach.ioLog) :
    x.vs.size ≤ f.numVals → Current p types a (l.rawNext j e) (l.machNext j b) (l.ctxNext j) x f.numVals l.start.tmp := by
  intro lim
  have cap := l.keep j e le
  have table := now.table.trans (congrArg some cap.ft.symm)
  have st : (l.ctxNext j).aliases = l.ctx.aliases ∧ (l.ctxNext j).ready = l.ctx.ready ∧
      (l.ctxNext j).facts = l.ctx.facts ∧ (l.ctxNext j).pending = .nil ∧
      (l.ctxNext j).effects = [] ∧ (l.ctxNext j).epoch = 0 := by
    unfold ctxNext
    rcases child l.ctx 1 with same|same <;> rw [same] <;> exact ⟨rfl,rfl,rfl,h.empty⟩
  obtain ⟨al,ready,facts,empty,ops,epoch⟩ := st
  refine ⟨⟨now.aliases.change al cap.ft rfl,now.bound.change al le,now.words,
      .reset (now.routed.known.change le (fun _ _ => rfl) ready rfl) ⟨empty,ops,epoch⟩,lim,now.supply.room,?_⟩,safe,table,now.run,now.mmio,now.quiet,
    {now.stack with levels := (congrArg Array.size (childFrames l.ctx 1)).trans now.stack.levels},
    now.roots.extend (childFrames l.ctx 1) cap.ready,now.range,now.caps⟩
  intro v hv
  obtain ⟨w,fill,tr,fact,av⟩ := now.toLocal.bank.known v (hv.before le)
  have io' : (l.rawNext j e).ioLog = (l.machNext j b).ioLog := io
  have next : Storage l.ctx.frames.size (l.rawNext j e) (l.machNext j b).toMSSACore := {stored with}
  refine ⟨w,fill,tr.replace facts (childFrames l.ctx 1) rfl (.refl _),⟨(l.machNext j b).attempts,?_⟩,fun i hit => av i (ready ▸ hit)⟩
  rw [next.shadow io',finish,epoch]
  refine Block.empty ?_ rfl ⟨rfl,rfl⟩ empty ops epoch
  unfold ctxNext
  rcases child l.ctx 1 with same|same <;> rw [same] <;> exact {fact with}

end LambekX86Proof.ValMach
