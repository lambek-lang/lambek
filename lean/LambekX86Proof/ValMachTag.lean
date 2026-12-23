import LambekX86Proof.ValMachTagType
import LambekX86Proof.ValMachTagWrite

/-! Synchronize tag stores, including the empty discriminator and the
nonzero arm of a niche layout, whose tag is implicit. -/
namespace LambekX86Proof.ValMach
open LambekSpec LambekBackend
open LambekBackend.ValMach (Ctx Cursor checkExpr)

variable {p : Prog} {types : RawProgTypes} {r out : RawState} {s : MSSAState}
  {env : Verify.Env} {x y : Verify.Ctx} {c t : Ctx} {u z v : Cursor}
  {a : MSSAMachine} {f : Func} {e : Expr} {low : Nat}
  {tid tag ptr one cap dst : Nat}

theorem tagStep (img : c.p = p) (width : p.wordWidth = .w64)
    (live : ptr < x.vs.size) (wf : r.heap.wellFormed .w64 = true)
    (run : RawMachine.memory p c.ft a.stackLimit {} r (.putTag tid tag ptr one cap dst) = some out)
    (select : c.step u (.mem (.putTag tid tag ptr one cap dst)) = some (t,v)) :
    ∃ g, out = {r with heap := g} ∧ StableContext c t ∧ Extends r.heap g ∧
      (∀ {machine s low}, Local machine r s c x low u.tmp →
        Local machine {r with heap := g} s t x low v.tmp) := by
  rw [RawMachine.memory,width] at run
  obtain ⟨cl,get,run⟩ := option_bind_some run
  rw [Ctx.step,img,get] at select
  dsimp only [Option.bind_eq_bind,Option.bind_some] at select
  suffices (out = r ∧ t = c ∧ v = u) ∨ ∃ l o d, ∃ w : IntWidth, ∃ g,
      RawMachine.ptr r ptr = some (l,o) ∧
      r.heap.writeBytes l (o+d) (encodeBytesNat w.byteWidth tag) = some g ∧
      out = {r with heap := g} ∧ t = tagCtx c ptr d tag u.tmp w ∧ v.tmp = u.tmp+1 by
    rcases this with ⟨rfl,rfl,rfl⟩ | ⟨l,o,d,w,g,get,put,rfl,rfl,high⟩
    · exact ⟨_,rfl,⟨⟨rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl,rfl,rfl,fun h => h⟩,.refl _,fun h => h⟩
    obtain ⟨val,hit,eq⟩ := option_bind_some get
    cases val <;> cases eq
    refine ⟨_,rfl,(StableContext.add _ _ (by rintro _ _ (eq|eq|⟨_,eq⟩) <;> cases eq)).trans
      (.add _ _ (by rintro _ _ (eq|eq|⟨_,eq⟩) <;> cases eq)),.write put,?_⟩
    rw [high]
    exact fun h => tagStore ⟨live,hit,wf⟩ put h
  cases disc : cl.disc with
  | unit =>
    rw [disc] at run select
    cases run
    cases select
    exact .inl ⟨rfl,rfl,rfl⟩
  | tag off w =>
    have ne : (w.byteWidth == 0) = false := by cases w <;> rfl
    simp only [disc,Verify.discRange,ne,Bool.false_eq_true,↓reduceIte] at run
    rw [disc] at select
    cases select
    obtain ⟨⟨_,_⟩,read,run⟩ := option_bind_some run
    obtain ⟨_,put,eq⟩ := option_bind_some run
    cases eq
    exact .inr ⟨_,_,_,w,_,read,put,rfl,rfl,rfl⟩
  | nicheZero off =>
    cases eq : (tag == 0) <;>
      simp only [disc,Verify.discRange,eq,bne, Bool.not_false,Bool.not_true,
        Bool.false_eq_true,↓reduceIte] at run select
    · cases run
      cases select
      exact .inl ⟨rfl,rfl,rfl⟩
    cases select
    obtain ⟨⟨_,_⟩,read,run⟩ := option_bind_some run
    obtain ⟨_,put,eq⟩ := option_bind_some run
    cases eq
    exact .inr ⟨_,_,_,.u64,_,read,put,rfl,rfl,rfl⟩

theorem Current.putTag (img : c.p = p) (width : p.wordWidth = .w64)
    (h : Current p types a r s c x low u.tmp) (closed : p.hasExtern = false)
    (bound : y.vs.size ≤ low) (grows : Grows env f e)
    (pc : r.expr = .step (.mem (.putTag tid tag ptr one cap dst)) e)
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
  obtain ⟨frame,src⟩ := tagType mem
  rw [pc,checkExpr] at chk
  case x_1 => intros; rename_i impossible; cases impossible
  case x_2 => intros; rename_i impossible; cases impossible
  obtain ⟨⟨t,v⟩,select,next⟩ := option_bind_some chk
  rw [RawMachine.transition,pc,h.table] at go
  dsimp only [Option.bind_eq_bind,Option.bind_some] at go
  obtain ⟨_,run,result⟩ := option_bind_some go
  have wf := h.safe.geometry
  rw [width] at wf
  obtain ⟨g,rfl,st,ext,update⟩ := tagStep (a := a) img width src wf run select
  cases result
  have lim := Nat.le_trans (grows tail) bound
  have grow : x.vs.size ≤ x'.vs.size := by rw [frame.vs]; exact Nat.le_refl _
  have adv : Advance (source p types a.stackLimit) r {r with heap := g,expr := e} {} :=
    ⟨h.raw,step,h.mmio,List.prefix_refl _⟩
  obtain ⟨al,bd,words,rt,sup⟩ := update h.toLocal
  have cur : Current p types a {r with heap := g,expr := e} s t x' low v.tmp := by
    refine ⟨⟨al.change rfl rfl rfl,bd.change rfl grow,words,rt.change grow (fun _ _ => rfl) rfl rfl rfl rfl,lim,sup.room,?_⟩,safe,
      h.table.trans (congrArg some st.same.ft.symm),h.run,h.mmio,h.quiet,
      ⟨h.stack.heap.trans ext,by rw [st.frames]; exact h.stack.levels,h.stack.status⟩,
      h.roots.extend st.frames (fun _ hit => st.ready ▸ hit),h.range,h.caps⟩
    intro w sc
    obtain ⟨u,fill,real⟩ := sup.realize w (sc.before grow)
    exact ⟨u,fill,real.tracked.replace rfl rfl rfl (.refl _),real.equations,real.available⟩
  have cap : Captures x c r x' t {r with heap := g,expr := e} :=
    ⟨st.same.ft,grow,fun _ _ => rfl,ext,fun _ hit => st.ready ▸ hit⟩
  refine ⟨_,_,_,_,rfl,cur.descend 0,adv,Nat.le_succ _,tail,next,?_,
    fun _ _ loc => loc.step st.same adv pc rfl rfl⟩
  exact Flow.instr pc rfl rfl act (cap.child 0) rfl rfl rfl rfl
    frame.control ((childTag _ _).trans st.tag)

end LambekX86Proof.ValMach
