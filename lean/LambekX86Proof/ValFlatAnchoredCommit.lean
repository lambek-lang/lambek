import LambekX86Proof.ValFlatAnchoredFrame

namespace LambekX86Proof.Flat.Stitch
open LambekBackend RegAlloc
open _root_.X86 _root_.X86.User _root_.X86.User.Linux RuntimeWP Ctrl

variable {view : ElfView} {l : FlatLayout} {m : MSSAProg} {r : Run view l m} {pt : Point}
  {c : NativeLower.Ctx} {s : MSSAState} {entry a : IntRegs} {v : V}
  {sp i j : Nat} {map : HeapMap} {op : MSSAInstr} {n : MSSAExpr} {env : RegAlloc.Env}
  {f : FlatFunc} {mem : f ∈ l.funcs} {xs : NativeLower.Code} {Q : Post}
  {core : MSSACore} {log : List UInt64}

theorem afterRecipe (q : RematRecipe) :
    recipe (after s core n log).toMSSACore q = recipe core q := by
  cases q with
  | roLoad _ addr => cases addr <;> rfl
  | _ => rfl

theorem commitValue (path : Reached view l m r.base (after s core n log))
    (ok : Hint.PointOK m c pt)
    (defs : pt.defs = op.defs) (one : ∃ d, op.defs = [d])
    (correct : ∀ d ∈ op.defs, ∀ q, (homes c.f)[d]?.join = some (.remat q) →
      recipe core q = core.word d)
    (frame : FrameAt r c.f c.fr sp entry map (SW.savedAt c.f.shrinkWrap pt) pt.through
      (after s core n log) a v)
    (values : ∀ d ∈ op.defs, ∃ z w, c.reg d true = .ok (.x86Gpr z) ∧ core.word d = some w ∧
      a.gpr.get (reg z) = w.toBitVec)
    (lower : Hint.saves c = .ok xs)
    (span : AtCode (r.context f mem) i j xs)
    (ip : a.rip = pc view r.base i)
    (next : ∀ b y, FrameAt r c.f c.fr sp entry map (SW.savedAt c.f.shrinkWrap pt) pt.liveOut
      (after s core n log) b y → b.rip = pc view r.base j → Above r.fp v y (sp+c.fr.spec.bytes) →
      r.block Q b y) : r.block Q a v := by
  obtain ⟨d,hd⟩ := one
  have hit : d ∈ op.defs := by simp [hd]
  obtain ⟨z,w,out,word,phys⟩ := values d hit
  have cur := frame.current
  obtain ⟨start,low,stop,bounds,_⟩ := Spill.checked r.valid ok.member cur.area.plan
  have save := ok.toAssignments.saved r.valid ok.member (defs.trans hd) out lower
  refine Run.saveOne (w := w.toBitVec) path cur.ambient cur.code span ip frame.rsp cur.area.lo
    cur.area.hi cur.aligned ok.member ok.site (defs.trans hd) bounds save frame.regs word phys ?_ ?_
  · intro q get
    rw [afterRecipe,correct d hit q get,word]; rfl
  intro y writes live
  exact next _ _ (frame.spill bounds writes live _) rfl fun lb =>
    writes.above (Nat.le_trans (Nat.add_le_add_left bounds.hi sp) lb)

theorem commit (path : Reached view l m r.base (after s core n log))
    (ok : Hint.PointOK m c pt)
    (scope : Defs.Scope c.f env (.step op n))
    (defs : pt.defs = op.defs) (one : ∃ d, op.defs = [d])
    (step : stepMSSAInstr (machine m) s.toMSSACore op = some (core,log))
    (frame : FrameAt r c.f c.fr sp entry map (SW.savedAt c.f.shrinkWrap pt) pt.through
      (after s core n log) a v)
    (values : ∀ d ∈ op.defs, ∃ z w, c.reg d true = .ok (.x86Gpr z) ∧ core.word d = some w ∧
      a.gpr.get (reg z) = w.toBitVec)
    (lower : Hint.saves c = .ok xs)
    (span : AtCode (r.context f mem) i j xs)
    (ip : a.rip = pc view r.base i)
    (next : ∀ b y, FrameAt r c.f c.fr sp entry map (SW.savedAt c.f.shrinkWrap pt) pt.liveOut
      (after s core n log) b y → b.rip = pc view r.base j → Above r.fp v y (sp+c.fr.spec.bytes) →
      r.block Q b y) : r.block Q a v := by
  exact commitValue path ok defs one
    (fun _ hit _ get => Defs.rematerialized r.valid ok.member scope hit step get)
    frame values lower span ip next

end LambekX86Proof.Flat.Stitch
