import LambekX86Proof.ValFlatAnchoredCommit

/-! Synchronize a scalar operation with one result, including every
machine instruction up to the end of the destination spill. -/
namespace LambekX86Proof.Flat.Stitch
open LambekBackend RegAlloc
open _root_.X86 _root_.X86.User _root_.X86.User.Linux RuntimeWP Ctrl

variable {view : ElfView} {l : FlatLayout} {m : MSSAProg} {r : Run view l m} {pt : Point}
  {c : NativeLower.Ctx} {s : MSSAState} {entry a b : IntRegs} {v y : V}
  {sp i j : Nat} {map : HeapMap} {op : MSSAInstr} {n : MSSAExpr} {env : RegAlloc.Env}
  {f : FlatFunc} {mem : f ∈ l.funcs} {xs ys : NativeLower.Code} {Q : Post}
  {core : MSSACore} {log : List UInt64}

abbrev AtPoint (r : Run view l m) (c : NativeLower.Ctx) (pt : Point)
    (sp : Nat) (entry : IntRegs) (map : HeapMap) :=
  FrameAt r c.f c.fr sp entry map (SW.savedAt c.f.shrinkWrap pt)

structure Ordinary (m : MSSAProg) (c : NativeLower.Ctx) (pt : Point) (op : MSSAInstr) : Prop
    extends Hint.PointOK m c pt where
  target : c.arch = .x86_64
  uses : pt.uses = op.uses
  defs : pt.defs = op.defs
  fixedAt : pt.constraint = fixed .x86_64 op false

theorem Ordinary.frame (ok : Ordinary m c pt op)
    (old : AtPoint r c pt sp entry map pt.liveIn s a v)
    (loaded : Mem.Loaded s.toMSSACore c.ins a b)
    (inside : Inside (.step op n) c.f.body)
    (update : Update s.toMSSACore op.defs core) (same : core.heap = s.heap)
    {d : IntRegs} (out : Alu.Assigned c op core b.gpr d.gpr)
    (dirty : ScratchAlu.dirty (Current.site r s sp f mem) sp c.fr.temp (Alu.needsTemp op) v y) :
    AtPoint r c pt sp entry map pt.through (after s core n []) d y ∧
      Above r.fp v y (sp+c.fr.spec.bytes) := by
  obtain ⟨start,low,stop,bounds,front⟩ := Spill.checked r.valid ok.member old.current.area.plan
  obtain ⟨cur,above,high⟩ := old.current.privateALU inside bounds front dirty
  have aboveFrame : Above r.fp v y (sp+c.fr.spec.bytes) := fun lb =>
    above (Nat.le_trans (Nat.add_le_add_left
      (Nat.le_trans bounds.saves.bank.le bounds.saves.hi) sp) lb)
  have rsp := out.sp (ok.toAssignments.defs ok.defs)
  refine ⟨⟨update.current cur _,old.abi,?_,
    ok.toPointOK.saved loaded ok.defs out bounds above old.saved,
    fun h => high (Nat.le_refl _) (old.hidden h),afterRegs
      (ok.nextRegs loaded ok.defs ok.fixedAt out bounds above old.regs update same)⟩,aboveFrame⟩
  rw [rsp,ok.preservedSP loaded,old.rsp]

theorem Ordinary.pureStep (ok : Ordinary m c pt op)
    (path : Reached view l m r.base s) (live : s.status = .running)
    (expr : s.expr = .step op n) (inside : Inside (.step op n) c.f.body)
    (family : Alu.PureInstr op) (one : ∃ d, op.defs = [d])
    (scope : Defs.Scope c.f env (.step op n))
    (old : AtPoint r c pt sp entry map pt.liveIn s a v)
    (loaded : Mem.Loaded s.toMSSACore c.ins a b)
    (lower : NativeLower.simple c op = .ok xs) (save : Hint.saves c = .ok ys)
    (span : AtCode (r.context f mem) i j (xs ++ ys)) (ip : b.rip = pc view r.base i)
    (next : ∀ t, Update s.toMSSACore op.defs t → Edge m (after s t n []) s →
      ∀ d z, AtPoint r c pt sp entry map pt.liveOut (after s t n []) d z →
      d.rip = pc view r.base j → Above r.fp v z (sp+c.fr.spec.bytes) →
      r.block Q d z) : r.block Q b v := by
  have safe : ¬ Replay.UsesChoice op := by
    cases op <;> first | contradiction | exact fun h => h.elim
  obtain ⟨t,log,step,edge⟩ := path.ordinary r.safe live expr safe
  obtain ⟨mid,work,spill⟩ := cut span
  have regs : RegsRel r.fp v a s.toMSSACore c.f c.fr (a.gpr.get .rsp).toNat pt.liveIn :=
    old.rsp.symm ▸ old.regs
  have rsp : (b.gpr.get .rsp).toNat = sp := by rw [ok.preservedSP loaded,old.rsp]
  have setup := old.current.setup (mem := mem) path ok.target rfl rfl rsp
  have inputs := ok.alu regs loaded ok.uses
  obtain ⟨heap,rfl,exec⟩ := ScratchAlu.dispatch family setup inputs
    (ok.toAssignments.defs ok.defs) lower work inside (old.current.mask inside rsp) step
  have update := pureUpdate family step
  obtain ⟨bs,ip',flags⟩ := b
  dsimp only at ip
  subst ip'
  refine exec ?_
  rintro u y flags _ ⟨out,dirty⟩
  change (bs.get .rsp).toNat = sp at rsp
  rw [rsp] at dirty
  let d : IntRegs := ⟨u,pc view r.base mid,flags⟩
  obtain ⟨frame,above⟩ := ok.frame (d := d) old loaded inside update heap out dirty
  refine commit (path.step edge) ok.toPointOK scope ok.defs one step frame out.1 save spill rfl ?_
  intro e z ready rip more
  exact next _ update edge e z ready rip fun le read => more le (above le read)

end LambekX86Proof.Flat.Stitch
