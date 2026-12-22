import LambekX86Proof.ValFlatAnchoredSilent

/-! A complete scalar ALU step, including the cases where the emitter
leaves the byte cursor unchanged. -/
namespace LambekX86Proof.Flat.Stitch
open LambekBackend RegAlloc
open _root_.X86 _root_.X86.User _root_.X86.User.Linux RuntimeWP Ctrl

variable {view : ElfView} {l : FlatLayout} {m : MSSAProg} {r : Run view l m} {pt : Point}
  {c : NativeLower.Ctx} {s : MSSAState} {entry a : IntRegs} {v : V}
  {sp i j : Nat} {map : HeapMap} {op : MSSAInstr} {n : MSSAExpr} {env : RegAlloc.Env}
  {f : FlatFunc} {mem : f ∈ l.funcs} {xs : NativeLower.Code} {Q : Post}
  {o p : NativeLower.Out}

inductive Print (c : NativeLower.Ctx) (op : MSSAInstr) : NativeLower.Code → Prop
  | copy (same : Listing.Coalesced c op) : Print c op []
  | ordinary {loads body saves} (pre : Listing.pre c op = .ok loads)
      (code : Listing.Core c op ⟨body,[]⟩) (save : Hint.saves c = .ok saves) :
      Print c op (loads ++ body ++ saves)

theorem printed (valid : checkScalarInstr op = true)
    (cold : c.bmi2 = false) (scalar : c.liveVecs = [])
    (lower : NativeLower.step c o op = .ok p) :
    ∃ ys, Print c op ys ∧ p = o.emit ys := by
  rcases Listing.expand valid cold scalar lower with ⟨same,rfl⟩|⟨_,_,_,pre,code,save,eq⟩
  · exact ⟨_,.copy same,rfl⟩
  exact ⟨_,.ordinary pre code save,eq⟩

theorem pureShape (family : Alu.PureInstr op) :
    (∃ d, op.defs = [d]) ∨ ∃ xs ys, op = .depPreserve xs ys := by
  cases op <;> first | contradiction | exact .inl ⟨_,rfl⟩ | exact .inr ⟨_,_,rfl⟩

theorem Ordinary.scalar (ok : Ordinary m c pt op)
    (path : Reached view l m r.base s) (live : s.status = .running)
    (expr : s.expr = .step op n) (inside : Inside (.step op n) c.f.body)
    (family : Alu.PureInstr op) (scope : Defs.Scope c.f env (.step op n))
    (old : AtPoint r c pt sp entry map pt.liveIn s a v)
    (lower : Print c op xs) (span : AtCode (r.context f mem) i j xs)
    (ip : a.rip = pc view r.base i)
    (next : ∀ t, Update s.toMSSACore op.defs t → Edge m (after s t n []) s →
      ∀ d z, AtPoint r c pt sp entry map pt.liveOut (after s t n []) d z →
      d.rip = pc view r.base j → Above r.fp v z (sp+c.fr.spec.bytes) →
      r.block Q d z) : r.block Q a v := by
  have safe : ¬ Replay.UsesChoice op := by
    cases op <;> first | contradiction | exact fun h => h.elim
  obtain ⟨t,log,step,edge⟩ := path.ordinary r.safe live expr safe
  have update := pureUpdate family step
  have silent : log = [] := by
    cases op <;> try contradiction
    all_goals
      rw [stepMSSAInstr] at step
      simp only [bind,pure,Option.bind_eq_some_iff,Option.some.injEq,Prod.mk.injEq] at step
      repeat obtain ⟨_,_,step⟩ := step
      subst_vars
      rfl
  subst log
  cases lower with
  | copy same =>
    exact next t update edge a v (coalesced ok old same step) (by rw [span.empty,ip]) (fun _ h => h)
  | ordinary pre code save =>
    cases code with
    | erased made home =>
      obtain ⟨_,_,rfl,rfl⟩ := Listing.erase r.valid ok scope made home pre save
      exact next t update edge a v (rematFrame ok old scope made home step)
        (by rw [span.empty,ip]) (fun _ h => h)
    | normal simple =>
      rcases pureShape family with ⟨d,hd⟩|⟨us,ds,rfl⟩
      · rw [Listing.loadPre op (by rintro x y rfl; contradiction)] at pre
        exact ok.pipeline path live expr inside family ⟨_,hd⟩ scope old pre simple save span ip next
      have empty := ok.noSave (ok.defs.trans rfl) save
      subst_vars
      cases pre
      cases simple
      have eq : j = i := Alu.Span.empty span
      exact next _ update edge a v (silentFrame ok old update (by intro x h; contradiction))
        (by rw [eq,ip]) (fun _ h => h)

end LambekX86Proof.Flat.Stitch
