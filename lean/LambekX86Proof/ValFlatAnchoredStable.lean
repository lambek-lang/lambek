import LambekX86Proof.ValFlatAnchoredThrough
import LambekX86Proof.ValFlatAnchoredCurrent

namespace LambekX86Proof.Flat.Stitch
open LambekBackend RegAlloc LambekSpec
open _root_.X86 _root_.X86.User _root_.X86.User.Linux RuntimeWP

variable {view : ElfView} {l : FlatLayout} {m : MSSAProg} {r : Run view l m} {pt : Point}
  {c : NativeLower.Ctx} {op : MSSAInstr} {n : MSSAExpr} {s : MSSAState}
  {t : MSSACore} {log : List UInt64} {xs : List Nat} {sp : Nat}
  {map : HeapMap} {v y : V} {fn : MSSAFunc} {fr : NativeLower.Frame}

inductive Update (s : MSSACore) : List MVReg → MSSACore → Prop
  | none : Update s [] s
  | one (d : MVReg) (value : RawVal) : Update s [d] (s.put d value)

theorem pureUpdate (family : Alu.PureInstr op)
    (step : stepMSSAInstr (machine m) s.toMSSACore op = some (t,log)) :
    Update s.toMSSACore op.defs t := by
  cases op <;> try contradiction
  all_goals
    rw [stepMSSAInstr] at step
    simp only [bind,pure,Option.bind_eq_some_iff,Option.some.injEq,Prod.mk.injEq] at step
    repeat obtain ⟨_,_,step⟩ := step
    subst_vars
    first | exact .none | exact .one _ _

theorem Update.find {u : MSSACore} (step : Update u xs t) (x : Nat) (ne : x ∉ xs) :
    t.regs.find? x = u.regs.find? x := by
  cases step with
  | none => rfl
  | one d value =>
    exact SortedMap.find?_insert_ne _ _ (by simpa using ne : x ≠ d)

theorem Update.current (step : Update s.toMSSACore xs t) (cur : Current r fn fr sp map s v)
    (n : MSSAExpr) : Current r fn fr sp map (after s t n []) v := by
  cases step <;> exact {cur with
    area := {cur.area with }
    ambient := {cur.ambient with trace := by simpa [after] using cur.ambient.trace}}

theorem sameRecipe {u w : MSSACore} {q : RematRecipe} (eq : w.heap = u.heap)
    (imm : immutableRemat q = true) : recipe w q = recipe u q := by
  cases q with
  | imm => rfl
  | fnAddr => simp only [recipe,eq]
  | staticAddr => simp only [recipe,evalAddr,eq]
  | roLoad | roLoadVec => contradiction

theorem PointThrough {a b : IntRegs} {fp : Footprint} {u w : MSSACore}
    (ok : Hint.PointOK m c pt)
    (regs : RegsRel fp v a u c.f c.fr sp pt.liveIn)
    (unchanged : ∀ x ∈ pt.through, w.regs.find? x = u.regs.find? x)
    (bits : ∀ val z, ValRel u.heap val z → ValRel w.heap val z)
    (stable : ∀ q, immutableRemat q = true → recipe w q = recipe u q)
    (resident : ∀ x ∈ pt.through, ∀ g, regAt c.h x = some (.x86Gpr g) →
      b.gpr.get (reg g) = a.gpr.get (reg g))
    (memory : ∀ i off : Nat, c.fr.spills[i]? = some off → ∀ z : U64,
      PointsTo v.kernel.space fp v.mem .read (sp+off) z.toBytes →
      PointsTo y.kernel.space fp y.mem .read (sp+off) z.toBytes) :
    RegsRel fp y b w c.f c.fr sp pt.through := by
  intro x hit
  obtain ⟨val,z,loc,get,rel,home,held⟩ := regs x (Hint.live hit)
  refine ⟨val,z,loc,(unchanged x hit).trans get,bits _ _ rel,home,?_⟩
  rw [← ok.home] at home
  cases loc with
  | reg g =>
    cases g <;> try contradiction
    exact (resident _ hit _ (by rw [regAt,home])).trans held
  | spill i bank size =>
    cases bank <;> try contradiction
    obtain ⟨n,find,word⟩ := held
    exact ⟨n,find,memory _ _ find z word⟩
  | remat q =>
    rw [HomeRel,stable _ (ok.immutable _ _ home)]
    exact held

end LambekX86Proof.Flat.Stitch
