import LambekX86Proof.ValFlatAnchoredExpand
import LambekX86Proof.ValFlatAnchoredPipeline

namespace LambekX86Proof.Flat.Stitch.Listing
open LambekBackend NativeLower RegAlloc

variable {c : Ctx} {s t : Out} {i : MSSAInstr} {x d : Nat} {pt : Point}
  {view : ElfView} {m : MSSAProg} {env : RegAlloc.Env} {n : MSSAExpr}

theorem emitTwice (s : Out) (xs ys : NativeLower.Code) :
    (s.emit xs).emit ys = s.emit (xs ++ ys) := by
  simp [Out.emit,List.reverseAux_eq,List.reverse_append]

theorem expand (valid : checkScalarInstr i = true) (cold : c.bmi2 = false)
    (scalar : c.liveVecs = []) (ok : NativeLower.step c s i = .ok t) :
    (Coalesced c i ∧ t = s) ∨ ∃ loads xs ys,
      pre c i = .ok loads ∧ Core c i ⟨xs,[]⟩ ∧ Hint.saves c = .ok ys ∧
      t = s.emit (loads ++ xs ++ ys) := by
  rcases unfoldStep valid ok with skip|rest
  · exact .inl skip
  right
  rw [← scalar] at rest
  change remainder c s i = _ at rest
  obtain ⟨p,hp,rest⟩ := bindResult rest
  obtain ⟨loads,pre,rest⟩ := bindResult rest
  obtain ⟨ys,save,done⟩ := bindResult rest
  have work := core valid cold hp
  have empty : p.cycle = [] := by cases work <;> rfl
  obtain ⟨xs,cycle⟩ := p
  cases empty
  cases done
  exact ⟨loads,xs,ys,pre,work,save,emitTwice ..⟩

theorem rematShape {q} (made : i.recipe = some (d,q)) (imm : immutableRemat q = true) :
    Alu.PureInstr i ∧ i.uses = [] ∧ i.defs = [d] := by
  unfold MSSAInstr.recipe at made
  split at made <;> cases made <;> first | contradiction | exact ⟨trivial,rfl,rfl⟩

theorem erase {q w} {loads ys : NativeLower.Code}
    (ok : checkFlatX86 view m = true) (site : Ordinary m c pt i)
    (scope : Defs.Scope c.f env (.step i n))
    (made : i.recipe = some (d,q)) (home : c.h[d]?.join = some (.remat w))
    (front : pre c i = .ok loads) (save : Hint.saves c = .ok ys) :
    Alu.PureInstr i ∧ i.defs = [d] ∧ loads = [] ∧ ys = [] := by
  rw [site.home] at home
  have found := (Defs.stepped scope).1.remat _ (Defs.recipeDef made) _ home
  simp only [made,Option.toList_some,List.mem_singleton,Prod.mk.injEq] at found
  cases found.2
  obtain ⟨pureOp,uses,defs⟩ := rematShape made (scalarHome ok site.member home)
  have noIn : c.ins = [] := by
    cases eq : c.ins with
    | nil => rfl
    | cons p tail =>
      obtain ⟨x,g⟩ := p
      have := (site.inputs.assigned x g (eq ▸ List.Mem.head _)).1
      simp [site.uses,uses] at this
  have empty : loads = [] := by
    unfold pre at front
    split at front
    · cases front; rfl
    rw [reloads,noIn] at front
    cases front; rfl
  have ds := site.defs.trans defs
  obtain ⟨_,reg,_⟩ := site.output (x := d) (by simp [ds])
  refine ⟨pureOp,defs,empty,?_⟩
  have out := site.toAssignments.saved ok site.member ds reg save
  cases out with
  | spill _ _ _ get => rw [home] at get; cases get
  | _ => rfl

theorem loadPre (i : MSSAInstr) (has : ∀ xs ys, i ≠ .depPreserve xs ys) (c : Ctx) :
    pre c i = reloads c := by
  unfold pre
  split
  · exact (has _ _ rfl).elim
  rfl
end LambekX86Proof.Flat.Stitch.Listing
