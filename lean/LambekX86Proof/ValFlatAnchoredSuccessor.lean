import LambekX86Proof.ValFlatAnchoredSeed

namespace LambekX86Proof.Flat.Stitch.Live
open LambekBackend RegAlloc LambekSpec

variable {a : Seed} {p : Point} {b : RegAlloc.Tree} {m : MSSAProg} {f : MSSAFunc}
  {prior : List Nat} {site : Nat} {env : RegAlloc.Env} {e : MSSAExpr} {op : MSSAInstr}

theorem Seed.At.earlier (pos : a.At m f b prior site) :
    ∀ i ∈ a.regions, i < site+1 := by
  intro i h
  rcases pos.region with r|r <;> rw [r] at h
  · exact Nat.lt_succ_of_lt (pos.lt _ h)
  rcases List.mem_cons.mp h with rfl|mem
  · exact Nat.lt_succ_self _
  exact Nat.lt_succ_of_lt (pos.lt _ mem)

def Seed.child (a : Seed) (p : Point) :=
  {a with acc := a.acc.push (a.stamp p)}

theorem Seed.At.child (pos : a.At m f (.node p [b]) prior site)
    (openPt : p.closed = false) (plain : p.loopKey = none) :
    (a.child p).At m f b a.regions (site+1) := by
  have pre := pos.pre
  rw [Seed.number,numberTree.eq_def] at pre
  simp only [openPt,plain,Option.isSome_none,Bool.or_false,Bool.false_eq_true,↓reduceIte,
    List.length_cons,List.length_nil,show decide (1 > 1) = false by rfl,Bool.and_false,
    numberArms] at pre
  exact ⟨pos.clear,pos.bounds.2.1,by simp [Seed.child,pos.index],pos.earlier,.inl rfl,by
    simp only [Seed.number,Seed.child,Seed.stamp,openPt,plain]; exact pre⟩

def first (m : MSSAProg) (f : MSSAFunc) : Seed :=
  ⟨.nil,[0],false,0,#[Shrink.binder m.arch f]⟩

theorem start (ok : checkAlloc m = true) (mem : f ∈ m.funcs) :
    (first m f).At m f (analyze (envFor m.arch f) f.body) [0] 1 := by
  refine ⟨fun _ _ => nilGet _,checked ok mem,rfl,?_,.inl rfl,?_⟩
  · intro j hit; cases List.mem_singleton.mp hit; decide
  unfold liveness
  dsimp only
  rw [numberTree.eq_def]
  dsimp only
  rw [numberArms,numberArms]
  exact List.prefix_refl _

structure Here (a : Seed) (m : MSSAProg) (f : MSSAFunc) (env : RegAlloc.Env)
    (e : MSSAExpr) (prior : List Nat) (site : Nat) : Prop
    extends Seed.At a m f (analyze env e) prior site where
  arch : env.arch = .x86_64
  cold : env.bmi2 = false
  bound : f.classes.size ≤ env.key

theorem beginBody {view : ElfView} (ok : checkFlatX86 view m = true) (mem : f ∈ m.funcs) :
    Here (first m f) m f (envFor m.arch f) f.body [0] 1 := by
  refine ⟨start (checkFlatX86_alloc ok) mem,(checkFlatX86_iff.mp ok).1,?_,Nat.le_refl _⟩
  simp [envFor,MSSAFunc.hasBmi2,(scalarFeats ok mem).1]

theorem Here.step (pos : Here a m f env (.step op e) prior site) :
    ∃ (pt : Point) (next : Seed), (liveness m.arch f)[site]? = some pt ∧
      pt.uses = op.uses ∧ pt.defs = op.defs ∧ pt.ordinary = true ∧
      pt.constraint = fixed .x86_64 op false ∧ pt.cross = runtimeCall .x86_64 op ∧
      pt.liveIn ⊆ a.input (analyze env (.step op e)) ∧
      pt.liveOut = next.input (analyze env e) ∧
      (verifySW m = true → f ∈ m.funcs → SW.savedAt f.shrinkWrap pt =
        saved f prior ++ (f.shrinkWrap.saves.lookup site).getD []) ∧
      next.caps = a.caps ∧ next.locked = a.locked ∧ next.regions = a.regions ∧
      pt.regions = a.regions ∧ Here next m f env e pt.regions (site+1) := by
  have loc := pos.toAt
  rw [analyze.eq_def] at loc ⊢
  have after := loc.child rfl rfl
  refine ⟨_,_,loc.get,rfl,rfl,rfl,?_,?_,loc.input,?_,loc.saves,?_,?_,?_,rfl,after,pos.arch,pos.cold,pos.bound⟩
  · change fixed env.arch op env.bmi2 = _; rw [pos.arch,pos.cold]
  · exact congrArg (runtimeCall · op) pos.arch
  all_goals rfl

end LambekX86Proof.Flat.Stitch.Live
