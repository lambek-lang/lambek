import LambekX86Proof.ValMachCurrent

/-! A condition can require instructions of its own. The supply accounts
for those instructions and a particular realization witnesses the arm.
Determinism of execution transports this witness through the flush. -/
namespace LambekX86Proof.ValMach
open LambekSpec LambekBackend
open LambekBackend.ValMach (Ctx Cursor)

variable {p : Prog} {types : RawProgTypes} {a : MSSAMachine} {r : RawState}
  {c t : Ctx} {x : Verify.Ctx} {u : Cursor} {s m : MSSAState}
  {q : NarrowCond} {n k low : Nat} {cond : MachCond}

def TestInfo (p : Prog) (c : Ctx) (x : Verify.Ctx) (r : RawState)
    (q : NarrowCond) (n k : Nat) :=
  ∀ {types a s low} {u : Cursor}, Current p types a r s c x low u.tmp →
    ∃ d z cond,
      c.test u q n = some (d,z,cond) ∧ SameSite c d ∧ Captures x c r x d r ∧ marks d = marks c ∧
      Current p types a r s d x low z.tmp ∧
      ∃ v, Realized a s d r v ∧ condition v cond = some k

theorem plainTest
    (test : ∃ cond, (∀ u, c.test u q n = some (c,u,cond)) ∧
      ∀ v, WordEnv r v → Reads c v r → condition v cond = some k) :
    TestInfo p c x r q n k := by
  obtain ⟨pred,checked,ok⟩ := test
  intro types a s low u h
  obtain ⟨v,hv,real⟩ := h.model
  exact ⟨_,_,_,checked u,⟨rfl,rfl,rfl,rfl,rfl⟩,.refl ..,rfl,h,v,real,ok v hv (hv.reads h.aliases)⟩

theorem Realized.atControl {v b} (real : Realized a s c r v)
    (run : s.status = .running) (check : c.flush s.expr = some (t,b)) (path : ToControl a s m) :
    Available t v m.toMSSACore ∧ Facts t v := by
  obtain ⟨_,block⟩ := real.equations
  have sched := block.scan check
  obtain ⟨_,other,_,_,_,ready⟩ := sched.boundary rfl run rfl real.available
  cases path.unique other
  exact ⟨ready,(sched.reset (s := m) block.facts).2.2.facts⟩

theorem scratchTest {op : Nat → MSSAInstr} {pred : Nat → MachCond} {word : UInt64}
    (test : ∀ u, c.test u q n = some (c.add (op u.tmp),{u with tmp := u.tmp+1},pred u.tmp))
    (eq : ∀ j (v : Values), Scoped r x v → Aliases c r → Bound c x → v j = word → condition v (pred j) = some k)
    (no : ∀ j i d, ¬Moves (op j) i d)
    (act : ∀ {types a s low high}, Current p types a r s c x low high →
      ∀ v, Scoped r x v → v high = word → Realized a s c r v → LocalOp a s c r v (op high)) :
    TestInfo p c x r q n k := by
  intro types a s low u h
  let i := op u.tmp
  obtain ⟨al,ft,ready,_⟩ := stable c i
  have cur : Current p types a r s (c.add i) x low (u.tmp+1) :=
    ⟨⟨h.aliases.change al ft rfl,h.bound.change al (Nat.le_refl _),h.words,
      h.routed.add (.no (no _)),h.supply.scratch word (act h)⟩,h.safe,h.table.trans (congrArg some ft.symm),h.run,h.mmio,h.quiet,
      {h.stack with levels := by rw [addFrames]; exact h.stack.levels},
      h.roots.extend (addFrames ..) (fun _ hit => ready ▸ hit),h.range,h.caps⟩
  refine ⟨_,_,_,test u,sameAdd c i,⟨ft,Nat.le_refl _,fun _ _ => rfl,.refl _,fun _ hit => ready ▸ hit⟩,
    addTag c i,cur,?_⟩
  obtain ⟨v,hv⟩ := h.words
  have patched : Scoped r x (Patched v u.tmp word) := by
    intro j lt a get
    have ne := Nat.ne_of_lt (Nat.lt_of_lt_of_le lt (Nat.le_trans h.supply.fits h.supply.room))
    rw [Patched,ite_eq_right ne]
    exact hv _ _ get
  obtain ⟨w,fill,real⟩ := h.supply.realize _ patched
  have dst := (patchFills h.supply.room fill).1
  exact ⟨w,real.add (act h w (fill.scoped h.supply.fits patched) dst real),eq _ _ (fill.scoped h.supply.fits patched) h.aliases h.bound dst⟩

end LambekX86Proof.ValMach
