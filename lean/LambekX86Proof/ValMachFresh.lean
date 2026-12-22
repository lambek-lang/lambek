import LambekX86Proof.ValMachScope

/-! Freshness along pure SSA prefixes follows from the verifier's port
and binding rules. A valuation of the output environment restricts to
one of the input environment. -/
namespace LambekX86Proof.ValMach
open LambekSpec LambekBackend

variable {x y : Verify.Ctx} {p : Prog} {r : RawState} {f : Func} {env : Verify.Env}
  {d : VReg} {v : Values}

theorem portBounds {ps : ValPorts}
    (fold : ps.foldlM (fun z i => z.bindV i.1 i.2) x = some y) :
    x.vs.size ≤ y.vs.size ∧ ∀ i ∈ ps.map Prod.fst, i < y.vs.size := by
  induction ps generalizing x with
  | nil => cases fold; simp
  | cons a ps ih =>
    rw [List.foldlM_cons] at fold
    obtain ⟨_,bind,fold⟩ := option_bind_some fold
    obtain ⟨le,tail⟩ := ih fold
    rw [Verify.Ctx.bindV_size bind] at le
    refine ⟨by omega,?_⟩
    intro i mem
    rcases List.mem_cons.mp mem with rfl|m
    · rw [(Verify.Ctx.bindV_inv bind).1]
      exact le
    exact tail i m

theorem capSize {ps : CapPorts}
    (fold : ps.foldlM (fun z i => z.bindC i.1 i.2) x = some y) :
    y.vs = x.vs := by
  induction ps generalizing x with
  | nil => cases fold; rfl
  | cons a ps ih =>
    rw [List.foldlM_cons] at fold
    obtain ⟨_,bind,fold⟩ := option_bind_some fold
    exact (ih fold).trans (Verify.Ctx.bindC_inv bind).2.2.1

theorem paramBounds (ctx : ConcInit.EntryCtx env f x) :
    ∀ i ∈ f.paramVals.map Prod.fst, i < x.vs.size := by
  obtain ⟨_,_,_,ports,top⟩ := ctx
  obtain ⟨_,_,ports⟩ := option_bind_some ports
  obtain ⟨_,_,ports⟩ := option_bind_some ports
  obtain ⟨_,vs,cs⟩ := option_bind_some ports
  rw [(Verify.Ctx.bindC_inv top).2.2.1,capSize cs]
  exact (portBounds vs).2

theorem initBounds {args code start}
    (ctx : ConcInit.EntryCtx env f x) (main : p.lookupFunc? p.main = some f)
    (raw : initRawState p args code start = some r) :
    ∀ i a, r.regs.find? i = some a → i < x.vs.size := by
  unfold initRawState at raw
  rw [main] at raw
  obtain ⟨_,_,raw⟩ := option_bind_some raw
  obtain ⟨_,eq,raw⟩ := option_bind_some raw
  cases eq
  obtain ⟨_,_,raw⟩ := option_bind_some raw
  obtain ⟨_,bind,raw⟩ := option_bind_some raw
  cases raw
  intro i a hit
  apply paramBounds ctx
  have inside {rs out xs vs} (b : RawMachine.bindVals rs xs vs = some out)
      (here : out.find? i = some a) (prev : rs.find? i ≠ some a) : i ∈ xs := by
    induction xs generalizing vs rs with
    | nil => cases vs <;> cases b; contradiction
    | cons j xs ih =>
      cases vs with
      | nil => contradiction
      | cons w ws =>
        by_cases eq : i = j
        · simp [eq]
        apply List.mem_cons_of_mem
        apply ih (rs := rs.insert j w) (vs := ws) b
        rw [SortedMap.find?_insert_ne _ _ eq]
        exact prev
  exact inside bind hit (by intro h; cases h)

def write (r : RawState) (d : VReg) (w : UInt64) (e : Expr) :=
  {RawMachine.put r d (.word w) with expr := e}

theorem Scoped.restrict {w e} (fresh : d = x.vs.size) (le : d < y.vs.size)
    (out : Scoped (write r d w e) y v) : Scoped r x v ∧ v d = w := by
  constructor
  · intro i lt a hit
    have ne : i ≠ d := by intro eq; rw [eq,fresh] at lt; exact Nat.lt_irrefl _ lt
    apply out i (Nat.lt_trans (by rw [fresh]; exact lt) le)
    change (r.regs.insert d (.word w)).find? i = some a
    rw [SortedMap.find?_insert_ne _ _ ne,hit]
  · have eq := out d le (.word w) (SortedMap.find?_insert_same ..)
    rcases eq with eq|no
    · exact (Option.some.inj eq).symm
    cases no

theorem WordEnv.write {w e} (h : WordEnv r v) :
    ∃ u, WordEnv (ValMach.write r d w e) u := by
  refine ⟨fun i => if i = d then w else v i,?_⟩
  intro i a hit
  change (r.regs.insert d (.word w)).find? i = some a at hit
  by_cases eq : i = d
  · subst i
    rw [SortedMap.find?_insert_same] at hit
    cases hit
    exact .inl (by simp [mssaBits])
  rw [SortedMap.find?_insert_ne _ _ eq] at hit
  simp only [eq,↓reduceIte]
  exact h i a hit

theorem Aliases.install {c t : LambekBackend.ValMach.Ctx} {a : RawVal} {s : RawState}
    (h : Aliases c r) (bound : Bound c x) (fresh : d = x.vs.size)
    (regs : s.regs = r.regs.insert d a) (ft : t.ft = c.ft)
    (keep : ∀ i, i ≠ d → t.reg i = c.reg i)
    (copy : t.reg d = d ∨ ∃ w, a = .word w ∧ t.reg d < x.vs.size ∧ r.regs.find? (t.reg d) = some (.word w))
    (zero : a = .zeroSlot → t.runtime d = false) : Aliases t s := by
  constructor
  · intro i
    rw [regs]
    by_cases id : i = d
    · subst i
      rcases copy with same|⟨w,rfl,lt,find⟩
      · exact .inl same
      have ne : t.reg d ≠ d := by intro eq; rw [eq,fresh] at lt; exact Nat.lt_irrefl _ lt
      rw [SortedMap.find?_insert_same,SortedMap.find?_insert_ne _ _ ne]
      exact .inr ⟨_,rfl,find⟩
    rw [keep i id,SortedMap.find?_insert_ne _ _ id]
    rcases h.copy i with same|⟨w,left,right⟩
    · exact .inl same
    have ne : c.reg i ≠ d := bound.notRoot (by rw [fresh]; exact Nat.le_refl _) id
    rw [SortedMap.find?_insert_ne _ _ ne]
    exact .inr ⟨_,left,right⟩
  · intro i hit
    rw [regs] at hit
    by_cases id : i = d
    · subst i
      rw [SortedMap.find?_insert_same] at hit
      exact zero (Option.some.inj hit)
    rw [SortedMap.find?_insert_ne _ _ id] at hit
    rw [LambekBackend.ValMach.Ctx.runtime,ft]
    exact h.proof i hit

theorem Aliases.write {c : LambekBackend.ValMach.Ctx} {w e} (h : Aliases c r)
    (bound : Bound c x) (fresh : d = x.vs.size) : Aliases c (ValMach.write r d w e) := by
  apply h.install bound fresh (a := .word w) rfl rfl (fun _ _ => rfl) _ (by intro eq; cases eq)
  exact .inl (bound.new (by rw [fresh]; exact Nat.le_refl _))

end LambekX86Proof.ValMach
