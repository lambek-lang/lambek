import LambekX86Proof.ValMachHeader

/-! A return layout records exactly which witnesses erase. Nominal
substitution and the common fresh opening used for tail calls preserve it. -/
namespace LambekX86Proof.ValMach
open LambekSpec LambekBackend
open LambekBackend.ValMach (Ctx ports)

variable {env : Verify.Env} {f : Func} {x y : Verify.Ctx}
  {k : CallTarget} {σ : CallSubst} {w : ExistsWits} {xs cs : List Nat}
  {c : Ctx} {r : RawState} {v : Values} {ps : ValPorts} {vs : List RawVal}

theorem layoutSubst (σ : CallSubst) (ts : List Verify.V) :
    layout (ts.map σ.substVal) = layout ts := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    have head : (σ.substVal t).isZeroSlot = t.isZeroSlot := by cases t <;> rfl
    simp only [layout,List.map_cons,head] at *
    rw [ih]

theorem tailResolve (ok : Verify.verifyExpr env f x (.tailCall k xs cs σ w) = some y) :
    ∃ sig fs, Verify.resolve env x σ k = some (sig,fs) ∧ layout sig.retVals = layout f.retVals := by
  rw [Verify.verifyExpr,Verify.tail] at ok
  case x_2 => rintro id rfl; cases ok
  obtain ⟨⟨sig,fs⟩,resolve,ok⟩ := option_bind_some ok
  iterate 7 obtain ⟨_,_,ok⟩ := option_bind_some ok
  obtain ⟨_,g,_⟩ := option_bind_some ok
  have eq := congrArg layout (of_decide_eq_true (guarded g))
  rw [layoutSubst,layoutSubst] at eq
  exact ⟨_,_,resolve,eq.symm⟩

theorem Fits.convert {qs : ValPorts} (fit : Fits ps vs)
    (same : layout (ps.map Prod.snd) = layout (qs.map Prod.snd)) : Fits qs vs := by
  induction ps generalizing qs vs with
  | nil => cases qs <;> cases same; exact fit
  | cons p ps ih =>
    cases qs with
    | nil => cases same
    | cons q qs =>
      cases vs with
      | nil => contradiction
      | cons a vs =>
        simp only [layout,List.map_cons,List.cons.injEq] at same
        obtain ⟨head,more⟩ := fit
        refine ⟨?_,ih more same.2⟩
        change (if p.2.isZeroSlot then _ else _) at head
        rw [same.1] at head
        exact head

theorem returnFits (trace : Traced env f c x r.expr) (words : WordEnv r v)
    (aliases : Aliases c r) (rep : Represents c v r xs)
    (pc : r.expr = .ret xs cs w) (ok : Verify.verifyExpr env f x r.expr = some y)
    (read : RawMachine.values r xs = some vs)
    (same : layout (ps.map Prod.snd) = layout f.retVals) : Fits ps vs := by
  rw [pc,Verify.verifyExpr] at ok
  obtain ⟨_,act,_⟩ := option_bind_some ok
  obtain ⟨_,g,_⟩ := option_bind_some act
  have args := (Bool.and_eq_true .. |>.mp (guarded g)).2
  let qs := f.retVals.map fun ty => (0,ty)
  have eq : qs.map Prod.snd = f.retVals := by simp [qs,Function.comp_def]
  have live : LiveArgs c r xs := by
    intro i mem a hit nz
    have here := rep i mem a hit
    unfold represents at here
    split at here
    · assumption
    contradiction
  apply Fits.convert (ps := qs) _ (by rw [eq,same])
  exact (transferFits (w := w) trace words aliases live (by rw [eq]; exact args) read).1

theorem Parameters.live (params : Parameters c x ps y) (bound : Bound c x) :
    c.live (ps.map Prod.fst) = (ports ps).map Prod.fst := by
  have all := params.bounds.2
  obtain ⟨_,_,_,_,_,get⟩ := params
  suffices ∀ ps : ValPorts, (∀ j ∈ ps.map Prod.fst, x.vs.size ≤ j) →
      (∀ j ty, (j,ty) ∈ ps → c.ft.valTy j = some ty) →
      c.live (ps.map Prod.fst) = (ports ps).map Prod.fst from this ps all get
  intro ps
  induction ps with
  | nil => intros; rfl
  | cons p ps ih =>
    obtain ⟨j,ty⟩ := p
    intro all get
    have rest := ih (fun i m => all i (.tail _ m)) (fun i ty m => get i ty (.tail _ m))
    have live : c.runtime j = !ty.isZeroSlot := by simp [Ctx.runtime,get j ty (.head _)]
    have reg := bound.new (all j (.head _))
    cases zero : ty.isZeroSlot <;> simp [ports,Ctx.live,zero,live,reg] at rest ⊢ <;> exact rest

end LambekX86Proof.ValMach
