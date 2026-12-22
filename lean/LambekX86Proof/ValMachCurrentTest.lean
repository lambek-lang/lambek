import LambekX86Proof.ValMachCurrentBranch

/-! Ordinary switches and scalar refinements use the same scheduling
and certified dispatch rule as pack and length elimination. -/
namespace LambekX86Proof.ValMach
open LambekSpec LambekBackend
open LambekBackend.ValMach (Ctx Cursor checkExpr)

variable {p : Prog} {types : RawProgTypes} {r : RawState}
  {c : Ctx} {x last : Verify.Ctx} {env : Verify.Env} {f : Func}
  {es : List Expr} {j d n : Nat} {q : NarrowCond}

theorem switchInfo (valid : Verify.verifyExpr env f x (.branch (.brSwitch j n) es) = some last)
    (shape : ∀ e ∈ es, ScalarTree e) : BranchInfo p c env f x last r (.brSwitch j n) es := by
  intro k y e get narrow
  obtain ⟨_,_,le,arms,loop,armTrace⟩ := switchCheck valid
  rw [RawMachine.narrow] at narrow
  obtain ⟨w,word,narrow⟩ := option_bind_some narrow
  cases narrow
  obtain ⟨mem,l,b,le',upper,good,loop',checkedAt⟩ :=
    (armsSize arms (fun e mem => (shape e mem).grows)).2 _ e get
  refine ⟨mem,l,b,upper,good,loop'.trans loop,fun ft tr => checkedAt ft (armTrace ft tr),
    rfl,rfl,?_,plainTest ⟨.switch (c.reg j) n,fun _ => rfl,?_⟩⟩
  · intro t u z b erased _ _ _ entry
    cases erased <;> cases entry <;> exact ⟨rfl,Batch.grow r t (Nat.le_trans le le')⟩
  intro v _ reads
  rw [condition,reads.word word]

theorem refineInfo (sh : Refine q j d)
    (safe : Safe p types r) (table : types.get r.funcId = some c.ft)
    (live : r.status = .running) (pc : r.expr = .branch q es)
    (valid : Verify.verifyExpr env f x (.branch q es) = some last)
    (shape : ∀ e ∈ es, ScalarTree e) : BranchInfo p c env f x last r q es := by
  intro k y e get nar
  have lt : j < x.vs.size := by
    have test := valid
    rw [Verify.verifyExpr] at test
    obtain ⟨⟨_,_⟩,nar,_⟩ := option_bind_some test
    obtain ⟨_,_,_,get,_⟩ := sh.binders nar
    exact valBound get
  obtain ⟨_,_,fresh,sz,arms,loop,armTrace⟩ := refineCheck sh valid
  obtain ⟨take,cond,test,pred⟩ := sh.predicate safe table live pc nar
  obtain ⟨mem,l,b,le,upper,good,loop',checkedAt⟩ :=
    (armsSize arms (fun e mem => (shape e mem).grows)).2 _ e get
  rw [sz] at le
  refine ⟨mem,l,b,upper,good,loop'.trans loop,fun ft tr => checkedAt ft (armTrace ft tr),
    take.id.1,take.id.2,?_,plainTest ⟨cond,fun u => test u _,fun v _ => pred v⟩⟩
  intro t u z b erased same _ _ entry
  obtain ⟨rfl,rfl⟩ := sh.entry entry
  refine ⟨rfl,?_⟩
  have grow : x.vs.size ≤ l.vs.size := Nat.le_trans (Nat.le_of_eq fresh.symm) (Nat.le_of_lt le)
  rcases take.change same with ⟨rfl,w,read,rfl⟩|⟨rfl,rfl⟩
  · change Batch x t r l (t.identity j d (nzTest q)) (refined t r d w)
    unfold refined
    cases rt : t.runtime d with
    | false =>
      rw [Ctx.identity,rt]
      exact Batch.proof (Nat.le_of_eq fresh.symm) le rt
    | true => exact Batch.copy fresh le rt lt read
  exact Batch.grow _ t grow

end LambekX86Proof.ValMach
