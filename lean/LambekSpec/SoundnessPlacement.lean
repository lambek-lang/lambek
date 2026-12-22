import LambekSpec.Soundness
import LambekSpec.ProvInv

/-! Concurrent placement independence for closed entries (Proposition 6.7). -/
namespace LambekSpec

private theorem verifiedIndex {p : Prog} (verified : verifyProg p = .ok ()) :
    ∃ env, Verify.index p = some env := by
  cases idx : Verify.index p with
  | none => rw [verifyProg, idx] at verified; cases verified
  | some env => exact ⟨env, rfl⟩

private theorem stepWf {p : Prog} {types : ProgTypes}
    {mmio : MmioOracle} {ext : ExternOracle} {limit : Nat}
    (col : collectProgTypes p = some types) (no : p.hasExtern = false)
    (s : ConcState) (c : SchedChoice) (u : ConcState) (ev : ConcEvent)
    (wf : ConcStateWf p types s) (run : s.status = .running)
    (step : stepConc p types mmio ext limit s c = .ok u ev)
    (still : u.status = .running) : ConcStateWf p types u := by
  obtain ⟨_, _, result, wf'⟩ := stepConc_sound (mmio := mmio) (ext := ext) (limit := limit)
    wf (ExternContract.closed no) (stepConc_admissible_of_ok col run step still)
  cases step.symm.trans result
  exact wf'

theorem placement_independent {p : Prog} {types : ProgTypes} {f : Func}
    {s t : ConcState} {code start₁ start₂ cs ds}
    {mmio : MmioOracle} {ext : ExternOracle} {limit : Nat}
    (verified : verifyProg p = .ok ()) (col : collectProgTypes p = some types)
    (main : p.lookupFunc? p.main = some f)
    (quant : f.quant = {}) (vals : f.paramVals = []) (caps : f.paramCaps = [])
    (addr : p.usesAddrObs = false) (no : p.hasExtern = false)
    (left : initConcState p [] code start₁ = some s)
    (right : initConcState p [] code start₂ = some t)
    (codeOk : CodeAddrsOk p s.heap.raw.codeAddrs)
    (comp : Placement.Along p types mmio ext limit (AllocCompat p.wordWidth) s t cs ds) :
    let a := runSteps p types mmio ext limit s cs
    let b := runSteps p types mmio ext limit t ds
    PlacementSim p a b ∧ a.outcome = b.outcome := by
  obtain ⟨_, idx⟩ := verifiedIndex verified
  exact Prov.placement_independent_of_unary verified col idx main quant vals caps addr no
    left right codeOk comp (stepWf col no) (stepProvUnary verified col idx no)

theorem placement_independent_sync {p : Prog} {types : ProgTypes} {f : Func}
    {s t : ConcState} {code start₁ start₂ cs ds}
    {mmio : MmioOracle} {ext : ExternOracle} {limit : Nat}
    (verified : verifyProg p = .ok ()) (col : collectProgTypes p = some types)
    (main : p.lookupFunc? p.main = some f)
    (quant : f.quant = {}) (vals : f.paramVals = []) (caps : f.paramCaps = [(0, .effect .sync)])
    (addr : p.usesAddrObs = false) (no : p.hasExtern = false)
    (left : initConcState p [] code start₁ = some s)
    (right : initConcState p [] code start₂ = some t)
    (codeOk : CodeAddrsOk p s.heap.raw.codeAddrs)
    (comp : Placement.Along p types mmio ext limit (AllocCompat p.wordWidth) s t cs ds) :
    let a := runSteps p types mmio ext limit s cs
    let b := runSteps p types mmio ext limit t ds
    PlacementSim p a b ∧ a.outcome = b.outcome := by
  obtain ⟨_, idx⟩ := verifiedIndex verified
  exact Prov.placement_independent_sync_of_unary verified col idx main quant vals caps addr no
    left right codeOk comp (stepWf col no) (stepProvUnary verified col idx no)

theorem placement_independent_outcomes {p : Prog} {types : ProgTypes} {f : Func}
    {s t : ConcState} {code start₁ start₂ cs ds}
    {mmio : MmioOracle} {ext : ExternOracle} {limit : Nat}
    (verified : verifyProg p = .ok ()) (col : collectProgTypes p = some types)
    (main : p.lookupFunc? p.main = some f)
    (quant : f.quant = {}) (vals : f.paramVals = []) (caps : f.paramCaps = [])
    (addr : p.usesAddrObs = false) (no : p.hasExtern = false)
    (left : initConcState p [] code start₁ = some s)
    (right : initConcState p [] code start₂ = some t)
    (codeOk : CodeAddrsOk p s.heap.raw.codeAddrs)
    (comp : Placement.Along p types mmio ext limit (AllocCompat p.wordWidth) s t cs ds) :
    OutcomesEquiv (fun o => (runSteps p types mmio ext limit s cs).outcome = some o)
      (fun o => (runSteps p types mmio ext limit t ds).outcome = some o) := by
  intro o
  rw [(placement_independent verified col main quant vals caps addr no left right codeOk comp).2]

theorem placement_independent_sync_outcomes {p : Prog} {types : ProgTypes} {f : Func}
    {s t : ConcState} {code start₁ start₂ cs ds}
    {mmio : MmioOracle} {ext : ExternOracle} {limit : Nat}
    (verified : verifyProg p = .ok ()) (col : collectProgTypes p = some types)
    (main : p.lookupFunc? p.main = some f)
    (quant : f.quant = {}) (vals : f.paramVals = []) (caps : f.paramCaps = [(0, .effect .sync)])
    (addr : p.usesAddrObs = false) (no : p.hasExtern = false)
    (left : initConcState p [] code start₁ = some s)
    (right : initConcState p [] code start₂ = some t)
    (codeOk : CodeAddrsOk p s.heap.raw.codeAddrs)
    (comp : Placement.Along p types mmio ext limit (AllocCompat p.wordWidth) s t cs ds) :
    OutcomesEquiv (fun o => (runSteps p types mmio ext limit s cs).outcome = some o)
      (fun o => (runSteps p types mmio ext limit t ds).outcome = some o) := by
  intro o
  rw [(placement_independent_sync verified col main quant vals caps addr no left right codeOk comp).2]

end LambekSpec
