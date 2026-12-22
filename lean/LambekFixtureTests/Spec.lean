import LambekText.ReadProg
import LambekSpec.CodecBinTests
import LambekSpec.Passes.Tests
import LambekSpec.Passes.AlgOptTests
import LambekSpec.RichFacts

namespace LambekFixtureTests.Spec
open LambekSpec

namespace Binary

private def fixture (src : String) := (LambekText.parseLirt src).toOption.any CodecBinTests.roundTrip

#guard fixture (include_str "../../examples/m1/arena.lirt")
#guard fixture (include_str "../../examples/m1/array.lirt")
#guard fixture (include_str "../../examples/m1/bitops_mulhi.lirt")
#guard fixture (include_str "../../examples/m1/box.lirt")
#guard fixture (include_str "../../examples/m1/brand_scope.lirt")
#guard fixture (include_str "../../examples/m1/fib.lirt")
#guard fixture (include_str "../../examples/m1/option_box.lirt")
#guard fixture (include_str "../../examples/m1/ro_arena.lirt")
#guard fixture (include_str "../../examples/m1/stack_align32.lirt")
#guard fixture (include_str "../../examples/m1/vtable.lirt")
#guard fixture (include_str "../../examples/m1/wbox.lirt")
#guard fixture (include_str "../../examples/m1/wide_take_bytes.lirt")
#guard fixture (include_str "../../examples/m2/arc_poolro_4th.lirt")
#guard fixture (include_str "../../examples/m2/epoch_rcu.lirt")
#guard fixture (include_str "../../examples/m2/iriw_rel_acq.lirt")
#guard fixture (include_str "../../examples/m2/iriw_seqcst.lirt")
#guard fixture (include_str "../../examples/m2/mp_dep_fence.lirt")
#guard fixture (include_str "../../examples/m2/mp_rel_acq.lirt")
#guard fixture (include_str "../../examples/m2/sb_relaxed.lirt")
#guard fixture (include_str "../../examples/m2/sb_seqcst.lirt")
#guard fixture (include_str "../../examples/m2/stack_borrow_spawn.lirt")
#guard fixture (include_str "../../examples/m2_hw/epoch_rcu_hw.lirt")
#guard fixture (include_str "../../examples/m2_hw/mp_dep_hw.lirt")
#guard fixture (include_str "../../examples/m2_hw/sb_relaxed_hw.lirt")
#guard fixture (include_str "../../examples/m2_hw/sb_seqcst_hw.lirt")

end Binary

namespace Pipeline

open LambekSpec.Passes

private def fixture (src : String) := (LambekText.parseLirt src).toOption.any Tests.check

#guard fixture (include_str "../../examples/m1/fib.lirt")
#guard fixture (include_str "../../examples/m1/bitops_mulhi.lirt")
#guard fixture (include_str "../../examples/m1/wide_take_bytes.lirt")
#guard fixture (include_str "../../examples/m2/epoch_rcu.lirt")
#guard fixture (include_str "../../examples/m2/sb_seqcst.lirt")

private def dep := include_str "../../examples/m2/mp_dep_fence.lirt"
#guard fixture dep

-- The complete reader, including its relaxed load, acquire upgrade and
-- dependent pack opening, must survive byte for byte in the IR.
#guard (LambekText.parseLirt dep).toOption.any fun p => Option.isSome do
  let f ← p.lookupFunc? 1
  let .step (.effect (.atomicLoad (.ptr ..) .relaxed _ _ _ _ _ _ _ [r] _))
    (.step (.effect (.fence (.mem .acquire _) _ [src] [_])) _) := f.body | none
  guard (r == src)
  let ts ← collectProgTypes (optProg p)
  let .packSlot _ _ _ _ true _ ← (← ts.get 1).valTy r | none
  guard (decide ((optProg p).lookupFunc? 1 = some f))

#guard (LambekText.parseLirt dep).toOption.any fun p => decide (memOptProg p = p)

end Pipeline

namespace Algebra

open LambekSpec.Passes LambekSpec.Passes.AlgOptTests

private def check (p a q : Prog) (preserveReader : Bool) : Bool :=
  valid p && valid a && valid q && (!preserveReader ||
    decide (p.lookupFunc? 1 = a.lookupFunc? 1 ∧ p.lookupFunc? 1 = q.lookupFunc? 1))

private def fixture (src : String) (preserveReader := false) : Bool :=
  (LambekText.parseLirt src).toOption.any fun p =>
    check p (algOptProg p) (fullOptProg p) preserveReader

#guard fixture (include_str "../../examples/m1/fib.lirt")
#guard fixture (include_str "../../examples/m1/bitops_mulhi.lirt")
#guard fixture (include_str "../../examples/m1/wide_take_bytes.lirt")
#guard fixture (include_str "../../examples/m2/epoch_rcu.lirt")
#guard fixture (include_str "../../examples/m2/sb_seqcst.lirt")
#guard fixture (include_str "../../examples/m2/mp_dep_fence.lirt") true

def smoke (path : String) : IO Bool := do
  let p ← LambekText.readProgFile path
  let a := algOptProg p
  IO.println s!"{path} algebra changed {changed p a}"
  let q := fullOptProg p
  let ok := check p a q (path == "examples/m2/mp_dep_fence.lirt")
  IO.println s!"{path} ({p.funcs.length} functions) alg {changed p a}, full {changed p q}, verified {ok}"
  return ok && (decide (path ≠ "/tmp/zip.lirb") || p.funcs.length == 194)

def fixtures := ["examples/m1/fib.lirt","examples/m1/bitops_mulhi.lirt","examples/m1/wide_take_bytes.lirt",
  "examples/m2/epoch_rcu.lirt","examples/m2/sb_seqcst.lirt","examples/m2/mp_dep_fence.lirt","/tmp/zip.lirb"]

def main (args : List String) : IO UInt32 := do
  let mut ok := true
  for (label,pass) in regressions do
    if !pass then IO.println s!"FAILED {label}"
    ok := ok && pass
  IO.println s!"{regressions.length} regression groups, passed {ok}"
  for path in (if args.isEmpty then fixtures else args) do
    let pass ← smoke path
    ok := ok && pass
  return if ok then 0 else 1

end Algebra

namespace Facts

open LambekSpec.RichFacts LambekSpec.Verify

private def word : V := .bits (.int .u64)

private def parsed (src : String) := (LambekText.parseLirt src).toOption

-- Check the whole value table against the verifier, including erased witnesses.
private def fixture (src : String) (solo : Bool) : Option ProgFacts := do
  let p ← parsed src
  let pf ← extractProgFacts p
  let ts ← collectProgTypes p
  guard (pf.solo == solo && pf.noAddrObs == !p.usesAddrObs && pf.hasRec == p.hasRec)
  guard (pf.funcs.map FuncFacts.id == p.funcs.map Func.id)
  guard (p.funcs.all fun f => Option.isSome do
    let ff ← pf.lookupFunc? f.id
    let ft ← ts.get f.id
    guard (ff.valFacts.map Prod.fst == List.range f.numVals)
    guard (ff.valFacts.all fun (v,z) =>
      decide (ft.valTy v = some z.ty) && z.isDep == z.ty.isDep &&
        z.isNz == decide (z.ty = .nz) && z.isNz == ff.nzVals.contains v))
  return pf

private def mainFacts (src : String) := (fixture src true).bind (·.lookupFunc? 0)

#guard (mainFacts (include_str "../../examples/m1/fib.lirt")).any fun ff =>
  ff.nzVals == [7,8]
#guard (mainFacts (include_str "../../examples/m1/box.lirt")).any fun ff =>
  ff.nzVals == [2] && ff.alignFacts == [(4,8),(14,8)]
#guard (mainFacts (include_str "../../examples/m1/array.lirt")).any fun ff =>
  ff.nzVals == [6] && ff.alignFacts.contains (8,8)
#guard (mainFacts (include_str "../../examples/m1/ro_arena.lirt")).any fun ff =>
  ff.staticLoadPtrs.isEmpty && ff.roPoolPtrs == [32,34]
#guard (mainFacts (include_str "../../examples/m1/wide_take_bytes.lirt")).any fun ff =>
  ff.staticLoadPtrs.isEmpty && ff.roPoolPtrs == [53,58,59,60]
#guard (mainFacts (include_str "../../examples/m1/vtable.lirt")).any fun ff =>
  ff.staticLoadPtrs == [0,7,8] && ff.roPoolPtrs.isEmpty

private def mp := include_str "../../examples/m2/mp_dep_fence.lirt"
#guard (fixture mp false).any fun pf =>
  pf.funcs.map FuncFacts.depAtomicDsts == [[],[2]] &&
  (pf.lookupFunc? 1).any fun ff =>
    ff.noaliasParams.isEmpty && decide (ff.atomicFacts = [⟨2,true⟩]) &&
    (ff.valFacts.lookup 2).any (·.isDep) && (ff.valFacts.lookup 3).any (!·.isDep)

-- Both relaxed loads in epoch_rcu are scalar u64. The verifier binds bits,
-- so neither one has a pointer dependency to preserve.
#guard (fixture (include_str "../../examples/m2/epoch_rcu.lirt") false).any fun pf =>
  pf.funcs.map FuncFacts.depAtomicDsts == [[],[]] &&
  decide (pf.funcs.map FuncFacts.atomicFacts = [[⟨29,false⟩],[⟨5,false⟩]]) &&
  pf.funcs.all fun ff => ff.atomicFacts.all fun a =>
    (ff.valFacts.lookup a.dst).any fun z => decide (z.ty = word)
#guard (fixture (include_str "../../examples/m2/sb_seqcst.lirt") false).any fun pf =>
  pf.funcs.map FuncFacts.depAtomicDsts == [[],[]]
#guard (fixture (include_str "../../examples/m2/arc_poolro_4th.lirt") false).any fun pf =>
  (pf.lookupFunc? 1).any fun ff =>
    ff.noaliasParams.isEmpty && ff.readonlyPoolParams == [0] && ff.roPoolPtrs == [0,3] &&
    ff.staticLoadPtrs.isEmpty
#guard (fixture (include_str "../../examples/m2/stack_borrow_spawn.lirt") false).any fun pf =>
  pf.funcs.map FuncFacts.noaliasParams == [[],[0]]

-- Reuse the parsed reader's atomic pack and pool authority. The acquired
-- input, CAS old value and CAS success flag have three different roles.
private def casReader : Option FuncFacts := do
  let p ← parsed mp
  let f ← p.lookupFunc? 1
  let t := AtomicTy.ptr 0 [PoolRef.var 0]
  let reader := { f with
    quant := {f.quant with existsQuant := {}}
    retVals := [], numVals := 5, numPacks := 2
    body := .step (.effect (.atomicLoad t .acquire .system 0 1 1 0 (some 2) none [2] (some 0))) <|
      .step (.effect (.atomicCas t false .release .relaxed .system 0 1 [2] [2] [3] 4 1 0
        (some 2) none (some 1))) <| .ret [] [0,1,2] {} }
  let pf ← extractProgFacts {p with funcs := [reader], main := 1}
  pf.lookupFunc? 1

#guard casReader.any fun ff =>
  ff.depAtomicDsts == [3] && decide (ff.atomicFacts = [⟨2,false⟩,⟨3,true⟩])

end Facts

end LambekFixtureTests.Spec
