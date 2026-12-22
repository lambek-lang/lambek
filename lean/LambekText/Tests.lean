import LambekText.PrintLirt
import LambekText.ParseLirt

namespace LambekText.Tests
open LambekSpec

def roundTrip (p : Prog) (dn : DebugNames := {}) : Except String String := do
  let txt := printLirt p dn
  let q ← parseLirt txt
  unless q == p do
    throw s!"round-trip mismatch:\n--- LIRT ---\n{txt}\n--- GOT ---\n{printLirt q}\n--- EXP ---\n{printLirt p}"
  return txt

#guard (parseLirt "lirt v1 main &entry flags [rec extern]
extern E.clock sysv \"636c6f636b\" stack 0 () -> (u64)
fn fast &entry () -> ()
  () ret
end-fn").toOption.any fun p =>
  p.hasExtern && p.externs.length == 1 && (roundTrip p).isOk

def checkFile (path : System.FilePath) (dn : DebugNames := {}) : IO Unit := do
  let raw ← IO.FS.readFile path
  let p ← IO.ofExcept (parseLirt raw)
  let _ ← IO.ofExcept (roundTrip p dn)
  -- Also test with synthetic DebugNames on every func, val, and cap!
  let mut syn : DebugNames := dn
  for f in p.funcs do
    let mut fn : FuncNames := { name := s!"fn_named_{f.id}" }
    for v in [:f.numVals] do fn := fn.addVal v s!"v_r{v}"
    for c in [:f.numCaps] do fn := fn.addCap c s!"c_k{c}"
    syn := syn.addFunc f.id fn
  for (tid, _) in p.schema do syn := syn.addType tid s!"Rec_{tid}"
  for (pid, _) in p.packs do syn := syn.addPack pid s!"Pack_{pid}"
  for st in p.statics do syn := syn.addStatic st.id s!"Stat_{st.id}"
  for ex in p.externs do syn := syn.addExtern ex.id s!"Ext_{ex.id}"
  let _ ← IO.ofExcept (roundTrip p syn)

end LambekText.Tests
