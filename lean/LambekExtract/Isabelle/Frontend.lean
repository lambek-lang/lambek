import LambekExtract.Isabelle.Anf
import LambekExtract.IRBuilder
import LambekSpec.Passes.OptPipeline

namespace LambekExtract
open Isabelle

/-- An explicit target also works for an open export whose entries list is empty. -/
private def mapThingol (src : String) (entry? : Option String)
    (finish : FoProg → Except String α) : Except String (List (Lean.Name × α)) := do
  let p ← Thingol.decode (← Sexp.parse src)
  let entries ← match entry? with
    | some n => pure [n]
    | none => p.entries.mapM fun
      | .const n => pure n
      | sym => throw s!"expected an entry constant, got {repr sym}"
  if entries.isEmpty then throw "Thingol export has no entries"
  entries.mapM fun n => do
    let lower : Except String α := do
      let (ts,fs) ← Mono.specialize p n
      finish (← Anf.program ts fs)
    return (n.toName,← lower.mapError fun msg => s!"{n}: {msg}")

def extractThingol (src : String) (entry? : Option String) :
    Except String (List (Lean.Name × FoProg)) :=
  mapThingol src entry? fun prog => do
    Linear.checkProg prog
    return prog

def extractThingolSingle (src : String) (entry : String) : Except String FoProg := do
  let [(_,prog)] ← extractThingol src (some entry) | throw "expected a single entry"
  return prog

/-- Shared by the Lean and Thingol frontends. The builder checks ownership
and verifies the IR. Recheck it after optimization. -/
def buildVerifiedProgWithNames (prog : FoProg) (opt : Bool) (ww : LambekSpec.WordWidth := .w64) :
    Except String (LambekSpec.Prog × LambekText.DebugNames) := do
  let (ir, names) ← buildProgWithNames prog (← computeLayouts prog.adts false ww) none ww
  if !opt then return (ir, names)
  let optimized := LambekSpec.Passes.fullOptProg ir
  LambekSpec.verifyProg optimized
  return (optimized, names)

def buildVerifiedProg (prog : FoProg) (opt : Bool) (ww : LambekSpec.WordWidth := .w64) :
    Except String LambekSpec.Prog :=
  (buildVerifiedProgWithNames prog opt ww).map Prod.fst

def buildThingolProgsWithNames (src : String) (entry? : Option String) (opt : Bool) :
    Except String (List (Lean.Name × LambekSpec.Prog × LambekText.DebugNames)) :=
  mapThingol src entry? (buildVerifiedProgWithNames · opt)

def buildThingolProgs (src : String) (entry? : Option String) (opt : Bool) :
    Except String (List (Lean.Name × LambekSpec.Prog)) :=
  mapThingol src entry? (buildVerifiedProg · opt)

def buildThingolProg (src : String) (entry : String) (opt : Bool := false) :
    Except String LambekSpec.Prog := do
  let [(_,prog)] ← buildThingolProgs src (some entry) opt | throw "expected a single entry"
  return prog

end LambekExtract
