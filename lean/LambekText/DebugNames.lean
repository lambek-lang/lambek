import LambekSpec.Syntax

/-! Optional human-readable names for `LambekIR` declarations and binders.
Strictly outside the TCB: `.lirb` omits names, while `.lirt` uses
`DebugNames` when available and falls back cleanly to numeric IDs (`%0`, `@0`). -/

namespace LambekText
open LambekSpec

structure FuncNames where
  name : String := ""
  vals : Array (Nat × String) := #[]
  caps : Array (Nat × String) := #[]
  cells : Array (Nat × String) := #[]
  pools : Array (Nat × String) := #[]
  brands : Array (Nat × String) := #[]
  packs : Array (Nat × String) := #[]
  handles : Array (Nat × String) := #[]
  stacks : Array (Nat × String) := #[]
  pos : Array (Nat × String) := #[]
  shares : Array (Nat × String) := #[]
  joins : Array (Nat × String) := #[]
deriving Inhabited, Repr

structure DebugNames where
  funcs : Array (Nat × FuncNames) := #[]
  types : Array (Nat × String) := #[]
  packs : Array (Nat × String) := #[]
  sigs : Array (Nat × String) := #[]
  statics : Array (Nat × String) := #[]
  externs : Array (Nat × String) := #[]
deriving Inhabited, Repr

def lookupAssoc {α : Type} (xs : Array (Nat × α)) (k : Nat) : Option α :=
  (xs.find? fun p => p.1 == k).map Prod.snd

def DebugNames.funcNames (dn : DebugNames) (fid : FuncId) : FuncNames :=
  (lookupAssoc dn.funcs fid).getD {}

/-- Keep identifier characters safe for `.lirt` tokens (alphanumeric, `_`, `.`).
Never produce an all-digit identifier so names remain distinct from raw `Nat` IDs. -/
def sanitizeIdent (raw : String) : String :=
  let chars := raw.toList.map fun c =>
    if c.isAlphanum || c == '_' || c == '.' then c else '_'
  let cleaned := String.ofList chars
  let trimmed := cleaned.dropWhile (· == '.')
  let s := if trimmed.isEmpty then "v" else trimmed.toString
  if s.toList.all Char.isDigit then "v_" ++ s else s

def FuncNames.addVal (fn : FuncNames) (id : Nat) (raw : String) : FuncNames :=
  if raw.isEmpty then fn else { fn with vals := fn.vals.push (id, sanitizeIdent raw) }

def FuncNames.addCap (fn : FuncNames) (id : Nat) (raw : String) : FuncNames :=
  if raw.isEmpty then fn else { fn with caps := fn.caps.push (id, sanitizeIdent raw) }

def FuncNames.addCell (fn : FuncNames) (id : Nat) (raw : String) : FuncNames :=
  if raw.isEmpty then fn else { fn with cells := fn.cells.push (id, sanitizeIdent raw) }

def FuncNames.addPool (fn : FuncNames) (id : Nat) (raw : String) : FuncNames :=
  if raw.isEmpty then fn else { fn with pools := fn.pools.push (id, sanitizeIdent raw) }

def FuncNames.addPos (fn : FuncNames) (id : Nat) (raw : String) : FuncNames :=
  if raw.isEmpty then fn else { fn with pos := fn.pos.push (id, sanitizeIdent raw) }

def DebugNames.addFunc (dn : DebugNames) (id : Nat) (fn : FuncNames) : DebugNames :=
  { dn with funcs := dn.funcs.push (id, { fn with name := if fn.name.isEmpty then "" else sanitizeIdent fn.name }) }

def DebugNames.addType (dn : DebugNames) (id : Nat) (raw : String) : DebugNames :=
  if raw.isEmpty then dn else { dn with types := dn.types.push (id, sanitizeIdent raw) }

def DebugNames.addPack (dn : DebugNames) (id : Nat) (raw : String) : DebugNames :=
  if raw.isEmpty then dn else { dn with packs := dn.packs.push (id, sanitizeIdent raw) }

def DebugNames.addStatic (dn : DebugNames) (id : Nat) (raw : String) : DebugNames :=
  if raw.isEmpty then dn else { dn with statics := dn.statics.push (id, sanitizeIdent raw) }

def DebugNames.addExtern (dn : DebugNames) (id : Nat) (raw : String) : DebugNames :=
  if raw.isEmpty then dn else { dn with externs := dn.externs.push (id, sanitizeIdent raw) }

end LambekText
