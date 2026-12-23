import LambekLang.Parser
import LambekSpec.Verify

/-! Resolve the declaration tables before elaborating function bodies. The
    three pool alphabets share a type reader, but have separate scopes. -/
namespace LambekLang.Data
open LambekSpec
open Ast (Tokens Quant)

def require (x : Option α) (msg : String) : Result α := do
  let some a := x | throw msg
  return a

def number (s : String) := require s.toNat? s!"expected natural number, got {s}"

def single : Tokens → Result String
  | [x] => pure x
  | ts => throw s!"expected a single name or index, got {ts}"

def indexOf (xs : List String) (s : String) : Result Nat :=
  require (xs.idxOf? s) s!"unknown name {s}"

def armIndex (xs : List String) (s : String) : Result Nat := do
  if let some i := s.toNat? then
    if i >= xs.length then throw s!"invalid arm index {s}"
    return i
  indexOf xs s

def width : String → Result IntWidth
  | "U8" => pure .u8 | "U16" => pure .u16 | "U32" => pure .u32 | "U64" => pure .u64
  | s => throw s!"invalid width {s}"

def ordered (d : Ast.Layout) := d.arms.mergeSort fun a b => a.tag <= b.tag
def sortedFields (a : Ast.LayoutArm) := a.fields.mergeSort fun x y => x.2.1 <= y.2.1

def distinct (xs : List String) : Result Unit := do
  unless Verify.distinctNames xs do throw s!"duplicate or empty binder in {xs}"

def namesOf (qs : Quant) (sort : String) := (qs.filter (·.2 == sort)).map Prod.fst

def nominal (qs : Quant) : Result NomQuant := do
  distinct (qs.map Prod.fst)
  for (_,s) in qs do
    unless ["Cell","Pool","Pos","Pack","Handle"].contains s do throw s!"invalid nominal sort {s}"
  let ids := fun s => List.range (namesOf qs s).length
  return ⟨ids "Cell",ids "Pool",ids "Pack",ids "Handle",ids "Pos"⟩

def poolParams (qs : Quant) : Result (List String) := do
  distinct (qs.map Prod.fst)
  unless qs.all (·.2 == "Pool") do throw "expected Pool parameter"
  return qs.map Prod.fst

structure Tables where
  src : Ast.Module
  packs : PackTable := []
  reps : Verify.Reps := .nil

structure Types (P : Type) where
  tables : Tables
  pool : String → Result P
  noms : Quant := []

def declPool (ps : List String) (s : String) : Result DeclPool := do
  if s == "static" then return .static
  return .param (← indexOf ps s)

def refPool (q : Quant) (s : String) : Result PoolRef := do
  if s == "static" then return .static
  return .var (← indexOf (namesOf q "Pool") s)

def position (q : Quant) (ts : Tokens) : Result PosExpr := do
  let x :: rest := ts | throw "expected position"
  let p := PosExpr.var (← indexOf (namesOf q "Pos") x)
  match rest with
  | [] => return p
  | ["+",n] => return p.shift (← number n)
  | _ => throw s!"invalid offset {ts}"

def bounds (q : Quant) (ts : Tokens) : Result (PosExpr × PosExpr) := do
  let [l,h] := ts.splitOn ".." | throw s!"expected lo..hi, got {ts}"
  return (← position q l, ← position q h)

def elem (e : Types P) (t : Ast.Ty) : Result (ElemTy P) := do
  match t with
  | .u8 => return .bits (.int .u8)
  | .u16 => return .bits (.int .u16)
  | .u32 => return .bits (.int .u32)
  | .u64 => return .bits (.int .u64)
  | .named "Byte" => return .bits (.int .u8) true
  | .named n | .applied n _ =>
    let args := match t with | .applied _ ts => comma ts | _ => []
    let ps ← args.mapM fun g => do e.pool (← single g)
    let m := e.tables.src
    if let some k := (m.layouts.map (·.name)).idxOf? n then return .data k ps
    let k ← indexOf (m.packs.map (·.name)) n
    let row ← require (e.tables.reps.get k) s!"pack {n} has no storage representation"
    return .pack k ps (row.toList.map Verify.Slot.rep)
  | _ => throw s!"invalid element type {repr t}"

def valTy (e : Types P) (t : Ast.Ty) : Result (ValTy P) := do
  let q := e.noms
  match t with
  | .u8 => return .bits (.int .u8)
  | .u16 => return .bits (.int .u16)
  | .u32 => return .bits (.int .u32)
  | .u64 | .bool => return .bits (.int .u64)
  | .named "NzU64" => return .nz
  | .applied head ts =>
    match head.splitOn "@", comma ts with
    | ["FnPtr"], [[s]] => return .fnPtr (← indexOf (e.tables.src.sigs.map (·.name)) s)
    | ["Ptr",owner], [el,r] =>
      let o ← match (namesOf q "Cell").idxOf? owner with
        | some i => pure (Owner.cell i)
        | none => do pure (.pool (← e.pool owner))
      let (l,h) ← bounds q r
      return .ptr (← elem e (← ty el)) o l h
    | ["Align",c], [p,[a]] | ["Align"], [[c],p,[a]] =>
      return .align (← indexOf (namesOf q "Cell") c) (← position q p) (← number a)
    | ["EqPos"], [r] | ["LtPos"], [r] =>
      let (l,h) ← bounds q r
      return if head == "EqPos" then .eqPos l h else .ltPos l h
    | ["EqPos"], [a,b] | ["LtPos"], [a,b] =>
      let l ← position q a
      let h ← position q b
      return if head == "EqPos" then .eqPos l h else .ltPos l h
    | [kind], [[s],r] =>
      let (l,h) ← bounds q r
      let n ← number s
      match kind with
      | "Len" => return .len n l h
      | "Idx" => return .idx n l h
      | "Cut" => return .cut n l h
      | "IsOne" => return .isOne n l h
      | _ => throw s!"unknown value type {head}"
    | _, _ => throw s!"invalid value type {head} {ts}"
  | _ => throw s!"unknown runtime type {repr t}"

def permission : String → Result MemPerm
  | "Unique" => pure Verify.full
  | "Uninit" => pure .uninit
  | "Imm" => pure (.read .imm)
  | x => throw s!"invalid permission {x}"

def capTy (e : Types P) (ts : Tokens) : Result (CapTy P) := do
  if ts == ["IoWait"] then return .effect .io
  let h :: "[" :: rest := ts | throw s!"expected capability, got {ts}"
  unless rest.getLast? == some "]" do throw "missing ]"
  let [kind,c] := h.splitOn "@" | throw s!"expected owner in {h}"
  let body := rest.dropLast
  if kind == "Pool" || kind == "PoolRo" then
    let r ← e.pool c
    let perm ← match body with
      | ["1"] => pure (ReadPerm.share .one)
      | ["Imm"] => pure .imm
      | _ => throw "expected 1 or Imm"
    return .poolCap r perm (if kind == "Pool" then .rw else .ro true)
  let i ← indexOf (namesOf e.noms "Cell") c
  match kind,body with
  | "Base",r =>
    let (l,h) ← bounds e.noms r
    return .base i l h
  | "Memory",mode :: ";" :: rest =>
    let [el,r] := comma rest | throw "expected element and range"
    let (l,h) ← bounds e.noms r
    return .mem (← elem e (← ty el)) i l h (← permission mode)
  | _, _ => throw s!"invalid capability {ts}"

def capFields (e : Types P) (ts : Tokens) : Result (List (String × CapTy P)) := do
  if ts == ["(",")"] || ts == ["Unit"] then return []
  let cs ← (comma ts).mapM fun
    | x :: ":" :: t => do return (← ident x, ← capTy e t)
    | g => throw s!"expected named capability, got {g}"
  distinct (cs.map Prod.fst)
  return cs

private def pack (t : Tables) (p : Ast.Pack) : Result PackDecl := do
  let ps ← poolParams p.pools
  let disc ← match p.disc with
    | ["unit"] => pure PackDisc.unit
    | ["tag"] => pure .tag
    | ["niche_null","(",n,")"] => do pure (.nicheNull (← number n))
    | ["niche_zero","(",n,")"] => do pure (.nicheZero (← number n))
    | _ => throw s!"invalid pack discriminant {p.disc}"
  distinct (p.arms.map (·.name))
  let arms ← p.arms.mapM fun a => do
    let q ← nominal a.quant
    distinct (ps ++ a.quant.map Prod.fst)
    distinct ((a.vals ++ a.zero).map Prod.fst)
    if p.copy && !a.caps.isEmpty then throw "copy pack cannot hide capabilities"
    let pool := fun s => do
      if let some i := (namesOf a.quant "Pool").idxOf? s then return PackPool.local i
      return (← declPool ps s).toPackPool
    let e : Types PackPool := ⟨t,pool,a.quant⟩
    return PackArm.mk q (← a.vals.mapM (valTy e ·.2)) (← a.zero.mapM (valTy e ·.2))
      ((← capFields e a.caps).map Prod.snd)
  return ⟨ps.length,disc,p.slots,arms,p.send,p.sync⟩

private def discSpec (ts : Tokens) : Result DiscSpec := do
  if ts == ["unit"] then return .unit
  let kind :: off :: rest := ts | throw "invalid layout discriminant"
  unless off.startsWith "@" do throw "expected discriminant offset"
  let i ← number (off.drop 1).toString
  match kind, rest with
  | "tag", [":",w] => return .tag i (← width w)
  | "niche_zero", [] => return .nicheZero i
  | _, _ => throw "invalid layout discriminant"

/-- Pads are the ordered complement of the occupied half-open intervals.
    A niche occupies bytes only in the empty arm. -/
private def layoutArm (e : Types DeclPool) (sc : Schema) (d : Ast.Layout) (disc : DiscSpec)
    (a : Ast.LayoutArm) : Result ArmLayout := do
  distinct (a.fields.map Prod.fst)
  let mut fields := #[]
  let mut ranges := #[]
  for (x,off,t) in sortedFields a do
    let el ← elem e t
    let n ← require (el.byteSize? .w64 sc) "unknown field size"
    let k ← require (el.align? .w64 sc) "unknown field alignment"
    unless k > 0 && off % k == 0 && d.align % k == 0 do throw s!"misaligned field {x}"
    fields := fields.push (FieldLayout.mk off el)
    ranges := ranges.push (off,n)
  let dr := Verify.discRange .w64 disc a.tag
  if dr.2 != 0 then ranges := ranges.push dr
  let mut pos := 0
  let mut pads := #[]
  for (off,n) in ranges.toList.mergeSort (fun a b => a.1 <= b.1) do
    if off < pos || n == 0 || off+n > d.size then throw s!"overlap or invalid range at {off}"
    if pos < off then pads := pads.push (pos,off-pos)
    pos := off+n
  if pos < d.size then pads := pads.push (pos,d.size-pos)
  return ⟨fields.toList,pads.toList⟩

private def schema (t : Tables) : Result Schema := do
  let headers ← t.src.layouts.zipIdx.mapM fun (d,i) => do
    let ps ← poolParams d.pools
    unless Verify.pow2 d.align && d.size > 0 && d.size % d.align == 0 do
      throw s!"invalid size or alignment for {d.name}"
    return (i,ContainerLayout.mk d.size d.align (← discSpec d.disc) [] ps.length)
  (headers.zip t.src.layouts).mapM fun ((i,h),d) => do
    let arms := ordered d
    unless arms.map (·.tag) == List.range arms.length do throw "expected consecutive tags from zero"
    if d.disc != ["unit"] then distinct (arms.map (·.name))
    let e : Types DeclPool := ⟨t,declPool (d.pools.map Prod.fst),[]⟩
    let arms ← (arms.mapM (layoutArm e headers d h.disc)).mapError (d.name ++ ": " ++ ·)
    return (i,{ h with arms })

def signature (t : Tables) (s : Ast.Signature) : Result (FuncSig × List String) := do
  let q ← nominal s.quant
  let e : Types PoolRef := ⟨t,refPool s.quant,s.quant⟩
  distinct (s.params.map Prod.fst)
  let (lhs,rhs) ← match s.caps.splitOn "->" with
    | [l,r] => pure (l,r)
    | [lr] => pure (lr,lr)
    | _ => throw "invalid signature capability rail"
  let ins ← capFields e lhs
  let outs ← if rhs == ["(",")"] || rhs == ["Unit"] then pure [] else
    (comma rhs).mapM fun
      | [x] => require (ins.lookup x) s!"unknown output capability {x}"
      | x :: ":" :: ts => do discard (ident x); capTy e ts
      | _ => throw "invalid output capability"
  let rs := if s.results == [.unit] then [] else s.results
  let quant : FuncQuant := { forallNoms := q.toNomSet, forallPos := q.pos }
  return (⟨quant,← s.params.mapM (valTy e ·.2),ins.map Prod.snd,← rs.mapM (valTy e),outs⟩,
          ins.map Prod.fst)

private def hexDigit (c : Char) : Result Nat := do
  if c.isDigit then return c.toNat - '0'.toNat
  if 'a' <= c.toLower && c.toLower <= 'f' then return c.toLower.toNat - 'a'.toNat + 10
  throw "invalid hex digit"

private def bytes : List Char → Result (List UInt8)
  | [] => pure []
  | a::b::cs => do return ((← hexDigit a)*16 + (← hexDigit b)).toUInt8 :: (← bytes cs)
  | _ => throw "odd hex byte string"

private def reloc (m : Ast.Module) : Tokens → Result StaticReloc
  | ["fn_ptr","(",i,",",f,")"] => do return .fnPtr (← number i) (← indexOf (m.funcs.map (·.name)) f)
  | ["static_ptr","(",i,",",s,",",off,")"] => do
    return .staticPtr (← number i) (← indexOf (m.statics.map (·.name)) s) (← number off)
  | ts => throw s!"invalid relocation {ts}"

def declarations (m : Ast.Module) (main : Nat) : Result (Tables × Prog) := do
  distinct (m.layouts.map (·.name) ++ m.packs.map (·.name))
  distinct (m.sigs.map (·.name))
  distinct (m.statics.map (·.name))
  distinct (m.funcs.map (·.name) ++ m.externs.map (·.sig.name))
  let mut t : Tables := { src := m }
  for (p,i) in m.packs.zipIdx do
    let pd ← (pack t p).mapError (p.name ++ ": " ++ ·)
    let reps := match Verify.storage pd t.reps with
      | some rs => t.reps.put i rs.toArray
      | none => t.reps
    t := { t with packs := t.packs ++ [(i,pd)], reps }
  let sigs ← m.sigs.zipIdx.mapM fun (s,i) => do return (i,(← signature t s).1)
  let statics ← m.statics.zipIdx.mapM fun (s,i) => do
    return StaticDecl.mk i s.align (← elem ⟨t,declPool [],[]⟩ s.elem) (← bytes s.hex.toList)
      (← s.relocs.mapM (reloc m))
  let externs ← m.externs.zipIdx.mapM fun (d,i) => do
    return ExternDecl.mk i (if d.cc == "bare" then .bare else .sysv) d.sig.name
      (← signature t d.sig).1 d.stack
  return (t,{ schema := ← schema t, packs := t.packs, sigs, statics, externs, funcs := [],
              main, hasExtern := !externs.isEmpty })

end LambekLang.Data
