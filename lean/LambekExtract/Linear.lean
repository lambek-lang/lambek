import LambekExtract.Model
import Std.Data.HashMap.Basic

namespace LambekExtract.Linear

partial def isLinearTy (adts : Array FoAdt) : FoTy → Bool
  | .handle k => k.owned
  | .adt i => adts[i]?.any fun a => a.ctors.any fun c => c.fields.any (isLinearTy adts)
  | _ => false

def isBorrow (n : Lean.Name) : Bool :=
  match handleKind? n.getPrefix with
  | some .roMap => n.getString! == "asRoBytes"
  | some .sharedCounter => false
  | some .linBuf | some .linU16Buf =>
    if ["readSimd128","readSimd256","readSimd128x4","readSimd256x2"].contains n.getString! then true
    else if n.getPrefix == `LambekStd.LinU16Buf then ["len","get"].contains n.getString!
    else ["len","cap","spare","getByte","readU16LE","readU32LE","readU64LE"].contains n.getString!
  | some k => k.owned && (["len","get"].contains n.getString! ||
      (k.isVec && ["cap","spare"].contains n.getString!))
  | none => false

/-- One origin set per read-only field, in Layout's arm and field order.
Zero denotes a function-local deposit, one denotes static data and input
pools start at two. Empty sets describe absent sum fields. -/
abbrev Origins := List (List Nat)
abbrev Summaries := Std.HashMap Nat Origins

partial def arity (adts : Array FoAdt) : FoTy → Nat
  | .handle .roBytes => 1
  | .adt i => (adts[i]!.ctors.flatMap FoCtor.retained).map (arity adts) |>.sum
  | _ => 0

def offset (adts : Array FoAdt) (id arm field : Nat) : Nat :=
  let cs := adts[id]!.ctors
  (((cs.take arm).flatMap FoCtor.retained ++ cs[arm]!.retained.take field).map (arity adts)).sum

private def union (xs ys : Origins) : Origins :=
  xs.zipWith (fun a b => b.foldl (fun r i => if r.contains i then r else i::r) a) ys

private structure Scope where
  types : Std.HashMap Nat FoTy := {}
  origins : Std.HashMap Nat Origins := {}
  -- A live value is either intact or has a list of fields still owed.
  live : List (Nat × Option (List Nat)) := []
  opened : List Nat := []
  -- A worker has one distinguished counter share. This is the live
  -- variable holding it, directly or as the first field of a product.
  share : Option Nat := none
  slice : Option Nat := none

private structure Context where
  adts : Array FoAdt
  funcs : Std.HashMap Nat FoFunc
  summaries : Summaries
  ret : FoTy
  joins : List (Nat × List (Nat × FoTy)) := []

private abbrev M := Except String

private def Scope.bind (s : Scope) (ctx : Context) (i : Nat) (t : FoTy) (os : Origins) : Scope :=
  { s with types := s.types.insert i t, origins := s.origins.insert i os
           live := if isLinearTy ctx.adts t then (i,none)::s.live else s.live }

private def Scope.bindMany (s : Scope) (ctx : Context) (ps : List (Nat × FoTy))
    (os : Origins) : Scope := Id.run do
  let mut env := s
  let mut rest := os
  for (i,t) in ps do
    let n := arity ctx.adts t
    env := env.bind ctx i t (rest.take n)
    rest := rest.drop n
  return env

private def Scope.ty (s : Scope) (x : Nat) : M FoTy := do
  let some t := s.types[x]? | throw s!"unbound variable %{x}"
  return t

private def Scope.use (s : Scope) (ctx : Context) (label : String) (xs : List Nat)
    (borrow := false) : M Scope := do
  let mut seen := []
  let mut env := s
  for x in xs do
    unless isLinearTy ctx.adts (← s.ty x) do continue
    if seen.contains x then
      throw s!"{label}: linear variable aliased %{x} (aliasing / double-use)"
    seen := x :: seen
    unless s.live.lookup x == some none do
      throw s!"{label}: use after move of linear variable %{x}"
    unless borrow do env := { env with live := env.live.eraseP (·.1 == x) }
  return env

private def Scope.project (s : Scope) (ctx : Context) (id arm field x : Nat) (t : FoTy) :
    M Scope := do
  let some decl := ctx.adts[id]? | throw s!"proj: unknown record {id}"
  let [c] := decl.ctors | throw "proj: unpack sums via cases"
  if (← s.ty x) == .arena (.adt id) then
    unless arm == 0 && c.retained[field]? == some t do throw s!"invalid arena field %{x}.{field}"
    return s
  unless (← s.ty x) == .adt id && arm == 0 && c.retained[field]? == some t do
    throw s!"proj: invalid field %{x}.{field}"
  unless isLinearTy ctx.adts (.adt id) do return s
  unless isLinearTy ctx.adts t do
    unless (s.live.lookup x).isSome || s.opened.contains x do
      throw s!"proj: use after move of %{x}"
    return s
  let some state := s.live.lookup x | throw s!"proj: use after move of %{x}.{field}"
  let fields := state.getD (c.retained.zipIdx.filterMap fun (ty,i) =>
    if isLinearTy ctx.adts ty then some i else none)
  unless fields.contains field do throw s!"proj: double-use of %{x}.{field}"
  let rest := fields.erase field
  let other := s.live.eraseP (·.1 == x)
  return { s with opened := x :: s.opened
                  live := if rest.isEmpty then other else (x,some rest) :: other }

def product? (adts : Array FoAdt) (ty : FoTy) : Option (FoTy × FoTy) := do
  let .adt i := ty | none
  let a ← adts[i]?
  guard (a.name == `Prod)
  let [[x,y]] := a.ctors.map FoCtor.retained | none
  return (x,y)

def counterPayload? (adts : Array FoAdt) (ty : FoTy) : Option FoTy := do
  if ty == .handle .sharedCounter then return .erased
  let some (.handle .sharedCounter,t) := product? adts ty | none
  return t

def slicePayload? (adts : Array FoAdt) (ty : FoTy) : Option FoTy := do
  if ty == .handle .mutU64Slice then return .erased
  let some (.handle .mutU64Slice,t) := product? adts ty | none
  guard (!isLinearTy adts t)
  return t

private def sliceWorker (ctx : Context) (f : Nat) : M Unit := do
  let some worker := ctx.funcs[f]? | throw "unknown slice worker"
  unless worker.params.map Prod.snd == [.handle .mutU64Slice,.scalar .u64] &&
      worker.retTy == .handle .mutU64Slice do
    throw "expected MutU64Slice → UInt64 → MutU64Slice"

/-- Only the handle operand may be borrowed or destroyed. In particular
an unknown primitive cannot provide a way to discard a linear argument. -/
private def intrinsic (ctx : Context) (s : Scope) (n : Lean.Name) (xs : List Nat)
    (t : FoTy) : M Scope := do
  let env ← s.use ctx n.toString xs (isBorrow n)
  let ts ← xs.mapM s.ty
  let ns := n.getPrefix
  let op := n.getString!
  if ns == `LambekStd.SharedCounter && (op == "free" || op == "freeThen") &&
      s.share.isSome && xs.head? == s.share then throw "cannot free fractional SharedCounter"
  let mut owned := []
  if (handleKind? ns).any (·.owned) then
    let some kind := handleKind? ns | throw s!"{n}: unknown handle"
    if kind == .mutU64Slice then
      let sl := FoTy.handle .mutU64Slice
      let u := FoTy.scalar .u64
      unless s.slice.isSome && xs.head? == s.slice &&
          ((op == "len" && ts == [sl] && t == u) ||
           (op == "get" && ts == [sl,u] && t == u) ||
           ((op == "set" || op == "swap") && ts == [sl,u,u] && t == sl)) do
        throw s!"{n}: invalid scoped MutU64Slice operation"
      return env
    if kind == .roMap then
      unless ts == [.handle .roMap] && ((op == "close" && t == .scalar .u64) ||
          (op == "asRoBytes" && t == .handle .roBytes)) do throw s!"{n}: invalid map operation"
      return env
    if kind == .sharedCounter then
      let c := FoTy.handle .sharedCounter
      let u := FoTy.scalar .u64
      match op,ts with
      | "alloc",[init] =>
        let .adt i := t | throw "SharedCounter.alloc: expected Option"
        let some a := ctx.adts[i]? | throw "SharedCounter.alloc: missing Option"
        unless init == u && a.name == `Option && a.ctors.map FoCtor.retained == [[],[c]] do
          throw "SharedCounter.alloc: expected UInt64 → Option SharedCounter"
      | "fetchAdd",[x,d] =>
        unless x == c && d == u && product? ctx.adts t == some (c,u) do
          throw "SharedCounter.fetchAdd: invalid counter, delta or result"
      | "free",[x] | "freeThen",[x] =>
        unless x == c && t == .erased do throw s!"{n}: invalid free"
      | "freeThen",[x,y] =>
        unless x == c && y == t do throw s!"{n}: invalid forwarded value"
      | _,_ => throw s!"{n}: unknown counter operation or invalid arguments"
      return env
    if op != "alloc" then
      if ["readSimd128x4","readSimd256x2"].contains op then
        let wide := op == "readSimd256x2"
        let buf := FoTy.handle kind
        let token := if wide then [FoTy.handle (.feat .avx2)] else []
        let okRes := if wide then
            product? ctx.adts t == some (.simd256, .simd256)
          else match product? ctx.adts t with
            | some (t0, t1) =>
              product? ctx.adts t0 == some (.simd128, .simd128) &&
              product? ctx.adts t1 == some (.simd128, .simd128)
            | none => false
        unless kind == .linBuf && okRes && ts == token ++ [buf, .scalar .u64] do
          throw s!"{n}: invalid vector group access"
        return env
      if ["readSimd128","readSimd256","writeSimd128","writeSimd256"].contains op then
        let wide := op.endsWith "256"
        let vec := if wide then FoTy.simd256 else .simd128
        let buf := FoTy.handle kind
        let read := isBorrow n
        let index := if read || kind == .linU16Buf then [FoTy.scalar .u64] else []
        let token := if wide then [FoTy.handle (.feat .avx2)] else []
        unless (kind == .linBuf || kind == .linU16Buf) && t == (if read then vec else buf) &&
            ts == token ++ [buf] ++ index ++ (if read then [] else [vec]) do
          throw s!"{n}: invalid vector access"
        return env
      unless ts.head? == some (.handle kind) do throw s!"{n}: wrong buffer argument"
      if op == "swap" then
        unless kind == .linU64Buf && ts == [.handle kind,.scalar .u64,.scalar .u64] &&
            t == .handle kind do throw s!"{n}: invalid buffer swap"
        return env
      if kind == .linBuf && op == "fill" then
        unless ts == [.handle kind,.scalar .u8] && t == .handle kind do
          throw s!"{n}: invalid byte fill"
        return env
      if op == "freeThen" then
        unless ts.drop 1 == [t] || (t == .erased && ts.length == 1) do
          throw s!"{n}: result must match forwarded value"
        return env
      let updates := if kind == .linBuf then
          ["toRoBytes","clear","reserve","push","setByte","writeU16LE","writeU32LE","writeU64LE",
           "copyFromRo","extendWithin","writeStep","copyHist32","copyHist16"]
        else if kind.isVec then ["set","clear","truncate","reserve","push"]
        else ["set","fill"]
      unless isBorrow n || op == "free" || updates.contains op do
        throw s!"{n}: unknown ownership rule"
      owned := [0]
  else if ns == `LambekStd.Io then
    if ["readFd","writeFd","argv","getenv"].contains op then owned := [1]
    if op == "writeAllStdout" then owned := [0]
    for i in owned do
      unless ts[i]? == some (.handle .linBuf) do throw s!"{n}: expected LinBuf at argument {i}"
  for (ty,i) in ts.zipIdx do
    if isLinearTy ctx.adts ty && !owned.contains i then
      throw s!"{n}: unexpected linear argument %{xs[i]!}"
  return env

private def rhs (ctx : Context) (s : Scope) (t : FoTy) (r : FoRhs) : M (Scope × Origins) := do
  let origin := fun x => s.origins[x]?.getD []
  let blank : Origins := List.replicate (arity ctx.adts t) []
  match r with
  | .var x =>
    unless (← s.ty x) == t do throw s!"var: type mismatch moving %{x}"
    return (← s.use ctx "var" [x], origin x)
  | .ctor id k xs =>
    let env ← s.use ctx "ctor" xs
    let some c := ctx.adts[id]?.bind (·.ctors[k]?) | throw s!"ctor: unknown arm {id}.{k}"
    if t == .arena (.adt id) then
      unless (← xs.mapM s.ty) == c.retained do throw s!"arena ctor {c.name}: field type mismatch"
      return (env,[])
    unless t == .adt id && (← xs.mapM s.ty) == c.retained do
      throw s!"ctor {c.name}: field type mismatch"
    let os := xs.flatMap origin
    let start := offset ctx.adts id k 0
    return (env, blank.take start ++ os ++ blank.drop (start + os.length))
  | .proj id k i x =>
    let env ← s.project ctx id k i x t
    let os := (origin x).drop (offset ctx.adts id k i)
    return (env, os.take blank.length)
  | .withMutSlice f v a =>
    sliceWorker ctx f
    unless t == .handle .linU64Vec && (← [v,a].mapM s.ty) == [t,.scalar .u64] do
      throw "withMutSlice: invalid vector, argument or result"
    return (← s.use ctx "withMutSlice" [v],blank)
  | .forkJoin2Mut f x m a b =>
    sliceWorker ctx f
    let u := FoTy.scalar .u64
    unless t == .handle .mutU64Slice && (← [x,m,a,b].mapM s.ty) == [t,u,u,u] do
      throw "forkJoin2Mut: invalid slice, arguments or result"
    let env ← s.use ctx "forkJoin2Mut" [x]
    unless s.slice == some x do throw "forkJoin2Mut: expected active slice"
    return (env,blank)
  | .forkJoin2Work f a b d k l h l' h' =>
    let some worker := ctx.funcs[f]? | throw "forkJoin2Work: unknown worker"
    let r := FoTy.handle .roBytes
    let c := FoTy.handle .sharedCounter
    let u := FoTy.scalar .u64
    let some (x,y) := product? ctx.adts t | throw "forkJoin2Work: expected a product"
    unless (← [a,b,d,k,l,h,l',h'].mapM s.ty) == [r,r,r,c,u,u,u,u] &&
        worker.params.map Prod.snd == [r,r,r,c,u,u] &&
        product? ctx.adts worker.retTy == some (c,u) &&
        x == c && product? ctx.adts y == some (u,u) do
      throw "forkJoin2Work: invalid worker signature or result"
    return (← s.use ctx "forkJoin2Work" [k],blank)
  | .forkJoin2 f shared l h l' h' =>
    let some worker := ctx.funcs[f]? | throw "forkJoin2: unknown worker"
    let u := FoTy.scalar .u64
    let r := FoTy.handle .roBytes
    unless (← [shared,l,h,l',h'].mapM s.ty) == [r,u,u,u,u] &&
        worker.params.map Prod.snd == [r,u,u] && worker.retTy == u do
      throw "forkJoin2: expected RoBytes → UInt64 → UInt64 → UInt64"
    let .adt i := t | throw "forkJoin2: expected a pair"
    let some a := ctx.adts[i]? | throw "forkJoin2: missing product"
    unless a.name == `Prod && a.ctors.map FoCtor.retained == [[u,u]] do
      throw "forkJoin2: expected UInt64 × UInt64"
    return (s,blank)
  | .call f xs | .arenaMark f xs | .arenaCompact f xs =>
    let env ← s.use ctx s!"call {f}" xs
    let some callee := ctx.funcs[f]? | throw s!"call: unknown function {f}"
    unless (← xs.mapM s.ty) == callee.params.map Prod.snd && t == callee.retTy do
      throw s!"call {callee.origName}: signature mismatch"
    let args := xs.flatMap origin
    let os := ctx.summaries[f]?.getD blank
    return (env, os.map fun group =>
      (group.flatMap fun i => if i < 2 then [i] else args[i-2]?.getD []).eraseDups)
  | .staticBytes _ | .staticU16s _ | .staticU32s _ => return (s,[[1]])
  | .alignr imm a b =>
    unless t == .simd128 && (← s.ty a) == t && (← s.ty b) == t && 0 < imm && imm < 16 do
      throw "invalid alignr"
    return (s,blank)
  | .intrinsic n xs =>
    let env ← intrinsic ctx s n xs t
    if n == `LambekStd.LinBuf.toRoBytes || n == `LambekStd.RoMap.asRoBytes then return (env, [[0]])
    if n == `LambekStd.RoBytes.empty then return (env, [[1]])
    if n.getString! == "freeThen" then return (env,(xs.drop 1).flatMap origin)
    if t == .handle .roBytes then return (env,(xs.head?.map origin).getD blank)
    return (env,blank)
  | .lit _ | .erased =>
    if isLinearTy ctx.adts t then throw "literal or erased binding cannot produce a linear value"
    return (s,blank)

private structure Jump where
  id : Nat
  env : Scope
  args : Origins

private structure Exits where
  jumps : List Jump := []
  result : Origins := []
  workers : List Nat := []

private def Exits.merge (a b : Exits) : Exits :=
  ⟨a.jumps ++ b.jumps, if a.result.isEmpty then b.result else
    if b.result.isEmpty then a.result else union a.result b.result, a.workers ++ b.workers⟩

/-- Only ownership-preserving operations may forward the distinguished share.
Specialize ordinary callees transitively when the counter crosses a call. -/
private def forward (ctx : Context) (s : Scope) (v : Nat) (t : FoTy) (r : FoRhs) :
    M (Scope × Option Nat) := do
  let worker := match r with | .forkJoin2Work f .. => some f | _ => none
  let some k := s.share | return (s,worker)
  let moved := match r with
    | .var x | .proj _ _ 0 x | .forkJoin2Work _ _ _ _ x .. => k == x
    | .ctor _ _ xs | .call _ xs | .arenaMark _ xs | .arenaCompact _ xs | .intrinsic _ xs => xs.contains k
    | _ => false
  unless moved do return (s,worker)
  unless (counterPayload? ctx.adts t).isSome do
    throw "fractional SharedCounter must be returned directly or as the leading field"
  match r with
  | .ctor _ _ xs =>
    unless xs.head? == some k && (← s.ty k) == .handle .sharedCounter do
      throw "cannot hide fractional SharedCounter in a pack"
  | .call f _ | .arenaMark f _ | .arenaCompact f _ =>
    unless (← s.ty k) == .handle .sharedCounter do
      throw "unpack the threaded counter before passing it to a worker"
    return ({ s with share := some v },some f)
  | _ => pure ()
  return ({ s with share := some v },worker)

/-- The base LCNF for Array.mapMUnsafe and mapFinIdxMUnsafe erases
the two casts through Array PNonScalar at the end of the map. Only a
completed array crosses this boundary. Its caller supplies the result
element kind, while the loop still reads the original element kind. -/
def returnMatches (adts : Array FoAdt) (src dst : FoTy) : Bool :=
  if src == dst then true else
  match src,dst with
  | .arena (.array a), .arena (.array b) =>
    let opaqueElem := fun e => match e with
      | some (ArenaTy.adt i) => adts[i]?.any (·.name == `PNonScalar)
      | _ => false
    opaqueElem a || opaqueElem b
  | _,_ => false

private partial def check (ctx : Context) (s : Scope) : FoExpr → M Exits
  | .unreachable => return {}
  | .letVal v t r body => do
    let (env,os) ← rhs ctx s t r
    -- A slice binding must replace the unique live slice. This covers
    -- ordinary calls, projections, moves and the two scoped operations.
    let moved := s.slice.any fun k => (env.live.lookup k).isNone
    unless moved == (slicePayload? ctx.adts t).isSome do
      throw "cannot create or discard a scoped MutU64Slice"
    let env := if moved then { env with slice := some v } else env
    let (env,worker) ← forward ctx env v t r
    let env := env.bind ctx v t os
    let some f := worker | return ← check ctx env body
    let out ← check ctx env body
    return { out with workers := f :: out.workers }
  | .ret x => do
    if s.slice.any (· != x) then throw "must return the active MutU64Slice"
    if s.share.any (· != x) then throw "worker must return its fractional SharedCounter"
    let env ← s.use ctx "ret" [x]
    if let (v,_) :: _ := env.live then throw s!"ret: linear value leaked %{v}"
    let os := s.origins[x]?.getD []
    if os.any (·.contains 0) then throw s!"ret: escaping toRoBytes via %{x}"
    unless returnMatches ctx.adts (← s.ty x) ctx.ret do throw s!"ret: result type mismatch for %{x}"
    return { result := os }
  | .cases x t arms fallback => do
    unless (← s.ty x) == t do throw s!"cases: scrutinee type mismatch for %{x}"
    let env ← s.use ctx "cases" [x]
    let mut exits : Exits := {}
    let mut covered := []
    for .alt k ps body in arms do
      covered := k :: covered
      let mut os := []
      if let .adt id := t then
        let some c := ctx.adts[id]?.bind (·.ctors[k]?) | throw s!"cases: unknown arm {id}.{k}"
        unless c.retained == ps.map Prod.snd do
          throw s!"cases %{x}: missing fields in arm {k}"
        os := (s.origins[x]?.getD []).drop (offset ctx.adts id k 0)
      let env := if s.share == some x then { env with share := ps.head?.map Prod.fst } else env
      let env := if s.slice == some x then { env with slice := ps.head?.map Prod.fst } else env
      let arm ← check ctx (env.bindMany ctx ps os) body
      exits := exits.merge arm
    if let some body := fallback then
      let more ← check ctx env body
      if let .adt id := t then
        if ctx.adts[id]!.ctors.zipIdx.any (fun (c,i) =>
            !covered.contains i && c.retained.any (isLinearTy ctx.adts)) &&
            !(body matches .unreachable) then
          throw s!"cases default: linear value leaked %{x}, unpack the linear arm"
      exits := exits.merge more
    return exits
  | .jmp j xs => do
    let some ps := ctx.joins.lookup j | throw s!"jmp: unknown join {j}"
    unless (← xs.mapM s.ty) == ps.map Prod.snd do throw s!"jmp {j}: argument types differ"
    let env ← s.use ctx s!"jmp {j}" xs
    -- Rename a transferred share to the join's formal parameter.
    let share := env.share.map fun k => ((xs.zip ps).lookup k).map Prod.fst |>.getD k
    let slice := env.slice.map fun k => ((xs.zip ps).lookup k).map Prod.fst |>.getD k
    return { jumps := [⟨j,{ env with share, slice },xs.flatMap fun x => s.origins[x]?.getD []⟩] }
  | .letJp j ps target body => do
    let out ← check { ctx with joins := (j,ps)::ctx.joins } s body
    let (here,rest) := out.jumps.partition (·.id == j)
    let first :: others := here | return out
    let live := first.env.live
    for (x,_) in live do
      unless s.types.contains x do throw s!"jmp {j}: linear value leaked %{x}"
    for jump in others do
      unless jump.env.slice == first.env.slice do throw s!"jmp {j}: different slices"
      unless jump.env.share == first.env.share do throw s!"jmp {j}: different counter shares"
      unless jump.env.live.length == live.length &&
          live.all (fun e => jump.env.live.contains e) do
        throw s!"jmp {j}: unbalanced live linear variables {repr (live.map Prod.fst)} vs {repr (jump.env.live.map Prod.fst)}"
    let os := others.foldl (fun a b => union a b.args) first.args
    let opened := first.env.opened.filter fun x => s.types.contains x && others.all (·.env.opened.contains x)
    let env := { s with live, opened, share := first.env.share, slice := first.env.slice }
    return Exits.merge { out with jumps := rest } (← check ctx (env.bindMany ctx ps os) target)

/-- Returns discharge all obligations. Jumps discharge their arguments and
carry the same residual context on every incoming edge. Propagate read-only
origins and fractional worker signatures to a fixed point across calls. -/
def analyze (p : FoProg) : Except String Summaries := do
  -- Check each containment edge. Even an otherwise valid slice product
  -- cannot itself be a field of an enclosing record or sum.
  for (a,i) in p.adts.toList.zipIdx do
    for t in a.ctors.flatMap FoCtor.retained do
      if (slicePayload? p.adts t).isSome then
        unless t == .handle .mutU64Slice && (slicePayload? p.adts (.adt i)).isSome do
          throw "cannot pack MutU64Slice except as the leading field of a copyable payload product"
  let funcs := p.funcs.foldl (fun (m : Std.HashMap Nat FoFunc) f => m.insert f.id f) {}
  let mut summaries : Summaries := {}
  let mut workers := []
  repeat
    let mut changed := false
    for f in p.funcs do
      let ctx : Context := ⟨p.adts,funcs,summaries,f.retTy,[]⟩
      let n := (f.params.map fun (_,t) => arity p.adts t).sum
      let mut env := Scope.bindMany {} ctx f.params ((List.range' 2 n).map fun i => [i])
      let slices := f.params.filter fun (_,t) => (slicePayload? p.adts t).isSome
      match slices with
      | [] =>
        if (slicePayload? p.adts f.retTy).isSome then throw s!"{f.origName}: cannot create MutU64Slice"
      | [(x,.handle .mutU64Slice)] =>
        unless (slicePayload? p.adts f.retTy).isSome do throw s!"{f.origName}: MutU64Slice leaked"
        env := { env with slice := some x }
      | _ => throw s!"{f.origName}: expected at most one unpacked MutU64Slice parameter"
      if workers.contains f.id then
        let [(k,_)] := f.params.filter (·.2 == .handle .sharedCounter)
          | throw s!"{f.origName}: expected one shared counter parameter"
        env := { env with share := some k }
      let exits ← (check ctx env f.body).mapError fun msg => s!"{f.origName}: {msg}"
      for id in exits.workers do
        unless workers.contains id do
          workers := id :: workers
          changed := true
      let old := summaries[f.id]?.getD (List.replicate (arity p.adts f.retTy) [])
      let os := if exits.result.isEmpty then old else union old exits.result
      if os != old then changed := true
      summaries := summaries.insert f.id os
    unless changed do break
  return summaries

def checkProg (p : FoProg) : Except String Unit := discard (analyze p)

/-- Close the direct effect sites under calls, including recursive SCCs. -/
private def usesEffect (sync : Bool) (known : List Nat) : FoExpr → Bool
  | .letVal _ _ r k =>
    (match r with
     | .intrinsic n _ => if sync then n == `LambekStd.SharedCounter.fetchAdd
         else n == `LambekStd.RoMap.close || (n.getPrefix == `LambekStd.Io && n != `LambekStd.Io.errorCode)
     | .forkJoin2Mut f .. | .forkJoin2 f .. | .forkJoin2Work f .. => sync || known.contains f
     | .withMutSlice f .. | .call f _ | .arenaMark f _ | .arenaCompact f _ => known.contains f
     | _ => false) || usesEffect sync known k
  | .letJp _ _ a b => usesEffect sync known a || usesEffect sync known b
  | .cases _ _ arms d => (match d with
      | some b => usesEffect sync known b
      | none => false) || arms.attach.any fun
        | ⟨.alt _ _ b, _⟩ => usesEffect sync known b
  | _ => false
termination_by e => sizeOf e
decreasing_by
  all_goals simp_wf
  all_goals try omega
  rename_i h
  have := List.sizeOf_lt_of_mem h
  simp at this
  omega

private def effects (p : FoProg) (sync : Bool) : List Nat := Id.run do
  let mut known := []
  for _ in [:p.funcs.size] do
    let before := known.length
    for f in p.funcs do
      if !known.contains f.id && usesEffect sync known f.body then known := f.id :: known
    if before == known.length then break
  return known

def usesSync (p : FoProg) := effects p true
def usesIo (p : FoProg) := effects p false

end LambekExtract.Linear

namespace LambekExtract.Linear.Arena

/-- Capability-bearing products and sums at the IO boundary must stay in
the ordinary register tensor. Only pure, storable fields go into the arena.
Keep those two representations separate before checking ownership. -/
private def packs (adts : Array FoAdt) (flat : List Nat) : List Nat := Id.run do
  let mut known := flat
  repeat
    let before := known.length
    for i in [:adts.size] do
      if known.contains i then continue
      if adts[i]!.ctors.any (fun c => c.fields.any fun
          | .handle _ | .simd128 | .simd256 => true
          | .arena (.adt j) => known.contains j
          | _ => false) then known := i :: known
    if before == known.length then break
  return known

private structure Link where
  packs : List Nat
  adtBase : Nat
  fnBase : Nat

-- Array elements use the same linked constructor table as direct fields.
private def Link.kind (l : Link) : ArenaTy → ArenaTy
  | .adt i => .adt (l.adtBase+i)
  | .array (some k) => .array (some (l.kind k))
  | k => k

private def Link.ty (l : Link) : FoTy → FoTy
  | .arena (.adt i) => if l.packs.contains i then .adt (l.adtBase+i) else .arena (l.kind (.adt i))
  | .arena k => .arena (l.kind k)
  | t => t

private def Link.params (l : Link) (ps : List (Nat × FoTy)) :=
  ps.map fun (x,t) => (x,l.ty t)

private def Link.rhs (l : Link) : FoRhs → FoRhs
  | .ctor i k xs => .ctor (l.adtBase+i) k xs
  | .proj i k j x => .proj (l.adtBase+i) k j x
  | .withMutSlice f v a => .withMutSlice (l.fnBase+f) v a
  | .forkJoin2Mut f s m a b => .forkJoin2Mut (l.fnBase+f) s m a b
  | .call f xs => .call (l.fnBase+f) xs
  | .arenaMark f xs => .arenaMark (l.fnBase+f) xs
  | .arenaCompact f xs => .arenaCompact (l.fnBase+f) xs
  | r => r

private partial def Link.expr (l : Link) : FoExpr → FoExpr
  | .letVal x t r b => .letVal x (l.ty t) (l.rhs r) (l.expr b)
  | .letJp j ps b k => .letJp j (l.params ps) (l.expr b) (l.expr k)
  | .cases x t arms d => .cases x (l.ty t) (arms.map fun
      | .alt k ps b => .alt k (l.params ps) (l.expr b)) (d.map l.expr)
  | e => e

-- Promote products and options crossing marks to register packs, including
-- their nested fields. A recursive dependency cannot have a finite layout.
partial def exitPacks (adts : Array FoAdt) (path : List Nat) (flat : List Nat) :
    FoTy → Option (List Nat)
  | .arena (.adt i) | .adt i => do
    guard (!path.contains i)
    if flat.contains i then return flat
    let a ← adts[i]?
    (a.ctors.flatMap FoCtor.retained).foldlM (exitPacks adts (i::path)) (i::flat)
  | .arena _ => none
  | _ => some flat

private partial def exits (adts : Array FoAdt) (flat : List Nat) : FoExpr → Option (List Nat)
  | .letVal _ (.arena _) (.arenaCompact ..) k => exits adts flat k
  | .letVal _ t (.arenaMark ..) k | .letVal _ t (.arenaCompact ..) k => do exits adts (← exitPacks adts [] flat t) k
  | .letVal _ _ _ k => exits adts flat k
  | .letJp _ _ a b => do exits adts (← exits adts flat a) b
  | .cases _ _ arms d => do
    let fs ← arms.foldlM (fun acc (.alt _ _ b) => exits adts acc b) flat
    d.elim (some fs) (exits adts fs)
  | _ => some flat

def link (rt p : FoProg) : Except String (FoProg × List Nat) := do
  let some flat := p.funcs.foldlM (fun acc f => exits p.adts acc f.body) []
    | throw "withArenaMark result contains an arena reference"
  let l : Link := ⟨packs p.adts flat,rt.adts.size,rt.funcs.size⟩
  let adts := p.adts.map fun a => { a with ctors := a.ctors.map fun c =>
    { c with fields := c.fields.map l.ty } }
  let funcs := p.funcs.map fun f => { f with
    id := l.fnBase+f.id,
    params := l.params f.params, retTy := l.ty f.retTy, body := l.expr f.body }
  return (⟨l.fnBase+p.entry,rt.adts ++ adts,(rt.funcs.filter (·.id != rt.entry)) ++ funcs⟩,
    List.range l.adtBase ++ l.packs.map (l.adtBase+·))

end LambekExtract.Linear.Arena
