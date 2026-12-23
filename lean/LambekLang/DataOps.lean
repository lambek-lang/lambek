import LambekLang.DataDecls

namespace LambekLang.Data
open LambekSpec
open Ast (Tokens Quant Binding)

structure State where
  tables : Tables
  env : Verify.Env
  ctx : Verify.Ctx
  noms : Quant
  vals : List (String × Nat)
  caps : List (String × Nat)
  frames : List (Expr → Expr) := []

abbrev M := StateT State Result

def State.types (s : State) : Types PoolRef := ⟨s.tables,refPool s.noms,s.noms⟩

def bindNames (s : State) (bs : List Binding) (vs : List Nat) (cs : List String) (ds : List Nat) :
    Result State := do
  unless bs.length == vs.length && cs.length == ds.length do throw "wrong number of outputs"
  distinct (bs.map Prod.fst)
  distinct cs
  for ((x,ann),r) in bs.zip vs do
    if let some t := ann then
      unless s.ctx.isV r (← valTy s.types t) do throw s!"incorrect type for {x}"
  return { s with vals := (bs.map Prod.fst).zip vs ++ s.vals, caps := cs.zip ds ++ s.caps }

def capNames (ts : Tokens) : Result (List String) := do
  if ts == ["(",")"] then return []
  (comma ts).mapM fun g => do ident (← single g)

def rail (s : State) (ts : Tokens) : Result (List Nat × List String) := do
  let (l,r) ← match ts.splitOn "->" with
    | [l] => pure (l,[])
    | [l,r] => pure (l,r)
    | _ => throw "invalid capability rail"
  let cs ← (← capNames l).mapM fun n => do
    let i ← require (s.caps.lookup n) s!"unknown capability {n}"
    if (s.ctx.cap i).isNone then throw s!"consumed capability {n}"
    return i
  return (cs, ← capNames r)

def splitTag (pd : PackDecl) (rs : List Nat) : Result (Option Nat × List Nat) := do
  if let .tag := pd.disc then
    let r::rs := rs | throw "missing tag"
    return (some r,rs)
  return (none,rs)

def packageId (s : State) (rs cs : List Nat) : Result Nat := do
  if let r :: _ := rs then
    match s.ctx.val r with
    | some (.packSlot _ _ pv ..) | some (.packTag _ _ pv ..) => return pv
    | _ => throw "expected pack tag or slot"
  if let [c] := cs then
    if let some (.packCap _ _ pv) := s.ctx.cap c then return pv
  throw "missing pack"

def packInfo (s : State) (ts : Tokens) : Result (Nat × List PoolRef × Ast.Pack × PackDecl) := do
  let (name,ps) ← match ← ty ts with
    | .named n => pure (n,[])
    | .applied n args => do pure (n,← (comma args).mapM fun g => do refPool s.noms (← single g))
    | _ => throw "expected pack"
  let packs := s.tables.src.packs
  let k ← indexOf (packs.map (·.name)) name
  return (k,ps,← require packs[k]? "unknown pack",← require (s.env.packIndex.get k) "missing pack")

def layoutInfo (s : State) (ts : Tokens) : Result (Nat × List PoolRef × Ast.Layout) := do
  let .data k ps ← elem s.types (← ty ts) | throw "expected layout"
  return (k,ps,← require s.tables.src.layouts[k]? "unknown layout")

/-- Nominal IDs are per sort. Anonymous binders cannot be referenced. -/
def fresh (s : State) (sorts ns : List String) : Result (Quant × NomQuant) := do
  let ns := if ns.isEmpty then sorts.zipIdx.map fun (_,i) => s!"@{s.noms.length+i}" else ns
  unless ns.length == sorts.length do throw "wrong number of nominal binders"
  let q := s.noms ++ ns.zip sorts
  return (q,Verify.minus (← nominal q) (← nominal s.noms))

def allocSorts := ["Cell","Pos","Pos"]

def witnesses (s : State) (q : Quant) (ws : List Tokens) : Result ExistsWits := do
  unless ws.length == q.length do throw "wrong number of witnesses"
  let mut w : ExistsWits := {}
  for ((x,kind),g) in q.zip ws do
    let arg ← match g with
      | n :: ":=" :: arg => do
        unless x == n do throw s!"expected witness for {x}"
        pure arg
      | _ => pure g
    if kind == "Pos" then
      w := { w with pos := w.pos ++ [(w.pos.length,← position s.noms arg)] }
    else
      let n ← single arg
      if kind == "Pool" then
        w := { w with pools := w.pools ++ [(w.pools.length,← refPool s.noms n)] }
      else
        let i ← indexOf (namesOf s.noms kind) n
        match kind with
        | "Cell" => w := { w with cells := w.cells ++ [(w.cells.length,i)] }
        | "Pack" => w := { w with packs := w.packs ++ [(w.packs.length,i)] }
        | _ => throw "invalid witness"
  return w

def emit (i : Instr) : M Unit := do
  let s ← get
  let ctx ← require (Verify.step s.env s.ctx i) s!"invalid operands or capabilities for {repr i}"
  set { s with ctx, frames := Expr.step i :: s.frames }

private def pureOp (op : PureOp) (args : List Nat) : M Nat := do
  let d := (← get).ctx.vs.size
  emit (.pure op args d)
  return d

private def alu : String → Result AluOp
  | "+" => pure .add | "-" => pure .sub | "*" => pure .mul | ">>" => pure .shr
  | "<<" => pure .shl | "&" => pure .and | "|" => pure .or | "^" => pure .xor
  | "==" => pure .eq | "<" | ">" => pure .lt | "<=" | ">=" => pure .le
  | "sar" => pure .sar | "slt" => pure .slt | "sle" => pure .sle
  | op => throw s!"unsupported operator {op}"

private def intWidth (r : Nat) : M IntWidth := do
  let some (.bits (.int w)) := (← get).ctx.val r | throw "expected integer"
  return w

def invoke (target : CallTarget) (args cs : List Nat) (nv nc : Nat) (σ : CallSubst := {}) :
    M (List Nat) := do
  let s ← get
  let ds := List.range' s.ctx.vs.size nv
  let es := List.range' s.ctx.cs.size nc
  let ctx ← require (Verify.caller s.env s.ctx target args cs ds es σ {}) s!"invalid call {repr target}"
  set { s with ctx, frames := Expr.call target args cs ds es σ {} :: s.frames }
  return ds

def direct (m : Ast.Module) (name : String) : Result CallTarget := do
  if let some k := (m.funcs.map (·.name)).idxOf? name then return .direct k
  return .extern (← indexOf (m.externs.map (·.sig.name)) name)

partial def eval : Ast.Expr → M Nat
  | .var x => do require ((← get).vals.lookup x) s!"unknown value {x}"
  | .lit n => pureOp (.const .u64 n.toUInt64) []
  | .boolLit b => pureOp (.const .u64 (if b then 1 else 0)) []
  | .unary "!" a => do
    let r ← eval a
    let w ← intWidth r
    let z ← pureOp (.const w 0) []
    let d ← pureOp (.alu .eq) [r,z]
    if w == .u64 then return d
    pureOp .toWord [d]
  | .bin "!=" a b => eval (.unary "!" (.bin "==" a b))
  | .bin op a b => do
    let x ← eval a
    let y ← eval b
    let d ← pureOp (.alu (← alu op)) (if [">",">="].contains op then [y,x] else [x,y])
    if ["==","<",">","<=",">="].contains op && (← intWidth x) != .u64 then
      return ← pureOp .toWord [d]
    return d
  | .call "U64" [a] => do pureOp .toWord [← eval a]
  | .call n args => do
    if ["U8","U16","U32"].contains n then
      return ← pureOp (.unop (.trunc (← width n))) (← args.mapM eval)
    let [r] ← invoke (← direct (← get).tables.src n) (← args.mapM eval) [] 1 0 | throw "expected value"
    return r
  | .op "sext" [] [a] [] [] => do
    let x ← eval a
    pureOp (.unop (.sext (← intWidth x))) [x]
  | .op "call_indirect" [] (fp::args) [] [] => do
    let [r] ← invoke (.indirect (← eval fp)) (← args.mapM eval) [] 1 0 | throw "expected value"
    return r
  | .op n [] [a,b] [] [] => do
    let xs ← [a,b].mapM eval
    if ["div_nz","rem_nz","sdiv_nz","srem_nz"].contains n then
      return ← pureOp (.divNz (n.endsWith "rem_nz") (n.startsWith "s")) xs
    pureOp (.alu (← alu n)) xs
  | _ => throw "expected scalar expression"

def oneCap (cs : List Nat) : Result (Option Nat) := do
  if cs.length > 1 then throw "expected at most one pack capability"
  return cs.head?

private def packOp (op : String) (is : List Tokens) (vs zs : List Nat) (ws : List Tokens)
    (cs ds es : List Nat) : M Unit := do
  let s ← get
  let p :: rest := is | throw "expected pack name"
  let (k,ps,pack,pd) ← packInfo s p
  match op,rest with
  | "mk_pack",[[arm]] =>
    let i ← armIndex (pack.arms.map (·.name)) arm
    let a ← require pack.arms[i]? "unknown arm"
    let (tag,slots) ← splitTag pd ds
    let w ← witnesses s a.quant ws
    emit (.mem (.mkPack k ps i s.ctx.nextPack w tag slots (← oneCap es) vs zs cs))
  | "open_pack",[] =>
    unless zs.isEmpty do throw "zero inputs only apply to mk_pack"
    let [a] := pack.arms | throw "expected unit pack"
    let (noms,q) ← fresh s (a.quant.map Prod.snd) (← liftM (ws.mapM single))
    let pv ← packageId s vs cs
    emit (.mem (.openPack k ps pv q vs (← oneCap cs) (ds.take a.vals.length) (ds.drop a.vals.length) es))
    modify fun y => { y with noms }
  | _,_ => throw s!"invalid {op} indices"

private def fieldOp (s : State) (op : String) (is : List Tokens) (vs cs ds es : List Nat) :
    Result Instr := do
  let t :: rest := is | throw "expected layout name"
  let (k,ps,d) ← layoutInfo s t
  let arms := ordered d
  let variant := d.disc != ["unit"]
  let (i,rest) ← if variant then do
      let [label] :: rest := rest | throw "expected variant name"
      pure (← armIndex (arms.map (·.name)) label,rest)
    else pure (0,rest)
  let a ← require arms[i]? "unknown arm"
  let n := a.fields.length
  match op,rest,vs,cs,ds,es with
  | "ptr_field",[[x]],[p,o],[],[r,u],[] =>
    let j ← armIndex ((sortedFields a).map Prod.fst) x
    return .mem (.ptrField r u k i j p o)
  | "put_tag",[],[p,o],[c],[],[e] => return .mem (.putTag k i p o c e)
  | "split_uninit_variant",[],[o],[c],[],tag::outs =>
    return .ghost (.splitUninitVariant k i c o tag (outs.take n) (outs.drop n))
  | "join_fields",[],[o],c::cs,[],[e] =>
    let some (.mem _ owner _ _ m) := s.ctx.cap c | throw "expected field capability"
    let ins := c::cs
    return .ghost (.joinFields k owner m (ins.take n) (ins.drop n) o e ps)
  | "join_variant",[],[o],tag::ins,[],[e] =>
    let some (.tagTok _ _ owner _ _ _ _ m) := s.ctx.cap tag | throw "expected tag capability"
    return .ghost (.joinVariant k i owner m tag (ins.take n) (ins.drop n) o e ps)
  | _,_,_,_,_,_ => throw s!"invalid {op} operands"

private def memoryOp (s : State) (op : String) (vs cs ds es : List Nat) : Result Instr := do
  let p::o::vals := vs | throw "expected pointer and IsOne witness"
  let c::cs := cs | throw "missing memory capability"
  let some (.ptr t ..) := s.ctx.val p | throw "expected pointer"
  let n := (← require (Verify.targets s.env t) "invalid pool targets").length
  let ts := cs.take n
  let extra := cs.drop n
  match op,vals,extra,ds,es with
  | "load",[],[],_,[] =>
    let pk := if t matches .pack .. then some (s.ctx.nextPack,none) else none
    return .mem (.load p o c ts none ds pk)
  | "store",_,[],[],[] => return .mem (.store p o c ts none vals)
  | "put",_,_,[],[e] => return .mem (.put p o c e ts none vals (← oneCap extra))
  | "take",[],[],_,e::rest =>
    let pk ← if t matches .pack .. then do pure (some (s.ctx.nextPack,← oneCap rest))
      else do
        unless rest.isEmpty do throw "unexpected pack capability"
        pure none
    return .mem (.take p o c e ts none ds pk)
  | _,_,_,_,_ => throw s!"invalid {op} operands"

private def simple (s : State) (op : String) (is : List Tokens) (vs cs ds es : List Nat) :
    Result Instr := do
  match op,is,vs,cs,ds,es with
  | "pop_stack",[],[p],[top,f,m],[],[e] => return .mem (.popStack p top f m e)
  | "free_cell",[],[p],[b,m],[],[] => return .mem (.freeCell p b m)
  | "cast_mem",[t],[p,a,n],[c],[d],[e] =>
    return .ghost (.castMem (← elem s.types (← ty t)) d p a n c e)
  | "uncast_mem",[],[p],[c],[d],[e] => return .ghost (.uncastMem d p (some (c,e)))
  | "uncast_mem",[],[p],[],[d],[] => return .ghost (.uncastMem d p none)
  | "drop_mem",[],[],[c],[],[e] => return .ghost (.dropMem c e)
  | "pad_uninit",[],[],[c],[],[e] => return .ghost (.padUninit c e)
  | "uninit_pad",[[m]],[],[c],[],[e] => return .ghost (.uninitPad c e (← permission m))
  | "uninit_pad",[],[],[c],[],[e] => return .ghost (.uninitPad c e Verify.full)
  | "cast_pos_val",[],[eq,v],[],[d],[] => return .ghost (.castPosVal d eq v false)
  | "cast_pos_val",[["sym"]],[eq,v],[],[d],[] => return .ghost (.castPosVal d eq v true)
  | "static_cap",[],[],[],[],[e] => return .ghost (.staticCap e)
  | "drop_imm",[],[],[c],[],[] => return .ghost (.dropImm c)
  | "one_len",[],[o],[],[d],[] => return .mem (.oneLen d o)
  | "ptr_split",[[n]],[p,l,h],[],[a,b],[] => return .mem (.ptrSplit a b (← number n) p l h)
  | "ptr_split",[],[p,l,h],[],[a,b],[] =>
    let some (.ptr t ..) := s.ctx.val p | throw "expected pointer"
    let n ← require (s.env.sizeOfElem t) "invalid stride"
    return .mem (.ptrSplit a b n p l h)
  | "split_fields",[],[o],[c],[],outs =>
    let some (.mem (.data t _) ..) := s.ctx.cap c | throw "expected layout memory"
    let some ⟨_,_,_,[a],_⟩ := s.env.layouts.get t | throw "expected unit layout"
    return .ghost (.splitFields c o (outs.take a.fields.length) (outs.drop a.fields.length))
  | _,_,_,_,_,_ => throw s!"invalid {op} operands or capability rail"

private def special (op : String) (is : List Tokens) (args : List Ast.Expr)
    (ws : List Tokens) (cs ds es : List Nat) : M Unit := do
  let s ← get
  match op,is,args,cs,ds,es with
  | "mk_fn_ptr",[[sig]],[.var fn],[],[d],[] =>
    unless ws.isEmpty do throw "unexpected witnesses"
    let i ← indexOf (s.tables.src.funcs.map (·.name)) fn
    let j ← indexOf (s.tables.src.sigs.map (·.name)) sig
    emit (.mem (.mkFnPtr d i j))
  | "static_ptr",[[name]],[],[],[p,n],[] =>
    let i ← indexOf (s.tables.src.statics.map (·.name)) name
    let (noms,q) ← fresh s ["Pos","Pos"] (← liftM (ws.mapM single))
    let [l,h] := q.pos | throw "expected static bounds"
    emit (.mem (.staticPtr p n l h i))
    modify fun y => { y with noms }
  | "push_stack",[],[.lit n,.lit a],[top],[len,p,al],[next,f,m] =>
    let (noms,q) ← fresh s allocSorts (← liftM (ws.mapM single))
    let ([c],[l,h]) := (q.cells,q.pos) | throw "expected cell and bounds"
    emit (.mem (.pushStack n a c l h s.ctx.names.noms.stack.length len p al top next f m))
    modify fun y => { y with noms }
  | _,_,_,_,_,_ => throw s!"invalid {op} operands"

private def operation (op : String) (is : List Tokens) (args zero : List Ast.Expr) (ws : List Tokens)
    (cs : List Nat) (nv nc : Nat) : M (List Nat) := do
  let imm := ["push_stack","static_ptr","mk_fn_ptr"].contains op
  let vs ← if imm then pure [] else args.mapM eval
  let zs ← zero.mapM eval
  let s ← get
  let ds := List.range' s.ctx.vs.size nv
  let es := List.range' s.ctx.cs.size nc
  if op == "mk_pack" || op == "open_pack" then
    packOp op is vs zs ws cs ds es
    return ds
  unless zs.isEmpty do throw "unexpected zero witnesses"
  if imm then
    special op is args ws cs ds es
    return ds
  if op == "call_indirect" && is.isEmpty then
    let fp::vs := vs | throw "missing function pointer"
    let some (.fnPtr sid) := s.ctx.val fp | throw "expected function pointer"
    let sig ← require s.tables.src.sigs[sid]? "unknown function signature"
    let w ← witnesses s sig.quant ws
    return ← invoke (.indirect fp) vs cs nv nc w.toCallSubst
  unless ws.isEmpty do throw "unexpected witnesses"
  let i ← if ["ptr_field","split_uninit_variant","put_tag","join_fields","join_variant"].contains op then
      fieldOp s op is vs cs ds es
    else if ["load","store","put","take"].contains op && is.isEmpty then memoryOp s op vs cs ds es
    else simple s op is vs cs ds es
  emit i
  return ds

def statement (bs : List Binding) (e : Ast.Expr) (ts : Tokens) : M Unit := do
  let s ← get
  let (cs,outs) ← rail s ts
  let rs ← match e with
    | .op n is args zs ws =>
      if ["slt","sle","sar","sext","div_nz","rem_nz","sdiv_nz","srem_nz"].contains n then do
        unless cs.isEmpty && outs.isEmpty do throw "unexpected arithmetic capabilities"
        pure [← eval e]
      else operation n is args zs ws cs bs.length outs.length
    | .call n args => do
      if ["U8","U16","U32","U64"].contains n then
        unless cs.isEmpty && outs.isEmpty do throw "unexpected cast capabilities"
        pure [← eval e]
      else invoke (← direct s.tables.src n) (← args.mapM eval) cs bs.length outs.length
    | _ => do
      unless cs.isEmpty && outs.isEmpty do throw "unexpected expression capabilities"
      pure [← eval e]
  set (← bindNames (← get) bs rs outs (List.range' s.ctx.cs.size outs.length))

end LambekLang.Data
