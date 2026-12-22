import LambekExtract.Isabelle.Thingol
import Lean.Util.SCC

namespace LambekExtract.Isabelle.Mono
open Thingol

abbrev E := Except String
abbrev Subst := List (String × Ty)

private partial def subst (s : Subst) : Ty → E Ty
  | .var v => do
    let some t := s.lookup v | throw s!"unresolved type variable {v}"
    return t
  | .con n xs => do return .con n (← xs.mapM (subst s))

private def unfoldFun : Ty → List Ty × Ty
  | .con "fun" [a,b] => let (xs,r) := unfoldFun b; (a :: xs,r)
  | t => ([],t)

private def widthVal : Ty → E Nat
  | .con "Numeral_Type.num1" [] => return 1
  | .con "Numeral_Type.bit0" [x] => do return 2 * (← widthVal x)
  | .con "Numeral_Type.bit1" [x] => do return 2 * (← widthVal x) + 1
  | _ => throw "invalid Numeral_Type word width"

private def wordTy (t : Ty) : E ScalarTy := do
  let .con "Word.word" [w] := t | throw "expected Word.word"
  match ← widthVal w with
  | 8 => return .u8
  | 16 => return .u16
  | 32 => return .u32
  | 64 => return .u64
  | _ => throw "unsupported word width"

structure Arm where
  name : String
  fields : List Ty
  typeArgs : List Ty
deriving Inhabited

structure Info where
  shape : FoTy
  arms : List Arm := []
  hasToken : Bool := false
deriving Inhabited

structure Types where
  adts : Array FoAdt := #[]
  info : Std.HashMap Ty Info := {}
deriving Inhabited

def Types.lookup (ts : Types) (t : Ty) : E Info := do
  let some i := ts.info[t]? | throw s!"missing runtime type {repr t}"
  return i

private def constructors (p : Program) (n : String) (args : List Ty) : E (Lean.Name × List Arm) := do
  match n,args with
  | "Option.option",[a] => return (`Option,[⟨"Option.option.None",[],[a]⟩,⟨"Option.option.Some",[a],[a]⟩])
  | "Product_Type.prod",[a,b] => return (`Prod,[⟨"Product_Type.Pair",[a,b],[a,b]⟩])
  | _,_ =>
    let some (.data vs cs) := p.decls[Sym.tyco n]? | throw s!"unknown or abstract type {n}"
    if cs.isEmpty then throw s!"uninterpreted type {n}"
    unless vs.length == args.length do throw s!"wrong type arity for {n}"
    let arms ← cs.mapM fun c => do
      unless c.coVs.length == args.length && c.coVs.eraseDups.length == args.length do
        throw s!"invalid co_vs for {c.name}"
      let some (.ctor parent) := p.decls[Sym.const c.name]? | throw s!"invalid constructor {c.name}"
      unless parent == n do throw s!"wrong parent of {c.name}"
      -- Sign.const_typargs follows the constructor telescope. Reorder the
      -- concrete arguments of the result type before instantiating fields.
      let coArgs ← c.coVs.mapM fun v => do
        let some i := vs.idxOf? v | throw s!"unbound co_vs variable {v}"
        return args[i]!
      return Arm.mk c.name (← c.fields.mapM (subst (c.coVs.zip coArgs))) coArgs
    return (n.toName,arms)

private partial def subterm (a b : Ty) : Bool :=
  match b with
  | .con _ xs => xs.any fun x => x == a || subterm a x
  | _ => false

private partial def shape (p : Program) (t : Ty) (path : List (String × Ty) := []) :
    StateT Types E Info := do
  if let some i := (← get).info[t]? then return i
  let .con n args := t | throw "unresolved type variable"
  if let some outer := path.lookup n then
    unless subterm t outer do throw s!"recursive unboxed ADT {n}"
  let child := fun x => shape p x ((n,t)::path)
  let compute : StateT Types E Info := do
    if t == boolTy then return ⟨.scalar .bool,[⟨"HOL.False",[],[]⟩,⟨"HOL.True",[],[]⟩],false⟩
    if t == unitTy then return ⟨.erased,[⟨"Product_Type.Unity",[],[]⟩],false⟩
    if t == token then return ⟨.erased,[],true⟩
    if let .con "LambekStd.io_res" [a] := t then
      let x ← child a
      discard <| child token
      return ⟨x.shape,[⟨"LambekStd.io_res.IoRes",[a,token],[a]⟩],true⟩
    if n == "Word.word" then return { shape := .scalar (← wordTy t) }
    if let some name := handles.lookup n then
      let some k := handleKind? name | throw s!"unknown handle {name}"
      unless args.isEmpty do throw s!"unexpected arguments to {n}"
      return { shape := .handle k }
    if ["Nat.nat","Int.int","Code_Numeral.integer","Num.num","String.literal","fun","List.list"].contains n then
      throw s!"unsupported runtime type {n}"
    let (name,arms) ← constructors p n args
    let fields ← arms.mapM fun a => a.fields.mapM child
    let cs := (arms.zip fields).map fun (a,fs) => FoCtor.mk a.name.toName (fs.map Info.shape)
    let id := (← get).adts.size
    modify fun s => { s with adts := s.adts.push ⟨name,args.map reprStr,cs⟩ }
    return ⟨.adt id,arms,fields.any (·.any Info.hasToken)⟩
  let info ← compute
  modify fun s => { s with info := s.info.insert t info }
  return info

structure Env where
  tys : Subst := []
  ds : List (String × List Dict) := []
deriving Inhabited

private def bindEnv (vs : Vars) (ts : List Ty) (ds : List (List Dict)) : E Env := do
  let names := vs.map Prod.fst
  unless vs.length == ts.length && names.eraseDups == names do throw "invalid type substitution"
  unless vs.map (·.2.length) == ds.map List.length do throw "invalid dictionary arity"
  for ((_,sort),(t,row)) in vs.zip (ts.zip ds) do
    for (cls,d) in sort.zip row do
      let .global [] n actual xs := d | throw "unresolved method dictionary"
      unless cls == actual && t == .con n (xs.map Prod.fst) do throw "instance type mismatch"
  return ⟨names.zip ts,names.zip ds⟩

private def instanceOf (p : Program) (n c : String) : E Instance := do
  let some (.inst i) := p.decls[Sym.inst c n]? | throw s!"missing instance {c} {n}"
  return i

/-- Global witnesses carry fully substituted argument dictionaries. A projection
    instantiates the recorded superclass recipe in the current instance telescope. -/
private partial def resolve (p : Program) (env : Env) (d : Dict) (seen : List Rel := []) : E Dict := do
  let evalArgs := fun (e : Env) (path : List Rel) (xs : List (Ty × List Dict)) =>
    xs.mapM fun (t,ds) => do return (← subst e.tys t,← ds.mapM fun x => resolve p e x path)
  let (rs,base) ← match d with
    | .global rs n c xs => do
      let args ← evalArgs env seen xs
      let inst ← instanceOf p n c
      discard <| bindEnv inst.vs (args.map Prod.fst) (args.map Prod.snd)
      pure (rs,Dict.global [] n c args)
    | .local rs v idx len c => do
      let some ds := env.ds.lookup v | throw s!"unknown dictionary variable {v}"
      let some value := ds[idx]? | throw "dictionary index out of bounds"
      let .global [] _ actual _ := value | throw "unresolved dictionary"
      unless ds.length == len && actual == c do throw "dictionary sort mismatch"
      pure (rs,value)
  let mut value := base
  for (sub,sup) in rs.reverse do
    let .global [] n c xs := value | throw "unresolved superclass"
    unless c == sub do throw s!"cannot project {sub} from {c}"
    if seen.contains (sub,sup) then throw "cyclic superclass recipe"
    let i ← instanceOf p n c
    let e ← bindEnv i.vs (xs.map Prod.fst) (xs.map Prod.snd)
    let some recipe := i.supers.lookup sup | throw s!"missing superclass {sup}"
    let args ← evalArgs e ((sub,sup)::seen) recipe
    unless args.map Prod.fst == xs.map Prod.fst do throw "superclass changed the instance type"
    value := .global [] n sup args
  return value

private def instConst (e : Env) (c : Const) : E Const := do
  return { c with types := ← c.types.mapM (subst e.tys), dom := ← c.dom.mapM (subst e.tys),
                  range := ← subst e.tys c.range }

private partial def method (p : Program) (e : Env) (raw : Const) (seen : List String := []) :
    E (Const × Env) := do
  let c ← instConst e raw
  let some (.param cls) := p.decls[Sym.const c.name]? | return (c,e)
  if seen.contains c.name then throw "cyclic class parameter"
  let [d] := c.dicts.flatten | throw s!"expected one dictionary for {c.name}"
  let .global [] n actual xs ← resolve p e d | throw "unresolved class parameter"
  let i ← instanceOf p n actual
  let some (impl,arity) := (i.params ++ i.superParams).lookup c.name
    | throw s!"missing implementation of {cls}.{c.name}"
  unless c.types == [.con n (xs.map Prod.fst)] && arity == c.dom.length do
    throw s!"invalid instance method {c.name}"
  let env ← bindEnv i.vs (xs.map Prod.fst) (xs.map Prod.snd)
  let (target,env) ← method p env impl (c.name :: seen)
  unless target.dom == c.dom && target.range == c.range do throw s!"signature mismatch for {c.name}"
  return (target,env)

private def spine (t : Term) (xs : List Term := []) : Term × List Term :=
  match t with
  | .app f x => spine f (x::xs)
  | _ => (t,xs)

private def numeral : Term → E Nat
  | .const c => do
    if c.name != "Num.num.One" then throw "expected Num.num.One"
    return 1
  | .app (.const c) x => do
    let n ← numeral x
    if c.name == "Num.num.Bit0" then return 2*n
    if c.name == "Num.num.Bit1" then return 2*n+1
    throw "invalid numeral digit"
  | _ => throw "invalid numeral"

private def literal (e : Env) (c : Const) (args : List Term) (t : Ty) : E Nat := do
  let s ← wordTy t
  -- Isabelle2026 exports -42 as uminus_word (of_int (Pos ...)). Keep
  -- negation inside the literal grammar and check the operand width.
  let negated := c.name == "Word.uminus_word_inst.uminus_word"
  let (base,xs) ← if negated then do
      let [x] := args | throw "expected a single word operand"
      let (.const a,ys) := spine x | throw "expected a word literal"
      unless (← c.dom.mapM (subst e.tys)) == [t] do throw "word negation width mismatch"
      pure (a,ys)
    else pure (c,args)
  unless (← subst e.tys base.range) == t do throw "word literal width mismatch"
  let (neg,magnitude) ← match base.name,base.dom,xs with
    | "Word.zero_word_inst.zero_word",[],[] => pure (false,0)
    | "Word.one_word_inst.one_word",[],[] => pure (false,1)
    | "Word.of_int",[.con "Int.int" []],[.app (.const sign) x] => do
      unless ["Int.Pos","Int.Neg"].contains sign.name do throw "expected Int.Pos or Int.Neg"
      pure (sign.name == "Int.Neg",← numeral x)
    | _,_,_ => throw "malformed word literal"
  let modulus := 2 ^ (s.width.byteWidth * 8)
  let k := magnitude % modulus
  return if neg != negated then (modulus - k) % modulus else k

private def wordLit (t : Ty) (v : Nat) : E FoLit := do
  match ← wordTy t with
  | .u8 => return .uint8 v.toUInt8
  | .u16 => return .uint16 v.toUInt16
  | .u32 => return .uint32 v.toUInt32
  | .u64 => return .uint64 v.toUInt64
  | .bool => throw "expected word"

private def table (e : Env) (w : Nat) (xs : Term) : E FoRhs := do
  let mut rest := xs
  let mut vals := []
  repeat
    match rest with
    | .const c =>
      unless c.name == "List.list.Nil" do throw "expected List.list.Nil"
      break
    | .app (.app (.const c) head) tail =>
      let (.const a,args) := spine head | throw "nonconstant table element"
      unless c.name == "List.list.Cons" && (← subst e.tys a.range) == word w do throw "invalid static table"
      vals := (← literal e a args (word w)) :: vals
      rest := tail
    | _ => throw "expected closed list of words"
  match w with
  | 8 => return .staticBytes (vals.reverse.map Nat.toUInt8)
  | 16 => return .staticU16s (vals.reverse.map Nat.toUInt16)
  | 32 => return .staticU32s (vals.reverse.map Nat.toUInt32)
  | _ => throw "unsupported static table width"

private def charLit (x : Term) : E UInt8 := do
  let (.const c, args) := spine x | throw "nonconstant char element"
  unless c.name == "String.char.Char" && args.length == 8 do throw "expected String.char.Char"
  let mut byte : Nat := 0
  for (bit, idx) in args.zipIdx do
    match bit with
    | .const b =>
      if b.name == "HOL.True" then byte := byte + (1 <<< idx)
      else if b.name != "HOL.False" then throw "expected bool bit in String.char.Char"
    | _ => throw "expected bool bit in String.char.Char"
  return byte.toUInt8

private partial def charTable (xs : Term) : E (List UInt8) := do
  let (.const c, args) := spine xs | throw "expected closed string literal"
  match c.name, args with
  | "List.list.Nil", [] => pure []
  | "List.list.Cons", [head, tail] => return (← charLit head) :: (← charTable tail)
  | "List.append", [lhs, rhs] => return (← charTable lhs) ++ (← charTable rhs)
  | _, _ => throw "expected closed string literal"

inductive Op where
  | value (rhs : FoRhs)
  | ctor (k : Nat)
  | prim (n : Lean.Name)
  | call (id : Nat)
  | withMutSlice (worker : Nat)
  | forkJoin2Mut (worker : Nat)
  | fork (worker : Nat) (work : Bool)
deriving Inhabited

inductive Pat where
  | bind (v : Option String)
  | ctor (idx : Nat) (fields : List Pat)
deriving Inhabited

inductive Expr where
  | var (name : String) (ty : Ty)
  | apply (op : Op) (xs : List Expr) (ty : Ty)
  | letE (name : Option String) (value body : Expr)
  | matrix (xs : List Expr) (rows : List (List Pat × Expr)) (ty : Ty)
deriving Inhabited

def Expr.ty : Expr → Ty
  | .var _ t | .apply _ _ t | .matrix _ _ t => t
  | .letE _ _ b => b.ty

structure Func where
  name : String
  params : Subst
  ret : Ty
  body : Expr
  calls : List Nat
  recursive : Bool := false
  effect : Bool := false
deriving Inhabited

abbrev Key := String × List Ty
private structure Task where
  key : Key
  env : Env
  dom : List Ty
  range : Ty
  clauses : List (List Term × Term)
  path : List Key
deriving Inhabited

private structure Work where
  types : Types := {}
  tasks : Array Task := #[]
  calls : List Nat := []
  effect : Bool := false
deriving Inhabited

private abbrev M := StateT Work E

private def info (p : Program) (t : Ty) : M Info := do
  let (i,ts) ← (shape p t).run (← get).types
  modify fun s => { s with types := ts }
  return i

private def enqueue (p : Program) (caller : Env) (path : List Key) (c : Const) : M Nat := do
  let key := (c.name,c.types)
  if path.any (fun k => k.1 == c.name && k != key) then throw s!"polymorphic recursion at {c.name}"
  let some (.fn vs ty clauses) := p.decls[Sym.const c.name]? | throw s!"expected function {c.name}"
  let ds ← c.dicts.mapM fun row => row.mapM fun d => do pure (← resolve p caller d)
  let env ← bindEnv vs c.types ds
  let (dom,range) := unfoldFun (← subst env.tys ty)
  unless (dom,range) == (c.dom,c.range) do throw s!"wrong signature for {c.name}"
  let tasks := (← get).tasks
  if let some i := tasks.findIdx? (·.key == key) then
    unless tasks[i]!.env.ds == env.ds do throw s!"incoherent instance for {c.name}"
    return i
  modify fun s => { s with tasks := tasks.push ⟨key,env,dom,range,clauses,key::path⟩ }
  return tasks.size

private def worker (p : Program) (task : Task) (t : Ty) (x : Term) : M Nat := do
  let (dom,r) := unfoldFun t
  if let .const raw := x then
    let (c,e) ← method p task.env raw
    unless (c.dom,c.range) == (dom,r) do throw "fork worker type mismatch"
    return ← enqueue p e task.path c
  let mut body := x
  let mut ps := []
  for a in dom do
    let .abs v ty b _ := body | throw "expected a closed static worker"
    unless (← subst task.env.tys ty) == a do throw "fork worker parameter type mismatch"
    ps := ps ++ [v.elim Term.wild Term.var]
    body := b
  let i := (← get).tasks.size
  let key := (s!"λworker{i}",[])
  let next : Task := ⟨key,task.env,dom,r,[(ps,body)],key::task.path⟩
  modify fun s => { s with tasks := s.tasks.push next }
  return i

private partial def pattern (p : Program) (e : Env) (t : Ty) (x : Term) :
    M (Pat × Subst) := do
  match x with
  | .var v => return (.bind (some v),[(v,t)])
  | .wild => return (.bind none,[])
  | _ =>
    let (.const raw,args) := spine x | throw "invalid pattern"
    let c ← instConst e raw
    let arms := (← info p t).arms
    let some k := arms.findIdx? (·.name == c.name) | throw s!"unknown pattern {c.name}"
    let fields := arms[k]!.fields
    unless c.range == t && fields == c.dom && fields.length == args.length && arms[k]!.typeArgs == c.types do
      throw s!"constructor pattern type mismatch for {c.name}"
    let parts ← (fields.zip args).mapM fun (a,b) => pattern p e a b
    return (.ctor k (parts.map Prod.fst),parts.flatMap Prod.snd)

private def checkBinds (bs : Subst) : E Unit := do
  let names := bs.map Prod.fst
  unless names.eraseDups == names do throw "nonlinear pattern"

private def recordCall (id : Nat) : M Unit :=
  modify fun s => { s with calls := id :: s.calls }

private def checkPrim (c : Const) (prim : Prim) : E Unit := do
  let env := [("a",c.range)]
  unless c.dom == (← prim.dom.mapM (subst env)) && c.range == (← subst env prim.range) do
    throw s!"invalid primitive signature {c.name}"

private partial def expr (p : Program) (task : Task) (scope : Subst) (t : Ty) (x : Term) : M Expr := do
  let i ← info p t
  let env := task.env
  let go := expr p task scope
  match x with
  | .var v =>
    unless scope.lookup v == some t do throw s!"unbound or mistyped variable {v}"
    return .var v t
  | .cases scrut raw arms =>
    let a ← subst env.tys raw
    let sx ← go a scrut
    let rows : List (List Pat × Expr) ← arms.mapM fun (pat,b) => do
      let (q,bs) ← pattern p env a pat
      checkBinds bs
      return ([q],← expr p task (bs ++ scope) t b)
    if let [([.bind v],b)] := rows then return .letE v sx b
    return .matrix [sx] rows t
  | _ =>
    let (.const raw,args) := spine x | throw "higher-order closure or wildcard in expression"
    let (c,e) ← method p env raw
    let n := c.name
    unless c.range == t && c.dom.length == args.length do throw s!"type or saturation mismatch for {n}"
    if literals.contains n then
      return .apply (.value (.lit (← wordLit t (← literal env c args t)))) [] t
    if let some w := tables.lookup n then
      let [xs] := args | throw "expected a static list"
      unless task.dom.isEmpty && t == ro && c.dom == [.con "List.list" [word w]] do
        throw "expected a closed nullary rodata definition"
      return .apply (.value (← table env w xs)) [] t
    if n == "LambekStd.ro_of_string" then
      let [xs] := args | throw "expected a static string"
      unless task.dom.isEmpty && t == ro && c.dom == [.con "List.list" [.con "String.char" []]] do
        throw "expected a closed nullary rodata definition"
      return .apply (.value (.staticBytes (← charTable xs))) [] t
    if ["LambekStd.lin_u64_vec_with_mut_slice","LambekStd.fork_join2_mut"].contains n then
      let f :: rest := args | throw "missing slice worker"
      let w :: dom := c.dom | throw "missing slice worker type"
      let split := n == "LambekStd.fork_join2_mut"
      let sl := Ty.con "LambekStd.mut_u64_slice" []
      let vec := Ty.con "LambekStd.lin_u64_vec" []
      let u := word 64
      unless unfoldFun w == ([sl,u],sl) && t == (if split then sl else vec) &&
          dom == (if split then [sl,u,u,u] else [vec,u]) do throw "slice signature mismatch"
      let id ← worker p task w f
      recordCall id
      let op := if split then Op.forkJoin2Mut id else Op.withMutSlice id
      return .apply op (← (dom.zip rest).mapM fun (a,b) => go a b) t
    if ["LambekStd.fork_join2","LambekStd.fork_join2_work"].contains n then
      let f :: rest := args | throw "missing worker"
      let w :: dom := c.dom | throw "missing worker type"
      let work := n.endsWith "_work"
      let ctr := Ty.con "LambekStd.shared_counter" []
      let u := word 64
      let shared := if work then [ro,ro,ro,ctr] else [ro]
      let result := pair u u
      unless dom == shared ++ [u,u,u,u] && t == (if work then pair ctr result else result) &&
          unfoldFun w == (shared ++ [u,u],if work then pair ctr u else u) do
        throw "fork signature mismatch"
      let id ← worker p task w f
      recordCall id
      return .apply (.fork id work) (← (dom.zip rest).mapM fun (a,b) => go a b) t
    let xs ← (c.dom.zip args).mapM fun (a,b) => go a b
    if let some prim := primitives[n]? then
      checkPrim c prim
      if prim.name.getPrefix == `LambekStd.Io || prim.name == `LambekStd.SharedCounter.fetchAdd then
        modify fun s => { s with effect := true }
      return .apply (.prim prim.name) xs t
    if ["HOL.conj","HOL.disj","HOL.implies"].contains n then
      let [a,b] := xs | throw "expected two boolean operands"
      unless t == boolTy && c.dom == [t,t] do throw "invalid boolean connective"
      let lit := fun v => Expr.apply (.value (.lit (.bool v))) [] t
      let f := if n == "HOL.disj" then b else lit (n == "HOL.implies")
      let g := if n == "HOL.disj" then lit true else b
      return .matrix [a] [([.ctor 0 []],f),([.ctor 1 []],g)] t
    if let some k := i.arms.findIdx? (·.name == n) then
      unless c.dom == i.arms[k]!.fields && c.types == i.arms[k]!.typeArgs do
        throw s!"wrong constructor fields or type arguments for {n}"
      return .apply (.ctor k) xs t
    let id ← enqueue p e task.path c
    recordCall id
    return .apply (.call id) xs t

private def compile (p : Program) (task : Task) : M Func := do
  modify fun s => { s with calls := [], effect := false }
  let params := task.dom.zipIdx.map fun (t,i) => (s!"π{i}",t)
  for t in task.dom do discard <| info p t
  let rows ← task.clauses.mapM fun (ps,body) => do
    if ps.length > params.length then throw "excess clause arguments"
    let extras := (params.drop ps.length).map fun (v,_) => Term.var v
    let parts ← (task.dom.zip (ps ++ extras)).mapM fun (t,q) => pattern p task.env t q
    let bs := parts.flatMap Prod.snd
    checkBinds bs
    let b ← expr p task bs task.range (extras.foldl Term.app body)
    return (parts.map Prod.fst,b)
  let body := Expr.matrix (params.map fun (v,t) => .var v t) rows task.range
  return { name := task.key.1, params, ret := task.range, body, calls := (← get).calls,
           effect := (← get).effect }

def specialize (p : Program) (entry : String) : E (Types × Array Func) := do
  let some (.fn [] ty _) := p.decls[Sym.const entry]? | throw s!"expected monomorphic entry {entry}"
  let (dom,r) := unfoldFun ty
  let (_,init) ← (enqueue p {} [] ⟨entry,[],[],dom,r⟩).run {}
  let mut s := init
  let mut fs : Array Func := #[]
  while fs.size < s.tasks.size do
    let task := s.tasks[fs.size]!
    let (fn,next) ← ((compile p task).run s).mapError fun msg => s!"{task.key.1}: {msg}"
    fs := fs.push fn
    s := next
  let graph := fs.map Func.calls
  for group in Lean.SCC.scc (List.range fs.size) (fun i => graph[i]!) do
    let names := group.map fun i => fs[i]!.name
    if names.eraseDups != names then throw "polymorphic recursion in SCC"
    for i in group do
      fs := fs.modify i fun f => { f with recursive := group.length > 1 || f.calls.contains i }
  for _ in [:fs.size] do
    let prior := fs
    fs := fs.map fun f => { f with effect := f.effect || f.calls.any (fun i => prior[i]!.effect) }
    if prior.map Func.effect == fs.map Func.effect then break
  return (s.types,fs)

end LambekExtract.Isabelle.Mono
