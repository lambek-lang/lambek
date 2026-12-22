import LambekExtract.Isabelle.Sexp
import LambekExtract.Model
import Std.Data.HashMap.Basic

namespace LambekExtract.Isabelle.Thingol

inductive Sym where
  | const (n : String)
  | tyco (n : String)
  | cls (n : String)
  | rel (sub sup : String)
  | inst (cls tyco : String)
  | mod (n : String)
deriving BEq, Hashable, Repr, Inhabited

inductive Ty where
  | con (name : String) (args : List Ty)
  | var (name : String)
deriving BEq, Repr, Inhabited, Hashable

abbrev Rel := String × String
abbrev Vars := List (String × List String)

inductive Dict where
  | global (rels : List Rel) (tyco cls : String) (args : List (Ty × List Dict))
  | «local» (rels : List Rel) (v : String) (idx len : Nat) (cls : String)
deriving Repr, Inhabited, BEq

structure Const where
  name : String
  types : List Ty
  dicts : List (List Dict)
  dom : List Ty
  range : Ty
deriving Repr, Inhabited

inductive Term where
  | const (c : Const)
  | var (v : String)
  | wild
  | app (f x : Term)
  | abs (v : Option String) (arg : Ty) (body : Term) (ret : Ty)
  | cases (x : Term) (ty : Ty) (alts : List (Term × Term))
deriving Repr, Inhabited

structure Ctor where
  name : String
  coVs : List String
  fields : List Ty
deriving Repr, Inhabited

abbrev Params := List (String × Const × Nat)
structure Instance where
  vs : Vars
  supers : List (String × List (Ty × List Dict))
  params : Params
  superParams : Params
deriving Repr, Inhabited

inductive Decl where
  | data (vs : List String) (ctors : List Ctor)
  | ctor (parent : String)
  | cls (v : String) (rels : List Rel) (params : List (String × Ty))
  | rel
  | param (cls : String)
  | inst (val : Instance)
  | fn (vs : Vars) (ty : Ty) (clauses : List (List Term × Term))
deriving Repr, Inhabited

structure Program where
  entries : List Sym
  decls : Std.HashMap Sym Decl
deriving Inhabited

def handles : List (String × Lean.Name) := [
  ("LambekStd.ro_bytes", `LambekStd.RoBytes), ("LambekStd.lin_buf", `LambekStd.LinBuf),
  ("LambekStd.lin_u16_buf", `LambekStd.LinU16Buf), ("LambekStd.lin_u32_buf", `LambekStd.LinU32Buf),
  ("LambekStd.lin_u64_buf", `LambekStd.LinU64Buf), ("LambekStd.lin_u32_vec", `LambekStd.LinU32Vec),
  ("LambekStd.mut_u64_slice", `LambekStd.MutU64Slice),
  ("LambekStd.lin_u64_vec", `LambekStd.LinU64Vec), ("LambekStd.shared_counter", `LambekStd.SharedCounter)]

def word (n : Nat) : Ty :=
  .con "Word.word" [(List.range (Nat.log2 n)).foldl
    (fun t _ => Ty.con "Numeral_Type.bit0" [t]) (.con "Numeral_Type.num1" [])]

def boolTy := Ty.con "HOL.bool" []
def unitTy := Ty.con "Product_Type.unit" []
def token := Ty.con "LambekStd.io_token" []
def ioRes (t : Ty) := Ty.con "LambekStd.io_res" [t]
def pair (a b : Ty) := Ty.con "Product_Type.prod" [a,b]
def optTy (a : Ty) := Ty.con "Option.option" [a]
def ro := Ty.con "LambekStd.ro_bytes" []
def buf := Ty.con "LambekStd.lin_buf" []

structure Prim where
  name : Lean.Name
  dom : List Ty
  range : Ty
deriving Inhabited

/-- The same finite table controls both the audit and intrinsic selection. -/
def primitives : Std.HashMap String Prim := Id.run do
  let mut m : Std.HashMap String Prim := {}
  let widths := [8,16,32,64]
  let u := word 64
  for n in widths do
    let x := word n
    let ns := s!"UInt{n}".toName
    for (op,target) in [("add","add"),("sub","sub"),("mul","mul"),("div","div"),("mod","mod"),
        ("and","land"),("or","lor"),("xor","xor"),("complement","complement"),("shl","shiftLeft"),
        ("shr","shiftRight"),("eq","decEq"),("lt","decLt"),("le","decLe")] do
      let args := if op == "complement" then [x] else [x,x]
      let ret := if ["eq","lt","le"].contains op then boolTy else x
      m := m.insert s!"LambekWord.u{n}_{op}" ⟨ns.str target,args,ret⟩
    for k in widths do
      m := m.insert s!"LambekWord.u{k}_of_u{n}" ⟨ns.str s!"toUInt{k}",[x],word k⟩
  for op in ["clz32","clz64","ctz32","ctz64","popcnt32","popcnt64","bswap16","bswap32",
      "bswap64","bit_reverse","select32","select64","umulhi64","smulhi64"] do
    let x := word (if op.endsWith "64" then 64 else if op.endsWith "16" then 16 else 32)
    let k := if op.startsWith "select" then 3 else if op == "bit_reverse" || op.endsWith "hi64" then 2 else 1
    let target := if op == "bit_reverse" then "bitReverse" else op
    m := m.insert ("LambekWord." ++ op) ⟨(`LambekStd.BitOps).str target,List.replicate k x,x⟩
  for (n,ns) in handles do
    let t := Ty.con n []
    let vec := n.endsWith "vec"
    let ctr := ns == `LambekStd.SharedCounter
    let key := if ctr then "LambekStd.sc" else if t == ro then "LambekStd.ro" else n
    let x := word (if t == buf then 8 else if n.contains "16" then 16 else if n.contains "32" then 32 else 64)
    let a := Ty.var "a"
    let mut ops : List (String × String × List Ty × Ty) := []
    if t != ro && ns != `LambekStd.MutU64Slice then
      ops := [("alloc","alloc",[u],optTy t),("free","free",[t],unitTy),("free_then","freeThen",[t,a],a)]
    if ctr then ops := ("fetch_add","fetchAdd",[t,u],pair t u) :: ops
    else ops := ("len","len",[t],u) :: ops
    if t == ro then ops := [("empty","empty",[],ro),("slice","slice",[ro,u,u],ro)] ++ ops
    if t == buf || t == ro then
      ops := ("get_byte","getByte",[t,u],word 8) :: ops
      for k in [16,32,64] do
        ops := (s!"read_u{k}le",s!"readU{k}LE",[t,u],word k) :: ops
        if t == buf then ops := (s!"write_u{k}le",s!"writeU{k}LE",[t,word k],t) :: ops
    if t == buf then
      ops := [("set_byte","setByte",[t,u,x],t),("copy_from_ro","copyFromRo",[t,ro,u,u],t),
        ("extend_within","extendWithin",[t,u,u],t),("to_ro_bytes","toRoBytes",[t],ro)] ++ ops
    if vec || t == buf then
      ops := [("cap","cap",[t],u),("spare","spare",[t],u),("clear","clear",[t],t),
        ("reserve","reserve",[t,u],optTy t),("push","push",[t,x],t)] ++ ops
    if ns == `LambekStd.MutU64Slice then
      ops := [("get","get",[t,u],u),("set","set",[t,u,u],t)] ++ ops
    if vec || (n.endsWith "_buf" && t != buf) then
      ops := [("get","get",[t,u],x),("set","set",[t,u,x],t)] ++ ops
      ops := (if vec then ("truncate","truncate",[t,u],t) else ("fill","fill",[t,x],t)) :: ops
    for (op,target,args,ret) in ops do
      m := m.insert (key ++ "_" ++ op) ⟨ns.str target,args,ret⟩
  for (op,target,args,ret) in [("mono_nanos","monoNanos",[],u),("error_code","errorCode",[],u),
      ("emit_u64","emitU64",[u],unitTy),("read_fd","readFd",[u,buf,u],pair buf u),
      ("write_fd","writeFd",[u,buf,u,u],pair buf u),("read_all_stdin","readAllStdin",[u],optTy buf),
      ("write_all_stdout","writeAllStdout",[buf],pair buf boolTy)] do
    m := m.insert ("LambekStd.io_" ++ op) ⟨(`LambekStd.Io).str target,args ++ [token],ioRes ret⟩
  return m

def tables := [("LambekStd.ro_of_u8_list",8),("LambekStd.ro_of_u16_list",16),("LambekStd.ro_of_u32_list",32)]
def literals := ["Word.zero_word_inst.zero_word","Word.one_word_inst.one_word",
  "Word.uminus_word_inst.uminus_word","Word.of_int"]

private def builtin : Sym → Bool
  | .tyco n => (handles.lookup n).isSome || ["fun","Word.word","Numeral_Type.bit0","Numeral_Type.bit1",
      "Numeral_Type.num1","HOL.bool","Product_Type.unit","Product_Type.prod","Option.option","List.list",
      "String.char","LambekStd.io_token","LambekStd.io_res","Int.int","Num.num"].contains n
  | .const n => primitives.contains n || (tables.lookup n).isSome || literals.contains n ||
      ["Int.Pos","Int.Neg","Num.num.One","Num.num.Bit0","Num.num.Bit1","HOL.False","HOL.True","HOL.conj",
       "HOL.disj","HOL.implies","Product_Type.Unity","Product_Type.Pair","Option.option.None","Option.option.Some",
       "List.list.Nil","List.list.Cons","List.append","String.char.Char","LambekStd.ro_of_string",
       "LambekStd.io_res.IoRes","LambekStd.io_token.IoTok","LambekStd.fork_join2",
       "LambekStd.fork_join2_work","LambekStd.fork_join2_mut","LambekStd.lin_u64_vec_with_mut_slice"].contains n
  | _ => false

private abbrev D := StateT (List Sym) (Except String)

private def ref (s : Sym) : D Unit := modify (s :: ·)

private def vname (v : String) : D String := do
  if v.isEmpty || v.startsWith "'" then throw "invalid vname"
  return v

private def names (xs : List Sexp) : D (List String) := xs.mapM fun
  | .str v => vname v
  | _ => throw "expected name"

private def vars (xs : List Sexp) : D Vars := xs.mapM fun
  | .list [.str v,.list cs] => do
    let sort ← names cs
    for c in sort do ref (.cls c)
    return (← vname v,sort)
  | _ => throw "invalid sort"

private def relations (xs : List Sexp) : D (List Rel) := xs.mapM fun
  | .list [.str a,.str b] => do ref (.rel a b); return (a,b)
  | _ => throw "invalid class relation"

private partial def ty : Sexp → D Ty
  | .list [.atom "tcon",.str n,.list args] => do
    ref (.tyco n)
    if n == "fun" && args.length != 2 then throw "invalid arrow"
    return .con n (← args.mapM ty)
  | .list [.atom "tvar",.str v] => do return .var (← vname v)
  | _ => throw "invalid itype"

mutual
private partial def dict : Sexp → D Dict
  | .list [.atom "dict",.list rs,.list [.atom "dconst",.str n,.str c,.list args]] => do
    ref (.inst c n)
    return .global (← relations rs) n c (← dictArgs args)
  | .list [.atom "dict",.list rs,.list [.atom "dvar",.str v,.int (.ofNat i),.int (.ofNat l),.str c]] => do
    if i ≥ l then throw "invalid dictionary index"
    ref (.cls c)
    return .local (← relations rs) (← vname v) i l c
  | _ => throw "invalid dictionary"

private partial def dictArgs (xs : List Sexp) : D (List (Ty × List Dict)) := xs.mapM fun
  | .list [t,.list ds] => do return (← ty t, ← ds.mapM dict)
  | _ => throw "invalid dictionary arguments"
end

private def constant : Sexp → D Const
  | .list [.atom "const",.str n,.list ts,.list ds,.list dom,r] => do
    ref (.const n)
    let rows ← ds.mapM fun
      | .list xs => xs.mapM dict
      | _ => throw "invalid dictss"
    return ⟨n,← ts.mapM ty,rows,← dom.mapM ty,← ty r⟩
  | _ => throw "invalid constant"

private partial def term : Sexp → D Term
  | .list (.atom "const" :: xs) => do return .const (← constant (.list (.atom "const" :: xs)))
  | .list [.atom "var",.str v] => do return .var (← vname v)
  | .list [.atom "wild"] => return .wild
  | .list [.atom "app",f,x] => do return .app (← term f) (← term x)
  | .list [.atom "abs",v,t,b,r] => do
    let name ← match v with
      | .atom "none" => pure none
      | .list [.atom "some",.str x] => some <$> vname x
      | _ => throw "invalid binder"
    return .abs name (← ty t) (← term b) (← ty r)
  | .list [.atom "case",x,t,.list arms] => do
    let alts ← arms.mapM fun
      | .list [p,b] => do return (← term p,← term b)
      | _ => throw "invalid case clause"
    return .cases (← term x) (← ty t) alts
  | _ => throw "invalid iterm"

private def params (xs : List Sexp) : D Params := xs.mapM fun
  | .list [.str n,c,.int (.ofNat k)] => do ref (.const n); return (n,← constant c,k)
  | _ => throw "invalid class instance parameter"

private def decl : Sexp → D (Sym × Decl)
  | .list [.atom "datatype",.str n,.list vs,.list cs] => do
    let ctors ← cs.mapM fun
      | .list [.str c,.list co,.list fs] => do
        ref (.const c)
        return Ctor.mk c (← names co) (← fs.mapM ty)
      | _ => throw "invalid constructor"
    return (.tyco n,.data (← names vs) ctors)
  | .list [.atom "datatypecons",.str c,.str n] => do ref (.tyco n); return (.const c,.ctor n)
  | .list [.atom "class",.str c,.str v,.list rs,.list ps] => do
    let fields ← ps.mapM fun
      | .list [.str n,t] => do ref (.const n); return (n,← ty t)
      | _ => throw "invalid class parameter"
    return (.cls c,.cls (← vname v) (← relations rs) fields)
  | .list [.atom "classrel",.str a,.str b] => do
    ref (.cls a); ref (.cls b); return (.rel a b,.rel)
  | .list [.atom "classparam",.str n,.str c] => do ref (.cls c); return (.const n,.param c)
  | .list [.atom "classinst",.str c,.str n,.list vs,.list [.atom "super",.list supers],
      .list [.atom "params",.list ps],.list [.atom "super_params",.list sps]] => do
    ref (.cls c); ref (.tyco n)
    let ss ← supers.mapM fun
      | .list [.str sup,.list args] => do ref (.inst sup n); return (sup,← dictArgs args)
      | _ => throw "invalid superclass"
    return (.inst c n,.inst ⟨← vars vs,ss,← params ps,← params sps⟩)
  | .list [.atom "fun",.str n,.list [.atom "scheme",.list vs,t],.list (.atom "clauses" :: cs)] => do
    if cs.isEmpty then throw s!"{n}: empty clauses (code abort)"
    let clauses ← cs.mapM fun
      | .list [.list ps,b] => do return (← ps.mapM term,← term b)
      | _ => throw "invalid function clause"
    return (.const n,.fn (← vars vs) (← ty t) clauses)
  | _ => throw "unknown or malformed statement (NoStmt forbidden)"

private def entry : Sexp → D Sym
  | .list [.atom "const",.str n] => return .const n
  | .list [.atom "tyco",.str n] => return .tyco n
  | .list [.atom "class",.str n] => return .cls n
  | .list [.atom "classrel",.str a,.str b] => return .rel a b
  | .list [.atom "classinst",.str a,.str b] => return .inst a b
  | .list [.atom "module",.str n] => return .mod n
  | _ => throw "invalid entry symbol"

def decode (s : Sexp) : Except String Program := do
  let .list [.atom "thingol",.atom "v1",audit,.list (.atom "entries" :: es),
      .list (.atom "decls" :: ds)] := s | throw "expected thingol v1"
  unless audit == .list [.atom "audit",.list [.atom "isabelle",.str "Isabelle2026"],
      .list [.atom "axioms",.atom "baseline_hol"],.list [.atom "oracles",.atom "none"],
      .list [.atom "sorry",.atom "false"]] do throw "Thingol audit failed"
  let (entries,_) ← (es.mapM entry).run []
  let (pairs,refs) ← (ds.mapM decl).run entries
  let mut decls : Std.HashMap Sym Decl := {}
  for (sym,val) in pairs do
    if (decls : Std.HashMap Sym Decl).contains sym then throw s!"duplicate declaration {repr sym}"
    decls := decls.insert sym val
  for sym in refs ++ pairs.map Prod.fst do
    if sym == .const "Code.abort" || sym == .const "HOL.undefined" then throw s!"forbidden {repr sym}"
    unless decls.contains sym || builtin sym || (sym matches .mod _) do
      throw s!"missing symbol {repr sym}"
  return ⟨entries,decls⟩

end LambekExtract.Isabelle.Thingol
