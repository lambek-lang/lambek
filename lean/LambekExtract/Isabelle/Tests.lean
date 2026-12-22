import LambekExtract.TestExpr
import LambekExtract.Isabelle.Frontend
import LambekVM.VM

namespace LambekExtract.Isabelle.Tests

private abbrev E := Except String
private def q (s : String) := "\"" ++ s ++ "\""
private def group (xs : List String) := "(" ++ String.intercalate " " xs ++ ")"
private def con (n : String) (xs : List String := []) := group ["tcon",q n,group xs]
private def arr (xs : List String) (r : String) := xs.foldr (fun a b => con "fun" [a,b]) r
private def w (depth : Nat) := con "Word.word" [(List.range depth).foldl
  (fun t _ => con "Numeral_Type.bit0" [t]) (con "Numeral_Type.num1")]
private def u := w 6
private def bit := con "HOL.bool"
private def unit := con "Product_Type.unit"
private def buf := con "LambekStd.lin_buf"
private def ro := con "LambekStd.ro_bytes"
private def opt (t : String) := con "Option.option" [t]
private def pair (a b : String) := con "Product_Type.prod" [a,b]
private def tok := con "LambekStd.io_token"
private def io (a : String) := con "LambekStd.io_res" [a]
private def v (n : String) := group ["var",q n]
private def wild := "(wild)"
private def cst (n : String) (dom : List String) (r : String)
    (ts : List String := []) (ds : List String := []) :=
  group ["const",q n,group ts,group ds,group dom,r]
private def app (f : String) (xs : List String) := xs.foldl (fun g x => group ["app",g,x]) f
private def call (n : String) (args : List (String × String)) (r : String) :=
  app (cst n (args.map Prod.fst) r) (args.map Prod.snd)
private def cases (x t : String) (arms : List (String × String)) :=
  group ["case",x,t,group (arms.map fun (a,b) => group [a,b])]
private def fn (n : String) (dom : List String) (r : String)
    (cs : List (List String × String)) (vs := "()") :=
  group ["fun",q n,group ["scheme",vs,arr dom r],
    group ("clauses" :: cs.map fun (ps,b) => group [group ps,b])]
private def audit := "(audit (isabelle \"Isabelle2026\") (axioms baseline_hol) (oracles none) (sorry false))"
private def file (ds : List String) (es : List String := ["main"]) :=
  group ["thingol","v1",audit,group ("entries" :: es.map fun n => group ["const",q n]),group ("decls" :: ds)]
private def main (x : String) (ds : List String := []) (r := u) :=
  file (fn "main" [] r [([],x)] :: ds)

private def zero (t := u) := cst "Word.zero_word_inst.zero_word" [] t
private def one (t := u) := cst "Word.one_word_inst.one_word" [] t
private def minusOne := call "Word.uminus_word_inst.uminus_word" [(u,one)] u
private def num42 (neg : Bool) (t := u) :=
  let num := con "Num.num"
  let z := con "Int.int"
  let digits := [0,1,0,1,0].foldl (fun x i => call s!"Num.num.Bit{i}" [(num,x)] num) (cst "Num.num.One" [] num)
  call "Word.of_int" [(z,call (if neg then "Int.Neg" else "Int.Pos") [(num,digits)] z)] t
private def op (n x y : String) (r := u) := call ("LambekWord.u64_" ++ n) [(u,x),(u,y)] r
private def tr := cst "HOL.True" [] bit
private def fl := cst "HOL.False" [] bit
private def cond (x a b : String) := cases x bit [(tr,a),(fl,b)]
private def noneOf (t : String) := cst "Option.option.None" [] (opt t) [t] ["()"]
private def someOf (t x : String) := app (cst "Option.option.Some" [t] (opt t) [t] ["()"]) [x]
private def mkPair (a b x y : String) := app (cst "Product_Type.Pair" [a,b] (pair a b) [a,b] ["()","()"]) [x,y]

private def build (src : String) (optimized := false) := buildThingolProg src "main" optimized

private def rejects (src expected : String) : E Unit := do
  match build src with
  | .error msg => unless msg.contains expected do throw s!"expected {expected}, got {msg}"
  | .ok _ => throw s!"accepted invalid input, expected {expected}"

private def run (src : String) (answer : UInt64) (log : List UInt64 := []) : E Unit := do
  for optimize in [false,true] do
    let prog ← build src optimize
    let result := LambekVM.runSolo prog
    unless result.outcome == some (.halted [.word answer] log []) && result.liveHeapBlocks == 0 do
      throw s!"expected {answer}, got {repr result.outcome}, {repr result.error}, live {result.liveHeapBlocks}"

#guard (Sexp.parse "(dog -42 \"a\\n\\r\\t\\\"\\\\\")").toOption ==
  some (.list [.atom "dog",.int (-42),.str "a\n\r\t\"\\"])
#guard (Sexp.parse "\n )" matches .error "2:2: unexpected ')'")
#guard (Sexp.parse "\"\\x\"").toOption.isNone
#guard (Sexp.parse "é").toOption.isNone
#guard (Sexp.parse (String.ofList (List.replicate 10000 '(' ++ List.replicate 10000 ')'))).toOption.isSome

private def scalarTests : E Unit := do
  for (x,y) in [(zero,0),(one,1),(minusOne,0xffffffffffffffff),(num42 false,42),
      (num42 true,0xffffffffffffffd6)] do run (main x) y
  let negate := fun x => call "Word.uminus_word_inst.uminus_word" [(u,x)] u
  run (main (negate (num42 false))) 0xffffffffffffffd6
  rejects (main (negate (num42 false (w 5)))) "word literal width mismatch"
  let complement := call "LambekWord.u64_complement" [(u,zero)] u
  run (main (op "add" complement one)) 0
  run (main (op "shr" (op "shl" one (num42 false)) one)) (2^41)
  run (main (op "div" one zero)) 0
  run (main (op "mod" one zero)) 1
  let boolDecl := "(datatype \"HOL.bool\" () ((\"HOL.True\" () ()) (\"HOL.False\" () ())))"
  run (main (cond tr one zero) [boolDecl]) 1
  run (main (cond fl one zero) [boolDecl]) 0
  run (main (op "add" (cond fl one (num42 false)) one)) 43
  let loop := fn "diverge" [bit] bit [([v "x"],call "diverge" [(bit,v "x")] bit)]
  for (n,b,answer) in [("conj",fl,0),("disj",tr,1),("implies",fl,1)] do
    let guarded := call ("HOL." ++ n) [(bit,b),(bit,call "diverge" [(bit,tr)] bit)] bit
    run (main (cond guarded one zero) [loop]) answer
  let eta := fn "eta" [u,u] u [([],cst "LambekWord.u64_add" [u,u] u)]
  run (main (call "eta" [(u,one),(u,one)] u) [eta]) 2
  let choose := fn "choose" [opt bit,bit] u [([someOf bit tr,wild],one),
    ([someOf bit wild,fl],num42 false),([wild,wild],zero)]
  run (main (call "choose" [(opt bit,someOf bit fl),(bit,fl)] u) [choose]) 42
  let unity := cst "Product_Type.Unity" [] unit
  let p := mkPair unit u unity (num42 false)
  run (main (cases p (pair unit u) [(mkPair unit u unity (v "a"),v "a")])) 42

#eval IO.ofExcept scalarTests


private def alloc (n t x : String) := call ("LambekStd." ++ n ++ "_alloc") [(u,x)] (opt t)
private def len (n t b : String) := call ("LambekStd." ++ n ++ "_len") [(t,b)] u
private def freeThen (n t b x : String) (r := u) :=
  app (cst ("LambekStd." ++ n ++ "_free_then") [t,r] r [r] ["()"]) [b,x]
private def unpack (t x name fail success : String) :=
  cases x (opt t) [(noneOf t,fail),(someOf t (v name),success)]
private def withBuf (n t name body : String) :=
  unpack t (alloc n t one) name zero body

private def linearTests : E Unit := do
  let n := "lin_buf"
  let b := v "b"
  let a := v "a"
  let keep := fn "keep" [opt buf] (opt buf) [([v "s"],
    unpack buf (v "s") "b" (v "s") (someOf buf b))]
  let null := call "keep" [(opt buf,alloc n buf zero)] (opt buf)
  let src := main (unpack buf null "b" one (freeThen n buf b zero)) [keep]
  let prog ← build src
  unless prog.packs.any (fun (_,pd) => pd.disc == .nicheNull 0) do throw "missing Option niche"
  run src 1
  let f := fn "consume" [buf,u] u [([b,v "x"],freeThen n buf b (op "add" (len n buf b) (v "x")))]
  let push := call "LambekStd.lin_buf_push" [(buf,b),(w 3,one (w 3))] buf
  let payload := cond tr (op "add" (len n buf a) (len n buf b)) zero
  let args := [(buf,push),(u,freeThen n buf a payload)]
  let second := unpack buf (alloc n buf one) "b" (freeThen n buf a zero) (call "consume" args u)
  run (main (withBuf n buf "a" second) [f]) 1
  for family in ["lin_u32_buf","lin_u32_vec"] do
    let ty := con ("LambekStd." ++ family)
    let upd := if family.endsWith "buf" then "_fill" else "_push"
    let updated := call ("LambekStd." ++ family ++ upd) [(ty,b),(w 5,num42 false (w 5))] ty
    let forward := freeThen family ty updated (len family ty b)
    run (main (withBuf family ty "b" forward)) (if family.endsWith "buf" then 1 else 0)
  let release := freeThen n buf b (cst "Product_Type.Unity" [] unit) unit
  let finish := cases release unit [(cst "Product_Type.Unity" [] unit,one)]
  run (main (withBuf n buf "b" finish)) 1
  let f1 := freeThen n buf a (len n buf b)
  let f2 := freeThen n buf b (len n buf a)
  rejects (main (withBuf n buf "a" (withBuf n buf "b" (op "add" f1 f2)))) "cyclic sibling"
  rejects (main (withBuf n buf "b" (op "add" (freeThen n buf b zero) (freeThen n buf b one)))) "use after move"
  rejects (main (withBuf n buf "b" one)) "leaked"
  let escape := call "LambekStd.lin_buf_to_ro_bytes" [(buf,b)] ro
  rejects (file [fn "main" [buf] ro [([b],escape)]]) "escaping toRoBytes"

#eval IO.ofExcept linearTests

private def hasLoop (p : LambekSpec.Prog) : Bool :=
  p.funcs.any fun f =>
    countNodes (· matches .loop ..) f.body != 0 &&
    countNodes (· matches .contLoop ..) f.body != 0 &&
    countNodes (· matches .call ..) f.body == 0

private def hasSpawn (p : LambekSpec.Prog) : Bool :=
  p.funcs.any fun f => countNodes (· matches .branch (.brSpawn ..) _) f.body != 0

private def loopTests : E Unit := do
  for r in [u,unit] do
    let x := v "x"
    let recur := call "count" [(u,op "sub" x one)] r
    let stop := if r == u then one else cst "Product_Type.Unity" [] unit
    let loop := fn "count" [u] r [([x],cond (op "eq" x zero bit) stop recur)]
    let go := call "count" [(u,num42 false)] r
    let src := main (if r == u then go else cases go unit [(stop,one)]) [loop]
    unless hasLoop (← build src) do throw "expected a self-tail loop with contLoop"
    run src 1
  let a := fn "a" [bit] u [([tr],call "b" [(bit,fl)] u),([fl],one)]
  let b := fn "b" [bit] u [([tr],call "a" [(bit,fl)] u),([fl],num42 false)]
  let src := main (call "a" [(bit,tr)] u) [a,b]
  let fo ← extractThingolSingle src "main"
  unless fo.funcs.map FoFunc.isRecursive == #[false,true,true] do throw "incorrect recursive SCC"
  run src 42

#eval IO.ofExcept loopTests

private def staticTests : E Unit := do
  for (depth,width) in [(3,8),(4,16),(5,32)] do
    let t := w depth
    let list := con "List.list" [t]
    let nil := cst "List.list.Nil" [] list [t] ["()"]
    let xs := [num42 false t,one t].foldr (fun a l =>
      app (cst "List.list.Cons" [t,list] list [t] ["()"]) [a,l]) nil
    let tbl := call s!"LambekStd.ro_of_u{width}_list" [(list,xs)] ro
    let read := call "LambekStd.ro_get_byte" [(ro,cst "table" [] ro),(u,zero)] (w 3)
    let src := main (call "LambekWord.u64_of_u8" [(w 3,read)] u) [fn "table" [] ro [([],tbl)]]
    let p ← build src
    let bytes : List UInt8 := 42 :: List.replicate (width / 8 - 1) 0 ++ [1] ++ List.replicate (width / 8 - 1) 0
    unless p.statics.map (·.bytes) == [bytes] do throw "incorrect little-endian static table"
    run src 42

#eval IO.ofExcept staticTests

private def forkTests : E Unit := do
  let args := [ro,u,u]
  let worker := fn "worker" args u [([wild,v "l",v "h"],op "sub" (v "h") (v "l"))]
  let empty := cst "LambekStd.ro_empty" [] ro
  let callFork := call "LambekStd.fork_join2"
    [(arr args u,cst "worker" args u),(ro,empty),(u,zero),(u,one),(u,one),(u,num42 false)] (pair u u)
  let sum := cases callFork (pair u u) [(mkPair u u (v "x") (v "y"),op "add" (v "x") (v "y"))]
  for optimized in [false,true] do
    let p ← build (main sum [worker]) optimized
    unless hasSpawn p do throw "fork_join2 did not emit brSpawn"
  let ctr := con "LambekStd.shared_counter"
  let k := v "k"
  let dom := [ro,ro,ro,ctr,u,u]
  let ret := pair ctr u
  let fetch := call "LambekStd.sc_fetch_add" [(ctr,k),(u,one)] ret
  let work := fn "work" dom ret [([wild,wild,wild,k,wild,wild],fetch)]
  let payload := pair u u
  let spawn := call "LambekStd.fork_join2_work"
    [(arr dom ret,cst "work" dom ret),(ro,empty),(ro,empty),(ro,empty),(ctr,k),
     (u,zero),(u,one),(u,one),(u,num42 false)] (pair ctr payload)
  let pat := mkPair ctr payload k (mkPair u u (v "x") (v "y"))
  let join := cases spawn (pair ctr payload) [(pat,freeThen "sc" ctr k (op "add" (v "x") (v "y")))]
  let source := main (unpack ctr (alloc "sc" ctr zero) "k" zero join) [work]
  for optimized in [false,true] do
    let p ← build source optimized
    unless hasSpawn p do throw "fork_join2_work did not emit brSpawn"

#eval IO.ofExcept forkTests

namespace Slice

private def sl := con "LambekStd.mut_u64_slice"
private def vec := con "LambekStd.lin_u64_vec"
private def s := v "s"
private def b := v "b"
private def i := v "i"
private def n := v "n"
private def x := v "x"
private def y := v "y"
private def lt (a b : String) := op "lt" a b bit
private def eq (a b : String) := op "eq" a b bit
private def add (a b : String) := op "add" a b
private def dec (a : String) := op "sub" a one
private def two := add one one
private def three := add two one
private def four := add two two
private def bind (name t val body : String) := cases val t [(v name,body)]
private def get (a j : String) := call "LambekStd.mut_u64_slice_get" [(sl,a),(u,j)] u
private def set (a j z : String) := call "LambekStd.mut_u64_slice_set" [(sl,a),(u,j),(u,z)] sl
private def push (a z : String) := call "LambekStd.lin_u64_vec_push" [(vec,a),(u,z)] vec
private def read (j : String) := call "LambekStd.lin_u64_vec_get" [(vec,b),(u,j)] u
private def release (z : String) := freeThen "lin_u64_vec" vec b z
private def worker (name : String) := (arr [sl,u] sl,cst name [sl,u] sl)
private def fork (name m a d : String) := call "LambekStd.fork_join2_mut"
  [worker name,(sl,s),(u,m),(u,a),(u,d)] sl
private def withSlice (name a d : String) := call "LambekStd.lin_u64_vec_with_mut_slice"
  [worker name,(vec,a),(u,d)] vec
private def allocVec (k body : String) := unpack vec (alloc "lin_u64_vec" vec k) "b" one body

/-- An empty fork, a clamped cut, a genuine split and a truncated vector. -/
def edges : String :=
  let put := fn "put" [sl,u] sl [([s,x],bind "n" u (len "mut_u64_slice" sl s)
    (set (set s n minusOne) zero (add (add x n) (get s n))))]
  let edge := fn "edge" [sl,u] sl [([s,i],fork "put" i one two)]
  let apply := fun a k => withSlice "edge" a k
  let trunc := call "LambekStd.lin_u64_vec_truncate" [(vec,b),(u,one)] vec
  let ok := cond (eq x two) (cond (eq y (add (add two four) four))
    (cond (eq (read zero) three) zero one) one) one
  let test := bind "b" vec (apply b zero) <|
    bind "b" vec (apply (push b two) minusOne) <| bind "x" u (read zero) <|
    bind "b" vec (apply (push (push b three) four) one) <|
    bind "y" u (add (add (read zero) (read one)) (read two)) <|
    bind "b" vec (apply trunc zero) (release ok)
  main (allocVec four test) [put,edge]

private def partition :=
  let lo := v "lo"
  let hi := v "hi"
  let p := v "p"
  let j := v "j"
  let ret := pair sl u
  let recur := fun a l h => call "partition" [(sl,a),(u,l),(u,h),(u,p)] ret
  let stop := fun k => mkPair sl u s k
  let swap := set (set s lo y) j x
  let step := bind "x" u (get s lo) <| bind "j" u (dec hi) <| bind "y" u (get s j) <|
    cond (lt x p) (recur s (add lo one) hi) <|
    cond (lt p y) (recur s lo j) <| cond (lt lo j) (recur swap (add lo one) j) (stop hi)
  fn "partition" [sl,u,u,u] ret [([s,lo,hi,p],cond (lt lo hi) step (stop lo))]

private def insertion :=
  let shift := call "insert" [(sl,set s i y),(u,dec i),(u,x)] sl
  let step := bind "y" u (get s (dec i)) (cond (lt x y) shift (set s i x))
  fn "insert" [sl,u,u] sl [([s,i,x],cond (lt zero i) step (set s zero x))]

private def smallSort :=
  let next := call "insert" [(sl,s),(u,i),(u,get s i)] sl
  let recur := call "smallSort" [(sl,next),(u,add i one)] sl
  fn "smallSort" [sl,u] sl [([s,i],cond (lt i (len "mut_u64_slice" sl s)) recur s)]

private def quicksort :=
  let d := v "d"
  let pivot := get s (op "div" (dec n) two)
  let part := call "partition" [(sl,s),(u,zero),(u,n),(u,pivot)] (pair sl u)
  let spawn := cases part (pair sl u) [(mkPair sl u s i,fork "sort" i (dec d) (dec d))]
  let step := bind "n" u (len "mut_u64_slice" sl s) (cond (lt one n) spawn s)
  let leaf := call "smallSort" [(sl,s),(u,one)] sl
  fn "sort" [sl,u] sl [([s,d],cond (lt zero d) step leaf)]

private def power (k : String) := op "shl" one k
private def fill :=
  let multiplier := add (power (add (add four four) three)) (add four one)
  let value := op "mod" (add (op "mul" i multiplier) three) n
  let recur := call "fill" [(vec,push b value),(u,add i one),(u,n)] vec
  fn "fill" [vec,u,u] vec [([b,i,n],cond (lt i n) recur b)]

private def checkSorted :=
  let recur := call "check" [(vec,b),(u,add i one),(u,add y x),(u,n)] u
  let step := bind "x" u (read i) (cond (eq x i) recur (release one))
  let expected := op "div" (op "mul" n (dec n)) two
  let done := release (cond (eq y expected) zero one)
  fn "check" [vec,u,u,u] u [([b,i,y,n],cond (lt i n) step done)]

def sortTest (large : Bool) : String :=
  let size := if large then power (add (add four four) four) else four
  let start := call "fill" [(vec,b),(u,zero),(u,n)] vec
  let sorted := withSlice "sort" start (if large then four else two)
  let check := call "check" [(vec,b),(u,zero),(u,zero),(u,n)] u
  let test := bind "b" vec sorted (cond (eq (len "lin_u64_vec" vec b) n) check (release one))
  main (bind "n" u size (allocVec n test)) [fill,partition,insertion,smallSort,quicksort,checkSorted]

/-- Inject an IO site after token erasure to test the shared worker boundary. -/
def rejectIo : E Unit := do
  let p ← extractThingolSingle edges "main"
  let fs := p.funcs.map fun f =>
    if f.origName == `put then
      { f with body := .letVal 10000 .erased (.intrinsic `LambekStd.Io.emitU64 [f.params[1]!.1]) f.body }
    else f
  match buildVerifiedProg { p with funcs := fs } false with
  | .error msg => unless msg.contains "forkJoin2Mut: worker requires IO" do throw msg
  | .ok _ => throw "accepted an IO worker"

-- Return a copyable pair alongside the original interval, then join
-- two such results before projecting. The recursive call is non-tail.
private def nested : String :=
  let payload := pair u u
  let result := pair sl payload
  let pat := mkPair sl payload s (mkPair u u x y)
  let invoke := fun k => call "rec" [(sl,s),(u,k)] result
  let make := fun a => mkPair sl payload s (mkPair u u a one)
  let step := cases (invoke (dec n)) result [(pat,make (add x y))]
  let recFn := fn "rec" [sl,u] result [([s,n],cond (eq n zero) (make zero) step)]
  let choose := cond (eq i zero) (invoke one) (invoke two)
  let write := cases choose result [(pat,set s zero (add x y))]
  let work := fn "write" [sl,u] sl [([s,i],write)]
  let test := bind "b" vec (withSlice "write" (push b zero) one) (release (read zero))
  main (allocVec one test) [recFn,work]

private def tests : E Unit := do
  rejectIo
  run nested 3
  let p ← extractThingolSingle nested "main"
  let layouts ← computeLayouts p.adts
  for (a,id) in p.adts.toList.zipIdx do
    if (Linear.slicePayload? p.adts (.adt id)).isSome then
      unless a.name == `Prod && (layouts.packs.lookup? id).isNone do throw "existentially packed slice"
  let invalid := file [fn "main" [sl,u] sl [([s,i],bind "t" sl (set s i one) (set s i two))]]
  rejects invalid "use after move"
  for op in ["alloc","free","freeThen"] do
    let bad := p.funcs.map fun f =>
      if f.origName == `write then
        let prim := FoRhs.intrinsic ((`LambekStd.MutU64Slice).str op) [f.params[0]!.1]
        { f with body := .letVal 10000 .erased prim f.body }
      else f
    match Linear.checkProg { p with funcs := bad } with
    | .error msg => unless msg.contains "invalid scoped MutU64Slice" do throw msg
    | .ok _ => throw s!"accepted MutU64Slice.{op}"
  rejects (file [fn "main" [sl] u [([s],len "mut_u64_slice" sl s)]]) "leaked"
  rejects (file [fn "main" [sl] (opt sl) [([s],someOf sl s)]]) "cannot pack MutU64Slice"
  rejects (file [fn "main" [sl,sl] sl [([s,x],s)]]) "at most one"
  for src in [edges, sortTest false] do
    for optimized in [false,true] do
      let p ← build src optimized
      LambekSpec.verifyProg p
      unless hasSpawn p do throw "missing slice spawn"
      let schedule := List.replicate 8192 ({tid := 0, spawnSuccess := false} : LambekSpec.SchedChoice)
      let r := LambekVM.runSolo p [] {mode := .trace schedule}
      unless r.outcome == some (.halted [.word 0] [] []) && r.liveHeapBlocks == 0 do
        throw s!"slice fallback: {repr r.outcome}, {repr r.error}, leaks {r.liveHeapBlocks}"

#eval IO.ofExcept tests

end Slice


private def ioRes (t x s : String) := app (cst "LambekStd.io_res.IoRes" [t,tok] (io t) [t] ["()"]) [x,s]
private def ioMain (x : String) := file [fn "main" [tok] (io u) [([v "s"],x)]]
private def emit (s : String) := call "LambekStd.io_emit_u64" [(u,num42 false),(tok,s)] (io unit)

private def ioTests : E Unit := do
  let s := v "s"
  let t := v "t"
  let b := v "b"
  let r := v "r"
  let step := cases (emit s) (io unit) [(ioRes unit wild t,ioRes u one t)]
  run (ioMain step) 1 [42]
  let read := call "LambekStd.io_read_all_stdin" [(u,num42 false),(tok,s)] (io (opt buf))
  let write := call "LambekStd.io_write_all_stdout" [(buf,b),(tok,t)] (io (pair buf bit))
  let finish := ioRes u (freeThen "lin_buf" buf b (cond (v "ok") zero one)) r
  let writeBody := cases write (io (pair buf bit))
    [(ioRes (pair buf bit) (mkPair buf bit b (v "ok")) r,finish)]
  let echo := cases read (io (opt buf))
    [(ioRes (opt buf) (noneOf buf) t,ioRes u one t),
     (ioRes (opt buf) (someOf buf b) t,writeBody)]
  let payload := pair buf u
  let readFd := call "LambekStd.io_read_fd" [(u,zero),(buf,b),(u,one),(tok,s)] (io payload)
  let writeFd := call "LambekStd.io_write_fd" [(u,one),(buf,b),(u,zero),(u,v "n"),(tok,t)] (io payload)
  let pat := mkPair buf u b (v "n")
  let done := ioRes u (freeThen "lin_buf" buf b (v "n")) r
  let copy := cases readFd (io payload) [(ioRes payload pat t,
    cases writeFd (io payload) [(ioRes payload pat r,done)])]
  let fd := ioMain (unpack buf (alloc "lin_buf" buf one) "b" (ioRes u zero s) copy)
  let clock := call "LambekStd.io_mono_nanos" [(tok,s)] (io u)
  let err := call "LambekStd.io_error_code" [(tok,t)] (io u)
  for optimized in [false,true] do
    let prog ← build (ioMain echo) optimized
    unless prog.hasExtern && !prog.externs.isEmpty do throw "missing IO syscalls"
    discard <| build fd optimized
    discard <| build (ioMain (cases clock (io u) [(ioRes u wild t,err)])) optimized
  let duplicate := mkPair (io unit) (io unit) (emit s) (emit s)
  rejects (file [fn "main" [tok] (pair (io unit) (io unit)) [([s],duplicate)]]) "duplicated io_token"
  rejects (file [fn "main" [tok] (pair tok tok) [([s],mkPair tok tok s s)]]) "duplicated io_token"
  rejects (file [fn "main" [tok] u [([s],one)]]) "dropped io_token"
  rejects (ioMain (cases s tok [(wild,ioRes u one s)])) "dropped io_token"
  run (ioMain (cases s tok [(t,ioRes u one t)])) 1
  rejects (ioMain (cases (emit s) (io unit) [(ioRes unit wild wild,ioRes u one s)])) "dropped io_token"
  rejects (file [fn "main" [tok,tok] (io unit) [([s,t],cond tr (emit s) (emit t))]]) "obligations differ"
  -- The second IO operation borrows b. Evaluating it before write would
  -- violate source order, whereas evaluating it after write would read a moved b.
  let logLen := call "LambekStd.io_emit_u64" [(u,len "lin_buf" buf b),(tok,s)] (io unit)
  let result := io (pair buf bit)
  let conflict := mkPair result (io unit) write logLen
  rejects (file [fn "main" [buf,tok,tok] (pair result (io unit)) [([b,s,t],conflict)]]) "cyclic sibling"

#eval IO.ofExcept ioTests

private def dictTests : E Unit := do
  let a := "(tvar \"a\")"
  let vs := "((\"a\" (\"C\")))"
  let root := "(class \"A\" \"a\" () ((\"flip\" " ++ arr [a] a ++ ")))"
  let high := "(class \"C\" \"a\" ((\"C\" \"B\")) ())"
  let mid := "(class \"B\" \"a\" ((\"B\" \"A\")) ())"
  let impl := group [q "flip",cst "LambekWord.u64_complement" [u] u,"1"]
  let inst := fun (cls sup params superParams : String) => group ["classinst",q cls,q "Word.word",
    "((\"w\" ()))",group ["super",sup],group ["params",params],group ["super_params",superParams]]
  let superOf := fun (n : String) => group [group [q n,"(((tvar \"w\") ()))"]]
  let instA := inst "A" "()" (group [impl]) "()"
  let instB := inst "B" (superOf "A") "()" (group [impl])
  let instC := inst "C" (superOf "B") "()" (group [impl])
  let width := (List.range 6).foldl (fun t _ => con "Numeral_Type.bit0" [t]) (con "Numeral_Type.num1")
  let concrete := group ["dict","()",group ["dconst",q "Word.word",q "C",group [group [width,"()"]]]]
  let make := fun (rs : String) =>
    let proj := group ["dict",rs,"(dvar \"a\" 0 1 \"C\")"]
    let invoke := app (cst "flip" [a] a [a] [group [proj]]) [v "x"]
    let generic := fn "generic" [a] a [([v "x"],invoke)] vs
    let x := app (cst "generic" [u] u [u] [group [concrete]]) [zero]
    main x [generic,root,mid,high,"(classparam \"flip\" \"A\")",
      "(classrel \"B\" \"A\")","(classrel \"C\" \"B\")",instA,instB,instC]
  run (make "((\"B\" \"A\") (\"C\" \"B\"))") 0xffffffffffffffff
  run (make "((\"C\" \"B\"))") 0xffffffffffffffff
  rejects (make "((\"C\" \"B\") (\"B\" \"A\"))") "cannot project"
  let swap := "(datatype \"Swap\" (\"a\" \"b\") ((\"Mk\" (\"b\" \"a\") ((tvar \"b\") (tvar \"a\")))))"
  let ty := con "Swap" [bit,u]
  let ctor := cst "Mk" [u,bit] ty [u,bit] ["()","()"]
  let x := cases (app ctor [num42 false,tr]) ty [(app ctor [v "x",v "b"],cond (v "b") (v "x") zero)]
  run (main x [swap,"(datatypecons \"Mk\" \"Swap\")"]) 42
  let bad := cst "Mk" [u,bit] ty [bit,u] ["()","()"]
  rejects (main (x.replace ctor bad) [swap,"(datatypecons \"Mk\" \"Swap\")"]) "wrong constructor"

#eval IO.ofExcept dictTests

private def failures : E Unit := do
  let src := main zero
  for (a,b) in [("sorry false","sorry true"),("oracles none","oracles some"),
      ("baseline_hol","custom"),("Isabelle2026","Isabelle2025")] do
    rejects (src.replace a b) "audit"
  rejects (src.replace "v1" "v2") "expected thingol v1"
  rejects (main zero ["(NoStmt \"x\")"]) "NoStmt"
  rejects (file [fn "main" [] u []]) "code abort"
  rejects (main (cst "LambekWord.u64_not" [] u)) "missing symbol"
  rejects (main zero [fn "unused" [] u [([],cst "hidden" [] u)]]) "missing symbol"
  for n in ["Code.abort","HOL.undefined"] do rejects (main (cst n [] u)) "forbidden"
  rejects (main (cases tr bit [(tr,one)])) "non-exhaustive"
  rejects (main (cases (noneOf u) (opt u) [(noneOf u,one)])) "non-exhaustive"
  rejects (main (group ["abs","(some \"x\")",u,v "x",u])) "higher-order closure"
  rejects (file [fn "main" [arr [u] u] u [([wild],zero)]]) "runtime type fun"
  for name in ["Nat.nat","Int.int","Num.num","Code_Numeral.integer","String.literal"] do
    rejects (file [group ["datatype",q name,"()","()"],fn "main" [con name] u [([wild],zero)]]) "runtime type"
  rejects (file ["(datatype \"Abstract\" () ())",fn "main" [con "Abstract"] u [([wild],one)]]) "uninterpreted"
  rejects (file ["(datatype \"R\" () ((\"Next\" () ((tcon \"R\" ())))))","(datatypecons \"Next\" \"R\")",
    fn "main" [con "R"] u [([wild],one)]]) "recursive unboxed"
  let t := "(tvar \"a\")"
  let grow := app (cst "grow" [opt t] u [opt t] ["()"]) [someOf t (v "x")]
  let poly := fn "grow" [t] u [([v "x"],grow)] "((\"a\" ()))"
  rejects (main (app (cst "grow" [u] u [u] ["()"]) [one]) [poly]) "polymorphic recursion"
  let defs := [fn "main" [] u [([],one)],fn "other" [] u [([],zero)]]
  let both ← extractThingol (file defs ["other","main"]) none
  unless both.map Prod.fst == ["other".toName,"main".toName] do throw "wrong entries"
  if (extractThingol (file defs []) none).toOption.isSome then throw "accepted empty entries"
  run (file defs []) 1

#eval IO.ofExcept failures

end LambekExtract.Isabelle.Tests
