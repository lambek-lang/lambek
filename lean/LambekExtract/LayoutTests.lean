import LambekExtract.Layout
import LambekExtract.Mono
import LambekBackend.Native.V5

namespace ExtractionTest
structure Rec where
  a : UInt8
  u : Unit
  h : True
  b : UInt64

def field (r : Rec) := r.b
def make (a : UInt8) (b : UInt64) : Rec := ⟨a, (), trivial, b⟩
@[noinline] def choose {α : Type u} (x : Option α) (d : α) := match x with
  | none => d
  | some y => y
def useChoose (p : UInt64 × UInt8) (x : Option UInt64) :=
  (choose x p.1, choose (some p.2) (0 : UInt8))
def arith (a b : UInt64) := if a < b then a + UInt64.ofNat 42 else a - b
partial def sum (n acc : UInt64) : UInt64 :=
  if n == 0 then acc else sum (n - 1) (acc + n)
def io (x : UInt64) : BaseIO UInt64 := pure (x + 1)
def res (a : UInt64) (w : IO.RealWorld) : EStateM.Result Empty IO.RealWorld UInt64 := .ok a w
def cmps (a b : UInt32) := (decide (a ≤ b), decide (a = b), compare a b)
def words : Array UInt32 := #[1, 23, 45]
def bytes : ByteArray := ⟨#[11, 12]⟩
def halves : Array UInt16 := #[1, 257, 65535]
def fromResult (r : EStateM.Result Empty IO.RealWorld UInt64) := match r with
  | .ok a _ => a
  | .error e _ => nomatch e
def mix (x y : UInt16) := ((x &&& y) ^^^ (~~~x)) >>> y
def throughIO (x : UInt64) : BaseIO UInt64 := do
  let r ← io x
  return r+1
inductive Answer (α : Type) where
  | no
  | yes (x : α)

def answer (x : UInt64) (b : Bool) : Except UInt8 (Answer UInt64) :=
  if b then .ok (.yes x) else .error 1

def wide (x : UInt8) := (x.toUInt64 <<< 4) + 1
def bools (a b : Bool) := !(a ^^ b)

@[noinline] def bad (f : UInt64 → UInt64) (x : UInt64) := f x
def badNat (x : Nat) := x + 1
def badArray (x : UInt32) := #[x]
def badString (x : String) := x
def badClosure (x : UInt64) := bad (· + x) x

namespace Arena

mutual
  inductive Tree where
    | leaf (n : Nat)
    | node (children : Forest)
  inductive Forest where
    | nil
    | cons (t : Tree) (ts : Forest)
end

mutual
  def count : Tree → Nat
    | .leaf n => n
    | .node ts => sumTrees ts
  def sumTrees : Forest → Nat
    | .nil => 0
    | .cons t ts => count t + sumTrees ts
end

-- Keep the generic boundary in .base, even with Lean's own specialization on.
@[noinline, nospecialize] def applyTwice (f : Nat → Nat) (x : Nat) := f (f x)
@[noinline] def plus (n x : Nat) := n + x
def captures (n m : Nat) : Nat :=
  applyTwice (plus n) m + applyTwice (plus m) n + applyTwice (fun x => n + m * x) n

@[noinline, nospecialize] def iterateFn (f : Nat → Nat) (x : Nat) : Nat → Nat
  | 0 => x
  | n+1 => iterateFn f (f x) n
def repeatPlus (x n : Nat) := iterateFn (plus x) x n

@[noinline, nospecialize] def growing (f : Nat → Nat) : Nat → Nat
  | 0 => f 1
  | n+1 => growing (fun x => f (f x)) n
def grows (x n : Nat) := growing (plus x) n

@[noinline, nospecialize] def loop {m : Type → Type} [Monad m] {ρ : Type}
    [ForIn m ρ Nat] (xs : ρ) (f : Nat → m Nat) : m Nat := do
  let mut acc := 0
  for x in xs do acc := acc + (← f x)
  return acc

def loops (n : Nat) (xs : List Nat) (ys : Array Nat) : Except String Nat := do
  let a := Id.run (loop xs (fun x => pure (x+n)))
  let b ← loop ys (fun x => if x < n then .ok x else .error "bound")
  let c := Id.run (loop [:n] (fun i => pure (i+b)))
  return a+b+c

def state (xs : List Nat) (n : Nat) : Nat :=
  ((do
    for x in xs do modify (· + x)
    get : StateM Nat Nat).run n).1

def stateLoop (xs : List Nat) (n : Nat) :=
  (loop (m := StateM Nat) xs fun x => do modify (· + x); get).run n

def lists (xs : List Nat) (n : Nat) : Option (List Nat × Nat) := do
  let ys := (xs.map (· + n)).filter (· != n)
  let z ← ys.find? (· > n)
  let ws ← ys.mapM fun x => if x == n then none else some (x*z)
  if ws.any (· == n) || ws.all (· < z) then none else
    return (ws.eraseDups, ← ws.foldlM (fun acc x => some (acc+x)) n)

def combine (xs : List Nat) (n : Nat) :=
  let ys := xs.flatMap (fun x => [x,n])
  let zs := ys.zipWith (· + ·) xs
  let ws := zs.filterMap (fun x => if x < n then some (x+n) else none)
  let a := ws.zipIdx.findSome? (fun (x,i) => if i == n then some x else none)
  a.bind fun x => some (ws.foldr (· + ·) x)

def strings (s t : String) : Bool :=
  s.startsWith t && !s.isEmpty && (s ++ t == t) && (s.utf8ByteSize == t.length)

def signed (a b : Int) (n : Nat) : Nat :=
  let x := a.tdiv b + b.tmod a - a.ediv b
  if x < -b || a == b then x.natAbs else (x * b).toNat + (UInt64.ofNat n).toNat

def arrayViews (xs : List Nat) (bs : ByteArray) (n : Nat) :=
  let ys := (xs.toArray ++ Array.replicate n n).reverse.extract 0 n
  if ys.any (· == n) && ys.all (· ≤ n) then ys.toList
  else bs.toList.map (fun x => x.toNat + ys.getD n 0)

def numbers (n : Nat) (i : Int) (s : String) : String :=
  let k := (n ^ 65 + n.log2) ^^^ (n >>> 1)
  let v := Int.emod (i - Int.ofNat k) (Int.negSucc n)
  if h : n < s.toUTF8.size then s!"{s}:{v}:{k}:{s.toUTF8[n]}" else String.ofList [Char.ofNat n]

def arrays (xs : Array Nat) (n : Nat) (b : ByteArray) : Array Nat × ByteArray := Id.run do
  let ys := ((xs.push n).modify n (· + n)).setIfInBounds 0 n
  let zs := ys.map (· + n)
  let k := zs.foldl (· + ·) n
  let mut out := b.push (UInt8.ofNat k)
  for i in [:out.size] do out := out.set! i (out[i]! + 1)
  return (zs, out ++ b.extract 0 n)

end Arena
end ExtractionTest

open Lean LambekExtract

namespace ExtractionTest

private def record (name : Name) (fields : List FoTy) : FoAdt :=
  ⟨name, [], [⟨name ++ `mk, fields⟩]⟩

private def option (ty : FoTy) : FoAdt :=
  ⟨`Option, [], [⟨`Option.none, []⟩, ⟨`Option.some, [ty]⟩]⟩

private def layouts : Except String Unit := do
  let adts : Array FoAdt := #[
    record `Mixed [.scalar .u8, .scalar .u64, .scalar .u16],
    option (.scalar .u32),
    ⟨`Except, [], [⟨`Except.error,[.scalar .u8]⟩, ⟨`Except.ok,[.adt 3]⟩]⟩,
    record `Prod [.scalar .u64, .scalar .u32],
    option (.handle .linBuf),
    record `Prod [.handle .linBuf, .scalar .u64],
    record `Unit [],
    record `Nested [.scalar .bool, .adt 0, .adt 1],
    option (.adt 5),
    record `Views [.handle .roBytes, .handle .roBytes],
    record `Arrays [.handle .linU16Buf, .handle .linU32Buf],
    ⟨`LargeEnum, [], (List.range 257).map fun i => ⟨.num `C i, []⟩⟩,
    ⟨`Except, [], [⟨`Except.error,[.scalar .u8]⟩, ⟨`Except.ok,[.handle .linBuf]⟩]⟩]
  let ⟨sc,ps⟩ ← computeLayouts adts
  validateLayouts sc ps
  let some mixed := sc.lookup? 0 | throw "missing Mixed"
  let [arm] := mixed.arms | throw "Mixed arm count"
  unless mixed.align == 8 && mixed.byteSize == 24 && arm.fields.map (·.off) == [0,8,16] &&
      arm.pads == [(1,7),(18,6)] && decide (mixed.disc = .unit) do throw "Mixed padding"
  let some opt := sc.lookup? 1 | throw "missing Option"
  unless opt.byteSize == 8 && opt.align == 4 && decide (opt.disc = .tag 0 .u8) &&
      opt.arms.map (·.pads) == [[(1,7)],[(1,3)]] do throw "Option UInt32 layout"
  let some result := sc.lookup? 2 | throw "missing Except"
  unless result.byteSize == 24 && result.arms.map (·.pads) == [[(2,22)],[(1,7)]] &&
      result.arms[1]?.any (fun a => decide (a.fields = [⟨8,.data 3⟩])) do throw "nested Except layout"
  unless (sc.lookup? 6).any (·.byteSize == 1) && (ps.lookup? 6).isNone &&
      (sc.lookup? 7).any (·.byteSize == 40) &&
      (sc.lookup? 11).any (fun c => decide (c.disc = .tag 0 .u16)) do
    throw "empty, nested or wide-tag layout"
  let some buf := ps.lookup? 4 | throw "missing Option LinBuf"
  unless (sc.lookup? 4).isNone && !buf.isCopy && buf.slotCount == 3 &&
      decide (buf.disc = .nicheNull 0) &&
      decide (LambekSpec.storableKind? buf = some [.optPtr,.word false,.word false]) do
    throw "Option LinBuf must use the cell pointer niche"
  let some prod := ps.lookup? 5 | throw "missing LinBuf product"
  unless prod.slotCount == 4 && decide (prod.disc = .unit) &&
      prod.arms[0]?.any (·.hiddenCaps.length == 3) && !prod.isCopy do throw "LinBuf product"
  unless (ps.lookup? 8).any (fun pd => !pd.isCopy && decide (pd.disc = .nicheNull 0)) &&
      (ps.lookup? 9).any (fun pd => pd.isCopy && pd.poolArity == 2) &&
      (ps.lookup? 10).any (fun pd => pd.slotCount == 6 && !pd.isCopy) &&
      (ps.lookup? 12).any (fun pd => decide (pd.disc = .tag)) do throw "nested handle packs"
  if let .ok _ := computeLayouts #[record `Loop [.adt 0]] then throw "accepted recursive ADT"
  if let .ok _ := validateLayouts [(0,{mixed with byteSize := 23})] [] then
    throw "accepted invalid geometry"
  if let .ok _ := validateLayouts [] [(4,{buf with slotCount := 1})] then
    throw "accepted invalid pack"

private partial def operations : FoExpr → List FoRhs
  | .letVal _ _ r k => r :: operations k
  | .letJp _ _ b k => operations b ++ operations k
  | .cases _ _ alts fallback =>
    (alts.flatMap fun | .alt _ _ b => operations b) ++ fallback.toList.flatMap operations
  | _ => []

private def hasJoin : FoExpr → Bool
  | .letVal _ _ _ k => hasJoin k
  | .letJp .. => true
  | _ => false

private def extract (name : Name) : CoreM FoProg := do
  let p ← match ← monomorphize name with
    | .error msg => throwError "{msg}"
    | .ok p => pure p
  if let .error msg := computeLayouts p.adts then throwError "{name}: {msg}"
  return p

private def testModule : CoreM Unit := do
  let p ← extract `ExtractionTest.useChoose
  let helpers := p.funcs.filter (·.origName == `ExtractionTest.choose)
  unless helpers.map (·.retTy) == #[.scalar .u64,.scalar .u8] &&
      helpers.all (fun f => f.params.length == 2 && (f.body matches .cases ..)) &&
      (p.adts.filter (·.name == `Option)).size == 2 &&
      p.adts.any (·.name == `Prod) do throwError "incorrect polymorphic specializations"
  let p ← extract `ExtractionTest.field
  unless p.adts[0]!.ctors[0]!.fieldMap == [(0,0),(3,1)] &&
      operations p.funcs[0]!.body == [.proj 0 0 1 0] do throwError "projection index drift"
  let p ← extract `ExtractionTest.make
  unless (operations p.funcs[0]!.body).contains (.ctor 0 0 [0,1]) do
    throwError "erased constructor arguments"
  let p ← extract `ExtractionTest.arith
  let ops := operations p.funcs[0]!.body
  unless ops.contains (.lit (.uint64 42)) && ops.contains (.intrinsic `UInt64.decLt [0,1]) &&
      ops.contains (.intrinsic `UInt64.sub [0,1]) && p.funcs.size == 1 && p.adts.isEmpty do
    throwError "UInt64 arithmetic and Decidable"
  let p ← extract `ExtractionTest.sum
  unless p.funcs[0]!.isRecursive && (operations p.funcs[0]!.body).any
      (fun r => r matches .call 0 [_,_]) do throwError "lost recursive sum"
  for n in [`ExtractionTest.throughIO,`ExtractionTest.res,`ExtractionTest.fromResult] do
    let p ← extract n
    unless p.adts.isEmpty && p.funcs.all (fun f =>
        f.retTy == .scalar .u64 && f.params.map Prod.snd == [.scalar .u64]) do
      throwError "failed to erase world or impossible error in {n}"
  let p ← extract `ExtractionTest.cmps
  unless (operations p.funcs[0]!.body).contains (.intrinsic `UInt32.decEq [0,1]) &&
      hasJoin p.funcs[0]!.body do throwError "comparison join point"
  let p ← extract `ExtractionTest.answer
  unless p.adts.map (·.name) == #[`ExtractionTest.Answer, `Except] do
    throwError "custom inductive instantiation"
  let p ← extract `ExtractionTest.wide
  unless (operations p.funcs[0]!.body).contains (.intrinsic `UInt8.toUInt64 [0]) do
    throwError "scalar cast"
  let p ← extract `ExtractionTest.bools
  unless p.adts.isEmpty && p.funcs[0]!.retTy == .scalar .bool do throwError "Boolean operations"
  let p ← extract `ExtractionTest.mix
  unless (operations p.funcs[0]!.body).filterMap
      (fun | .intrinsic n _ => some n | _ => none) ==
      [`UInt16.land,`UInt16.complement,`UInt16.xor,`UInt16.shiftRight] do throwError "bitwise ops"
  for (n,expected) in [(`ExtractionTest.words,FoRhs.staticU32s [1,23,45]),
      (`ExtractionTest.bytes,.staticBytes [11,12]),(`ExtractionTest.halves,.staticU16s [1,257,65535])] do
    let p ← extract n
    unless operations p.funcs[0]!.body == [expected] do throwError "incorrect table {n}"
  for (name,reason) in [(`ExtractionTest.bad,"higher-order"),(`ExtractionTest.badNat,"Nat"),
      (`ExtractionTest.badClosure,"closure"),(`ExtractionTest.badArray,"Array"),
      (`ExtractionTest.badString,"String")] do
    let .error msg ← monomorphize name | throwError "accepted {name}"
    unless msg.contains name.toString && msg.contains reason do throwError "bad diagnostic {msg}"

/-- Check every emitted call at its lexical site, including those in lifted
functions. In particular no captures may refer back to the caller's scope. -/
private partial def checkCalls (p : FoProg) (f : FoFunc) (env : List (Nat × FoTy)) :
    FoExpr → Except String Unit
  | .letVal id t rhs k => do
    let args (xs : List Nat) : Except String (List FoTy) := xs.mapM fun x => do
      let some t := env.lookup x | throw s!"unbound variable {x} in {f.origName}"
      return t
    match rhs with
    | .call i xs =>
      let some g := p.funcs[i]? | throw s!"unknown callee {i}"
      unless g.retTy == t && (← args xs) == g.params.map Prod.snd do
        throw s!"invalid specialized call from {f.origName} to {g.origName}"
    | .ctor _ _ xs | .intrinsic _ xs => discard (args xs)
    | .proj _ _ _ x | .var x => discard (args [x])
    | .lit _ | .erased => pure ()
    | _ => throw s!"unexpected operation in {f.origName}"
    checkCalls p f ((id,t)::env) k
  | .letJp _ ps b k => do
    checkCalls p f (ps ++ env) b
    checkCalls p f env k
  | .cases x t arms fallback => do
    unless env.lookup x == some t do throw s!"bad scrutinee in {f.origName}"
    for .alt _ ps b in arms do checkCalls p f (ps ++ env) b
    if let some k := fallback then checkCalls p f env k
  | .ret x => do
    unless env.lookup x == some f.retTy do throw s!"bad result in {f.origName}"
  | .jmp _ xs => do
    unless xs.all (fun x => (env.lookup x).isSome) do throw s!"bad jump in {f.origName}"
  | .unreachable => pure ()

private def arenaProg (root : Name) : CoreM FoProg := do
  let p ← match ← monomorphize root (arena := true) with
    | .ok p => pure p
    | .error msg => throwError "{msg}"
  let .ok ⟨[],[]⟩ := computeLayouts p.adts (arena := true)
    | throwError "arena ADTs generated layouts for {root}"
  let firstOrder := fun (t : FoTy) => match t with
    | .arena (.adt i) => i < p.adts.size
    | .arena _ | .scalar _ | .erased => true
    | _ => false
  for a in p.adts do
    unless !a.ctors.isEmpty && a.ctors.all (fun c => c.fields.all firstOrder) do
      throwError "incomplete arena type {a.name}"
  for f in p.funcs do
    unless firstOrder f.retTy && f.params.all (fun (_,t) => firstOrder t) do
      throwError "unexpected signature {f.origName}"
    if let .error msg := checkCalls p f f.params f.body then throwError "{msg}"
  return p

private def testArena : CoreM Unit := do
  let .ok ⟨schema,packs⟩ := computeLayouts #[record `Word [.arena .nat]]
    | throwError "arena word layout"
  unless (schema.lookup? 0).any (·.byteSize == 8) &&
      (packs.lookup? 0).any (·.slotCount == 1) do throwError "expected one u64"
  let p ← arenaProg `ExtractionTest.Arena.count
  unless p.adts.size == 2 && p.funcs.size == 2 && p.funcs.all (·.isRecursive) do
    throwError "lost mutual recursion"
  let p ← arenaProg `ExtractionTest.Arena.captures
  let fs := p.funcs.filter (·.origName == `ExtractionTest.Arena.applyTwice)
  let ops := operations p.funcs[p.entry]!.body
  unless fs.map (·.params.length) == #[2,3] && ops.contains (.call fs[0]!.id [0,1]) &&
      ops.contains (.call fs[0]!.id [1,0]) do throwError "wrong capture order or specialization key"
  let p ← arenaProg `ExtractionTest.Arena.repeatPlus
  unless (p.funcs.filter (·.origName == `ExtractionTest.Arena.iterateFn)).size == 1 do
    throwError "recursive call did not reuse its specialized signature"
  let .error msg ← monomorphize `ExtractionTest.Arena.grows true
    | throwError "accepted an unbounded closure"
  unless msg.contains "recursive closure growth" do throwError "{msg}"
  let p ← arenaProg `ExtractionTest.Arena.loops
  unless (p.funcs.filter (·.origName == `ExtractionTest.Arena.loop)).size == 3 do
    throwError "missing ForIn specializations"
  let p ← arenaProg `ExtractionTest.Arena.numbers
  let ops := operations p.funcs[p.entry]!.body
  unless ops.any (· matches .intrinsic `Int.emod _) && ops.any (· matches .lit (.string _)) do
    throwError "missing emod or interpolation"
  for n in [`state,`stateLoop,`lists,`combine,`arrays,`arrayViews,`strings,`signed] do
    discard <| arenaProg (`ExtractionTest.Arena ++ n)
  discard <| arenaProg `Nat.add
  if let .ok _ ← monomorphize `ExtractionTest.bad true then
    throwError "accepted an unknown function argument"
  for root in [`LambekSpec.verifyProg,`LambekBackend.compileNative] do
    let p ← arenaProg root
    IO.println s!"PASS {root} arena: {p.funcs.size} FoFunc, {p.adts.size} FoAdt"

end ExtractionTest

def main : IO Unit := do
  if let .error msg := ExtractionTest.layouts then throw (IO.userError msg)
  IO.println "PASS container geometry, pack ownership, niches and verifier checks"
  loadModule `LambekExtract.LayoutTests [] ExtractionTest.testModule
  IO.println "PASS compiled LCNF .base, specialization, projections, scalars, loops, IO, tables and diagnostics"
  loadModule `LambekExtract.LayoutTests [] ExtractionTest.testArena
