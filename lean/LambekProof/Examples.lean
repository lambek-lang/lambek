import LambekProof.RawWP
import LambekSpec.ConcSoloCollapse

namespace LambekProof.Examples
open LambekSpec RawMachine

def singleton (f : Func) (statics : List StaticDecl := []) : Prog :=
  {schema := [], packs := [], sigs := [], statics, externs := [], funcs := [f], main := 0}

def mainFn (body : Expr) (nv nc : Nat) : Func :=
  {id := 0, paramVals := [], paramCaps := [], retVals := [(ValTy.bits (P := PoolRef) (.int .u64))], retCaps := [],
   body, numVals := nv, numCaps := nc, numPacks := 0}

def top : CapTy PoolRef := .stackTop 0 0

def fibBody : Expr :=
  .branch (.brNz 5 6) [
    .step (.pure (.alu .add) [3,4] 7) <|
    .step (.pure (.const .u64 1) [] 8) <|
    .step (.pure (.alu .sub) [5,8] 9) <|
    .contLoop [4,7,9] [1] {},
    .ret [3] [] {}]

def fibMain (n : Nat) := mainFn
  (.step (.pure (.const .u64 0) [] 0) <|
   .step (.pure (.const .u64 1) [] 1) <|
   .step (.pure (.const .u64 (UInt64.ofNat n)) [] 2) <|
   .loop [0,1,2] [0] {} [(3,(ValTy.bits (P := PoolRef) (.int .u64))),(4,(ValTy.bits (P := PoolRef) (.int .u64))),(5,(ValTy.bits (P := PoolRef) (.int .u64)))]
     [(1,top)] {} fibBody) 10 2

def fibProg (n : Nat) := singleton (fibMain n)

theorem fibSolo (n : Nat) : Solo.Program (fibProg n) := ⟨rfl,rfl⟩

def fibTypes : RawFuncTypes :=
  let w := (ValTy.bits (P := PoolRef) (.int .u64))
  ⟨#[w,w,w,w,w,w,.nz,w,w,w],#[top,top]⟩

def table (t : RawFuncTypes) : RawProgTypes := Verify.Table.nil.put 0 t

def fibHeap : RawHeap := {codeAddrs := [(0,4096)]}
def fibStart (n : Nat) : RawState :=
  {heap := fibHeap, funcId := 0, expr := (fibMain n).body, nextAddr := 4096}

theorem fibInit (n : Nat) :
    initRawState (fibProg n) [] [(0,4096)] 4096 = some (fibStart n) := rfl

theorem fibEntry (n : Nat) :
    (fibProg n).externs = [] ∧ (fibProg n).lookupFunc? (fibProg n).main = some (fibMain n) ∧
    (fibMain n).quant = {} ∧ (fibMain n).paramVals = [] ∧ (fibMain n).paramCaps = [] :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem fibAddresses (n : Nat) : CodeAddrsOk (fibProg n) (fibStart n).heap.codeAddrs := by
  change CodeAddrsOk (fibProg n) fibHeap.codeAddrs
  refine ⟨by decide,by decide,?_,?_⟩
  · intro x hx
    have eq := List.mem_singleton.mp hx
    subst x
    change 0 < (4096 : Nat) ∧ 4096 < WordWidth.w64.maxAddr
    decide
  · intro f hf
    have eq := List.mem_singleton.mp hf
    subst f
    exact ⟨4096,rfl⟩

theorem fibNoStack (n : Nat) : ∀ l b, (fibStart n).heap.getBlock l = some b → b.isStack = false :=
  fun _ _ h => nomatch h

theorem fibConcInit (n : Nat) : ∃ sc, initConcState (fibProg n) [] [(0,4096)] 4096 = some sc := by
  have pair := Solo.init (fibSolo n) [] [(0,4096)] 4096
  rw [fibInit] at pair
  generalize initConcState (fibProg n) [] [(0,4096)] 4096 = o at pair ⊢
  cases pair with
  | ok => exact ⟨_,rfl⟩

def fibMachine (n : Nat) : Machine :=
  ⟨fibProg n,table fibTypes,zeroMmio,noRawExtern,0⟩

/-- Two adjacent terms, computed together by primitive recursion. -/
def fibPair : Nat → Nat × Nat
  | 0 => (0,1)
  | n+1 => let (a,b) := fibPair n; (b,a+b)

def natFib (n : Nat) : Nat := (fibPair n).1

theorem fibRec (n : Nat) : natFib (n+2) = natFib n + natFib (n+1) := rfl

theorem addNum (a b : Nat) :
    evalAluOp .add .u64 (UInt64.ofNat a) (UInt64.ofNat b) = UInt64.ofNat (a+b) := by
  change UInt64.ofNat (((a % UInt64.size) % UInt64.size + (b % UInt64.size) % UInt64.size)
    % UInt64.size) = _
  rw [Nat.mod_mod,Nat.mod_mod,Nat.add_mod_mod,Nat.mod_add_mod,UInt64.ofNat_mod_size]

theorem decNum (k : Nat) (lt : k+1 < 2^64) :
    evalAluOp .sub .u64 (UInt64.ofNat (k+1)) 1 = UInt64.ofNat k := by
  change UInt64.ofNat ((((k+1) % UInt64.size) % UInt64.size + UInt64.size - 1) % UInt64.size) = _
  rw [Nat.mod_mod,Nat.mod_eq_of_lt lt,Nat.succ_add,Nat.succ_sub_one,
      Nat.add_mod_right,UInt64.ofNat_mod_size]

def fibHeader (i k : Nat) (old : RegEnv) : RawState :=
  {heap := fibHeap, funcId := 0, expr := fibBody, nextAddr := 4096,
   loopTarget := some ([3,4,5],fibBody),
   regs := ((old.insert 3 (num (natFib i))).insert 4 (num (natFib (i+1)))).insert 5 (num k)}

def FibInv (n k : Nat) (s : RawState) : Prop :=
  ∃ i old, i+k = n ∧ s = fibHeader i k old

def fibFuel : Nat → Fuel
  | 0 => [{},{}]
  | k+1 => {} :: {} :: {} :: {} :: {} :: fibFuel k

def Returns (h : RawHeap) (v : Nat) (s : RawState) : Prop :=
  s.outcome? = some (.halted [num v] [] []) ∧ s.heap = h

theorem fibZero (i : Nat) (old : RegEnv) :
    WP (fibMachine i) (fibFuel 0) (fibHeader i 0 old) (Returns fibHeap (natFib i)) := by
  refine WP.branch (i := 1) (y := fibHeader i 0 old) rfl rfl rfl ?_ rfl ?_
  · rw [Eval.brNz (w := 0) (width := .u64) ?_ rfl]
    · rfl
    · simp only [word,fibHeader,SortedMap.find?_insert_same]; rfl
  · refine WP.halt (vs := [num (natFib i)]) rfl rfl rfl ?_ rfl rfl ?_
    · simp (disch := decide) only [values,fibHeader,Verify.mapM_cons,SortedMap.find?_insert_ne,
        SortedMap.find?_insert_same]
      rfl
    · exact ⟨rfl,rfl⟩

namespace Replay
open Verify

/-- Verification and slot collection agree on steps. Terminal transfers
consume capabilities only on the verification side. -/
def Checked (p : Env) (f : Func) (x : Ctx) (t : RawFuncTypes) (e : Expr)
    (y z : Ctx) (u : RawFuncTypes) : Prop :=
  verifyExpr p f x e = some y ∧ RawFuncTypes.collect p t x e = some (u,z)

variable {p : Env} {f : Func} {x y z a b d : Ctx} {t u v : RawFuncTypes} {e : Expr}

theorem instr (go : Verify.step p x i = some a) (slots : t.record x = v)
    (rest : Checked p f a v e y z u) : Checked p f x t (.step i e) y z u := by
  constructor
  · rw [verifyExpr,go]; exact rest.1
  · rw [RawFuncTypes.collect,go,slots]; exact rest.2

theorem enterLoop {w : ExistsWits} (tc : w.cells.filterMap (fun (i,c) =>
      if x.names.stackCells.contains c then some i else none) = [])
    (tp : w.pos.filterMap (fun (i,pos) =>
      if x.stackPos.contains pos.baseVar then some i else none) = [])
    (move : complete x (ports ds es q) vs cs w = some a)
    (bind : bindPorts p {a with loop := some (ports ds es q)} ds es q = some b)
    (slots : t.record x = v) (body : Checked p f b v e y z u) :
    Checked p f x t (.loop vs cs w ds es q e) y z u := by
  constructor
  · rw [verifyExpr,tc,tp]
    dsimp only
    rw [move,Option.bind_eq_bind,Option.bind_some,bind]
    exact body.1
  · rw [RawFuncTypes.collect,tc,tp]
    dsimp only
    rw [move,Option.bind_eq_bind,Option.bind_some,bind,slots]
    exact body.2

/-- Both examples have a back edge on success and a return on failure. -/
theorem binaryReturn {test : NarrowCond} {arm : Arm} {rs caps : List Nat}
    (split : Verify.narrow p x 2 test = some (x,[arm,{}]))
    (reserveRegs : [arm,{}].foldlM reserve x = some a)
    (start : activate a arm = some b)
    (slots : [arm,{}].foldl RawFuncTypes.recordArm ((t.record x).record x) = v)
    (body : Checked p f b v e y z u)
    (left : y.unwind a.toScope a.undo = d)
    (right : z.unwind a.toScope a.undo = d)
    (second : activate d {} = some last)
    (ret : verifyExpr p f last (.ret rs caps {}) = some last)
    (finish : last.unwind d.toScope d.undo = d)
    (size : u.record last = u) :
    Checked p f x t (.branch test [e,.ret rs caps {}]) d d u := by
  constructor
  · rw [verifyExpr,show [e,.ret rs caps {}].length = 2 from rfl,split]
    dsimp only [Option.bind_eq_bind,Option.bind_some]
    rw [reserveRegs,Option.bind_some,verifyArms,start,Option.bind_eq_bind,Option.bind_some,
      body.1,Option.bind_some,left,verifyArms,second,Option.bind_eq_bind,
      Option.bind_some,ret,Option.bind_some,finish]
    rfl
  · rw [RawFuncTypes.collect,show [e,.ret rs caps {}].length = 2 from rfl,split]
    dsimp only [Option.bind_eq_bind,Option.bind_some]
    rw [reserveRegs,Option.bind_some,slots,RawFuncTypes.collectArms,start,Option.bind_eq_bind,
      Option.bind_some,body.2]
    dsimp only [Option.bind_eq_bind,Option.bind_some]
    rw [right,RawFuncTypes.collectArms,second,Option.bind_eq_bind,Option.bind_some,
      show RawFuncTypes.collect p u last (.ret rs caps {}) = some (u.record last,last) from rfl,size]
    dsimp only [Option.bind_eq_bind,Option.bind_some]
    rw [finish]
    rfl

def emptyCtx : Ctx := {names := NomScope.addNom {} .stack 0}

def initial : Ctx :=
  {names := NomScope.addNom {} .stack 0, cs := #[some top], live := 1,
   top := some 0, undo := [.cap 0 none]}

def add (x : Ctx) (i : Nat) (ty : V := (ValTy.bits (P := PoolRef) (.int .u64))) : Ctx :=
  {x with vs := x.vs.push (some ty), undo := .val i :: x.undo}

theorem program {g : Prog}
    (idx : index g = some p) (single : p.funcs = [f]) (funcs : g.funcs = [f])
    (id : f.id = 0) (sigOk : validSig p (signature f) = true)
    (entry : f.quant = {}) (args : bindPorts p {names := NomScope.addNom {} .stack 0}
      f.paramVals f.paramCaps {} = some a) (caps : a.bindC a.cs.size top = some x)
    (h : Checked p f x {} f.body y z u)
    (counts : (y.vs.size == f.numVals && y.cs.size == f.numCaps && y.nextPack == f.numPacks) = true)
    (sizes : (u.vs.size == f.numVals && u.cs.size == f.numCaps && z.nextPack == f.numPacks) = true)
    (leaf : y.calls = [])
    (ok : schemaOK p = true) (packs : packsOK p = true)
    (main : (p.functions.get p.main).isNone = false)
    (sigs : p.sigs = []) (stat : p.statics.all (staticOK p) = true)
    (noExt : p.hasExtern = false) (noRec : p.hasRec = false) (ext : p.externs = []) (iface : p.iface = none) :
    verifyProg g = .ok () ∧ RawProgTypes.build g = some (table u) := by
  have check : checkFunc p f = some (0,[]) := by
    unfold checkFunc
    rw [sigOk,entry]
    change (do
      let a ← bindPorts p {names := NomScope.addNom {} .stack 0} f.paramVals f.paramCaps {}
      let x ← a.bindC a.cs.size top
      let y ← verifyExpr p f x f.body
      guard (y.vs.size == f.numVals && y.cs.size == f.numCaps && y.nextPack == f.numPacks)
      return (f.id,y.calls)) = _
    rw [args,Option.bind_eq_bind,Option.bind_some,caps,Option.bind_some,h.1,Option.bind_some,counts,id,leaf]
    rfl
  have build : RawFuncTypes.build p f = some u := by
    unfold RawFuncTypes.build
    rw [entry]
    change (do
      let a ← bindPorts p {names := NomScope.addNom {} .stack 0} f.paramVals f.paramCaps {}
      let x ← a.bindC a.cs.size top
      let (t,y) ← RawFuncTypes.collect p {} x f.body
      guard (t.vs.size == f.numVals && t.cs.size == f.numCaps && y.nextPack == f.numPacks)
      return t) = _
    rw [args,Option.bind_eq_bind,Option.bind_some,caps,Option.bind_some,h.2]
    dsimp only [Option.bind_eq_bind,Option.bind_some]
    rw [sizes]
    rfl
  constructor
  · rw [verifyProg,idx]
    dsimp only
    rw [ok,packs,main,sigs,stat,ext,iface,single,Verify.mapM_cons,check,noExt,noRec]
    rfl
  · rw [RawProgTypes.build,idx,funcs,Option.bind_eq_bind,Option.bind_some,List.foldlM_cons]
    rw [build,id]
    rfl

end Replay

open Replay

def envOf (f : Func) (ss : List StaticDecl := []) (data : Verify.Table StaticDecl := .nil) :
    Verify.Env :=
  ⟨singleton f ss,.nil,.nil,.nil,.nil,Verify.Table.nil.put 0 f,.nil,data⟩

namespace Fib
open Verify

def init1 := add initial 0
def init2 := add init1 1
def init3 := add init2 2
def moved : Ctx := {init3 with cs := #[none], top := none, live := 0, undo := .cap 0 (some top) :: init3.undo}
def header : Ctx :=
  let x := add (add (add moved 3) 4) 5
  {x with loop := some ⟨[(ValTy.bits (P := PoolRef) (.int .u64)),(ValTy.bits (P := PoolRef) (.int .u64)),(ValTy.bits (P := PoolRef) (.int .u64))],[top],{},[],[]⟩, cs := #[none,some top], live := 1, top := some 1, undo := .cap 1 none :: x.undo}
def reserved : Ctx := {header with vs := header.vs.push none}
def success : Ctx := add {header with undo := []} 6 .nz
def plus := add success 7
def one := add plus 8
def dec := add one 9
def again : Ctx := {dec with cs := #[none,none], live := 0, top := none, undo := .cap 1 (some top) :: dec.undo}
def doneCtx : Ctx := {reserved with vs := ((reserved.vs.push none).push none).push none}

def slots (n : Nat) : RawFuncTypes :=
  ⟨fibTypes.vs.extract 0 n,if n < 6 then #[top] else #[top,top]⟩

theorem checked (n : Nat) :
    Checked (envOf (fibMain n)) (fibMain n) initial {} (fibMain n).body doneCtx doneCtx fibTypes := by
  refine instr (a := init1) (v := slots 0) rfl rfl ?_
  refine instr (a := init2) (v := slots 1) rfl rfl ?_
  refine instr (a := init3) (v := slots 2) rfl rfl ?_
  refine enterLoop (a := moved) (b := header) (v := slots 3) rfl rfl rfl rfl rfl ?_
  refine binaryReturn (arm := {vs := [(6,.nz)]}) (a := reserved) (b := success)
    (v := slots 7) (y := again) (z := dec) (last := {doneCtx with undo := []})
    rfl rfl rfl rfl ?_ rfl rfl rfl rfl rfl rfl
  refine instr (a := plus) (v := slots 7) rfl rfl ?_
  refine instr (a := one) (v := slots 8) rfl rfl ?_
  refine instr (a := dec) (v := slots 9) rfl rfl ?_
  exact ⟨rfl,rfl⟩

theorem replay (n : Nat) :
    verifyProg (fibProg n) = .ok () ∧ RawProgTypes.build (fibProg n) = some (table fibTypes) :=
  Replay.program (p := envOf (fibMain n)) (f := fibMain n) (a := emptyCtx) (x := initial)
    (y := doneCtx) (z := doneCtx) (u := fibTypes)
    rfl rfl rfl rfl rfl rfl rfl rfl (checked n)
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

end Fib

theorem fibVerified (n : Nat) : verifyProg (fibProg n) = .ok () := (Fib.replay n).1

theorem fibBuilt (n : Nat) : RawProgTypes.build (fibProg n) = some (table fibTypes) :=
  (Fib.replay n).2

theorem valuesThree {s : RawState} (a : s.regs.find? i = some x)
    (b : s.regs.find? j = some y) (c : s.regs.find? k = some z) :
    values s [i,j,k] = some [x,y,z] := by
  rw [values,Verify.mapM_cons,a,Verify.mapM_cons,b,Verify.mapM_cons,c]
  rfl

/-- Assign the three loop arguments simultaneously, reading all sources
before rebinding any header register. -/
theorem backEdge {m : Machine} {s : RawState} {c : RawChoice} {cs : Fuel}
    {Q : Assertion} {t : RawFuncTypes} {body : Expr}
    (run : s.status = .running) (ty : m.types.get s.funcId = some t)
    (pc : s.expr = .contLoop rs caps wit) (target : s.loopTarget = some ([3,4,5],body))
    (args : values s rs = some [x,y,z])
    (next : WP m cs {s with expr := body, regs := ((s.regs.insert 3 x).insert 4 y).insert 5 z} Q) :
    WP m (c::cs) s Q := by
  refine WP.contLoop run ty pc target ?_ next
  rw [jump,args]; rfl

theorem fibStep (n i k : Nat) (old : RegEnv) (lt : k+1 < 2^64) (Q : Assertion)
    (next : ∀ regs, WP (fibMachine n) (fibFuel k) (fibHeader (i+1) k regs) Q) :
    WP (fibMachine n) (fibFuel (k+1)) (fibHeader i (k+1) old) Q := by
  refine WP.branch (i := 0) (y := put (fibHeader i (k+1) old) 6 (num (k+1)))
    rfl rfl rfl ?_ rfl ?_
  · rw [Eval.brNz (w := UInt64.ofNat (k+1)) (width := .u64) ?_ rfl, uint64_toNat_ofNat_lt lt]
    · rfl
    · simp only [word,fibHeader,SortedMap.find?_insert_same]; rfl
  refine WP.pureStep (v := num (natFib (i+2))) rfl rfl rfl ?_ ?_
  · rw [fibRec, num.eq_def (natFib i + natFib (i+1)), ← addNum (natFib i)]
    refine Eval.alu rfl ?_ ?_
    all_goals
      simp (disch := decide) only [word,put,fibHeader,SortedMap.find?_insert_ne,
        SortedMap.find?_insert_same]
      rfl
  refine WP.pureStep rfl rfl rfl Eval.const ?_
  refine WP.pureStep (v := num k) rfl rfl rfl ?_ ?_
  · rw [num.eq_def k, ← decNum k lt]
    refine Eval.alu rfl ?_ ?_
    all_goals
      simp (disch := decide) only [word,put,fibHeader,SortedMap.find?_insert_ne,
        SortedMap.find?_insert_same]
      rfl
  refine backEdge (x := num (natFib (i+1))) (y := num (natFib (i+2))) (z := num k)
    rfl rfl rfl rfl ?_ (next _)
  refine valuesThree ?_ ?_ ?_
  all_goals
    simp (disch := decide) only [put,fibHeader,SortedMap.find?_insert_ne,
      SortedMap.find?_insert_same]

def fibSchedule (n : Nat) : Fuel := {} :: {} :: {} :: {} :: fibFuel n

theorem fib_raw_ok (n : Nat) (h : n < 2^64) :
    (runRaw (fibProg n) (table fibTypes) zeroMmio noRawExtern 0 (fibSchedule n)
      (fibStart n)).outcome? = some (.halted [num (natFib n)] [] []) := by
  suffices WP (fibMachine n) (fibSchedule n) (fibStart n) (Returns fibHeap (natFib n)) from this.1
  refine WP.pureStep rfl rfl rfl Eval.const ?_
  refine WP.pureStep rfl rfl rfl Eval.const ?_
  refine WP.pureStep (v := num n) rfl rfl rfl ?_ ?_
  · rw [Eval.const, IntWidth.trunc64_u64]; rfl
  refine WP.loop (y := fibHeader 0 n ((((SortedMap.empty : RegEnv).insert 0 (num 0)).insert 1 (num 1)).insert 2 (num n)))
    rfl rfl rfl rfl ?_
  refine WP.loopVariant (FibInv n) fibFuel ?_ n ⟨0,_,Nat.zero_add _,rfl⟩
  rintro k _ ⟨i,old,eq,rfl⟩ ih
  cases k with
  | zero =>
    subst n
    exact fibZero i old
  | succ k =>
    have lt := Nat.lt_of_le_of_lt (Nat.le_add_left (k+1) i) (eq.symm ▸ h : i+(k+1) < 2^64)
    exact fibStep n i k old lt _ fun regs =>
      ih k (Nat.lt_succ_self k) _ ⟨i+1,regs,by rw [Nat.succ_add]; exact eq,rfl⟩


/-! Sum an immutable byte table. The loop hides its current lower bound
and preserves the upper bound. Each successful test exposes one byte. -/

def roBytes : List UInt8 := [3,255,1,7]

def roTable : StaticDecl :=
  {id := 0, align := 1, elemTy := .bits (.int .u8) true, bytes := roBytes}

def roBody : Expr :=
  .branch (.brTakeBytes 4 1 3 6 7) [
    .step (.mem (.oneLen 8 6)) <|
    .step (.mem (.ptrSplit 9 10 1 3 8 7)) <|
    .step (.ghost (.staticCap 2)) <|
    .step (.mem (.load 9 6 2 [] none [11])) <|
    .step (.ghost (.dropImm 2)) <|
    .step (.pure .toWord [11] 12) <|
    .step (.pure (.alu .add) [5,12] 13) <|
    .contLoop [10,7,13] [1] {pos := [(2,.var 3)]},
    .ret [5] [] {}]

def roMain := mainFn
  (.step (.mem (.staticPtr 0 1 0 1 0)) <|
   .step (.pure (.const .u64 0) [] 2) <|
   .loop [0,1,2] [0] {pos := [(2,.var 0)]}
     [(3,.ptr Verify.byte (.pool .static) (.var 2) (.var 1)),
      (4,.len 1 (.var 2) (.var 1)),(5,(ValTy.bits (P := PoolRef) (.int .u64)))]
     [(1,top)] {pos := [2]} roBody) 14 3

def roSumProg := singleton roMain [roTable]

def roTypes : RawFuncTypes :=
  let ptr i j := ValTy.ptr Verify.byte (.pool .static) (.var i) (.var j)
  let len i j := ValTy.len (P := PoolRef) 1 (.var i) (.var j)
  ⟨#[ptr 0 1,len 0 1,(ValTy.bits (P := PoolRef) (.int .u64)),ptr 2 1,len 2 1,(ValTy.bits (P := PoolRef) (.int .u64)),
     .isOne 1 (.var 2) (.var 3),len 3 1,len 2 3,ptr 2 3,ptr 3 1,
     .bits (.int .u8),(ValTy.bits (P := PoolRef) (.int .u64)),(ValTy.bits (P := PoolRef) (.int .u64))],
   #[top,top,.poolCap .static .imm (.ro true)]⟩

namespace Ro
open Verify

def env := envOf roMain [roTable] (Verify.Table.nil.put 0 roTable)

def bindReg (x : Ctx) (i : Nat) : Ctx := add x i (roTypes.vs.getD i (ValTy.bits (P := PoolRef) (.int .u64)))

def base : Ctx :=
  {bindReg (bindReg initial 0) 1 with names := {initial.names with pos := [0,1]}}
def init := add base 2
def moved : Ctx :=
  {init with cs := #[none], top := none, live := 0, undo := .cap 0 (some top) :: init.undo}
def header : Ctx :=
  let x := add (bindReg (bindReg moved 3) 4) 5
  {x with
   names := {x.names with pos := [2,0,1]},
   loop := some ⟨[(roTypes.vs.getD 3 (ValTy.bits (P := PoolRef) (.int .u64))),(roTypes.vs.getD 4 (ValTy.bits (P := PoolRef) (.int .u64))),(ValTy.bits (P := PoolRef) (.int .u64))],[top],{pos := [2]},[],[]⟩,
   cs := #[none,some top], live := 1, top := some 1, undo := .cap 1 none :: x.undo}
def arm : Arm := {vs := [(6,(roTypes.vs.getD 6 (ValTy.bits (P := PoolRef) (.int .u64)))),(7,(roTypes.vs.getD 7 (ValTy.bits (P := PoolRef) (.int .u64))))], q := {pos := [3]}}
def reserved : Ctx := {header with vs := (header.vs.push none).push none}
def success : Ctx :=
  {bindReg (bindReg {header with undo := []} 6) 7 with
    names := {header.names with pos := [3,2,0,1]}, nonempty := [(.var 2,.var 3)]}
def one := bindReg success 8
def splitPtr := bindReg (bindReg one 9) 10
def imm : C := .poolCap .static .imm (.ro true)
def granted : Ctx :=
  {splitPtr with cs := splitPtr.cs.push (some imm), live := 2, undo := .cap 2 none :: splitPtr.undo}
def loaded := bindReg granted 11
def dropped : Ctx :=
  {loaded with cs := splitPtr.cs.push none, live := 1, undo := .cap 2 (some imm) :: loaded.undo}
def wide := add dropped 12
def plus := add wide 13
def again : Ctx :=
  {plus with cs := #[none,none,none], live := 0, top := none, undo := .cap 1 (some top) :: plus.undo}
def doneCtx : Ctx := {reserved with
  vs := reserved.vs ++ Array.replicate 6 none,
  cs := reserved.cs.push none}

def slots (n c : Nat) : RawFuncTypes :=
  ⟨roTypes.vs.extract 0 n,roTypes.cs.extract 0 c⟩

theorem checked : Checked env roMain initial {} roMain.body doneCtx doneCtx roTypes := by
  refine instr (a := base) (v := slots 0 1) rfl rfl ?_
  refine instr (a := init) (v := slots 2 1) rfl rfl ?_
  refine enterLoop (a := moved) (b := header) (v := slots 3 1) rfl rfl rfl rfl rfl ?_
  refine binaryReturn (arm := arm) (a := reserved) (b := success)
    (v := slots 8 2) (y := again) (z := plus) (last := {doneCtx with undo := []})
    rfl rfl rfl rfl ?_ rfl rfl rfl rfl rfl rfl
  refine instr (a := one) (v := slots 8 2) rfl rfl ?_
  refine instr (a := splitPtr) (v := slots 9 2) rfl rfl ?_
  refine instr (a := granted) (v := slots 11 2) rfl rfl ?_
  refine instr (a := loaded) (v := slots 11 3) rfl rfl ?_
  refine instr (a := dropped) (v := slots 12 3) rfl rfl ?_
  refine instr (a := wide) (v := slots 12 3) rfl rfl ?_
  refine instr (a := plus) (v := slots 13 3) rfl rfl ?_
  exact ⟨rfl,rfl⟩

theorem replay :
    verifyProg roSumProg = .ok () ∧ RawProgTypes.build roSumProg = some (table roTypes) :=
  Replay.program (p := env) (f := roMain) (a := emptyCtx) (x := initial)
    (y := doneCtx) (z := doneCtx) (u := roTypes)
    rfl rfl rfl rfl rfl rfl rfl rfl checked
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

end Ro

theorem roSumVerified : verifyProg roSumProg = .ok () := Ro.replay.1
theorem roSumBuilt : RawProgTypes.build roSumProg = some (table roTypes) := Ro.replay.2

def roHeap : RawHeap :=
  ⟨[⟨0,4096,roBytes.length,1,roBytes.map some,true,false,true⟩],1,[(0,0)],[]⟩

def roStart : RawState := {heap := roHeap, funcId := 0, expr := roMain.body, nextAddr := 4100}

theorem roInit : initRawState roSumProg = some roStart := rfl

namespace Ro

def machine : Machine := ⟨roSumProg,table roTypes,zeroMmio,noRawExtern,0⟩

def fuel : Nat → Fuel
  | 0 => [{},{}]
  | n+1 => {} :: {} :: {} :: {} :: {} :: {} :: {} :: {} :: {} :: fuel n

def atLoop (off n acc : Nat) (old : RegEnv) : RawState :=
  {roStart with
    expr := roBody, loopTarget := some ([3,4,5],roBody)
    regs := ((old.insert 3 (.ptr 0 off)).insert 4 (num n)).insert 5 (num acc)}

/-- The suffix describes exactly the remaining one-byte reads. -/
def suffix (off : Nat) : List UInt8 → Prop
  | [] => True
  | b::bs => roHeap.readBytes 0 off 1 = some [b] ∧ suffix (off+1) bs

theorem addByte {s : RawState} {a b : Nat}
    (x : word s 5 = some (UInt64.ofNat a)) (y : word s 12 = some (UInt64.ofNat b)) :
    evalPure .w64 roTypes s (.alu .add) [5,12] = some (num (a+b)) := by
  rw [num.eq_def (a+b), ← addNum a]
  exact Eval.alu rfl x y

theorem sum (bs : List UInt8) (off acc : Nat) (old : RegEnv)
    (reads : suffix off bs) (bound : bs.length < 2^64) :
    WP machine (fuel bs.length) (atLoop off bs.length acc old)
      (Returns roHeap (bs.foldl (fun a b => a + b.toNat) acc)) := by
  induction bs generalizing off acc old with
  | nil =>
    refine WP.branch (i := 1) (y := atLoop off 0 acc old) rfl rfl rfl ?_ rfl ?_
    · rw [Eval.brTakeBytes (w := 0) ?_]
      · rfl
      · simp (disch := decide) only [word,atLoop,SortedMap.find?_insert_ne,
          SortedMap.find?_insert_same]
        rfl
    refine WP.halt (vs := [num acc]) rfl rfl rfl ?_ rfl rfl ⟨rfl,rfl⟩
    simp only [values,atLoop,Verify.mapM_cons,SortedMap.find?_insert_same]
    rfl
  | cons b bs ih =>
    rw [suffix] at reads
    rw [List.length_cons] at bound
    rw [List.length_cons,List.foldl_cons]
    refine WP.branch (i := 0)
      (y := put (put (atLoop off (bs.length+1) acc old) 6 .zeroSlot) 7 (num bs.length))
      rfl rfl rfl ?_ rfl ?_
    · rw [Eval.brTakeBytes (w := UInt64.ofNat (bs.length+1)) ?_, uint64_toNat_ofNat_lt bound,
          ite_eq_left (show 1 ≤ bs.length + 1 from Nat.succ_pos _), Nat.succ_sub_one]
      simp (disch := decide) only [word,atLoop,SortedMap.find?_insert_ne,SortedMap.find?_insert_same]
      rfl
    refine WP.memStep rfl rfl rfl Eval.oneLen ?_
    refine WP.memStep rfl rfl rfl (Eval.ptrSplit (l := 0) (o := off) (w := 1) ?_ ?_) ?_
    · simp (disch := decide) only [ptr,put,atLoop,SortedMap.find?_insert_ne,SortedMap.find?_insert_same]
      rfl
    · simp only [word,put,SortedMap.find?_insert_same]
      rfl
    refine WP.ghostStep rfl rfl rfl rfl ?_
    refine WP.load rfl rfl rfl
      (Eval.read (vs := [num b.toNat]) rfl ?_ rfl reads.1 rfl rfl) ?_
    · simp (disch := decide) only [ptr,put,SortedMap.find?_insert_ne,SortedMap.find?_insert_same]
      rfl
    refine WP.ghostStep rfl rfl rfl rfl ?_
    refine WP.pureStep rfl rfl rfl (Eval.toWord (w := UInt64.ofNat b.toNat) ?_) ?_
    · simp only [word,SortedMap.find?_insert_same]
      rfl
    refine WP.pureStep (v := num (acc+b.toNat)) rfl rfl rfl ?_ ?_
    · refine addByte ?_ ?_
      all_goals
        simp (disch := decide) only [word,put,atLoop,SortedMap.find?_insert_ne,
          SortedMap.find?_insert_same]
        rfl
    refine backEdge (x := .ptr 0 (off+1)) (y := num bs.length) (z := num (acc+b.toNat))
      rfl rfl rfl rfl ?_ (ih (off+1) (acc+b.toNat) _ reads.2 (Nat.lt_of_succ_lt bound))
    refine valuesThree ?_ ?_ ?_
    all_goals
      simp (disch := decide) only [put,atLoop,SortedMap.find?_insert_ne,SortedMap.find?_insert_same]
      <;> rfl

end Ro

def roSchedule : Fuel := {} :: {} :: {} :: Ro.fuel roBytes.length

theorem roSum_raw_ok :
    let s := runRaw roSumProg (table roTypes) zeroMmio noRawExtern 0 roSchedule roStart
    s.outcome? = some (.halted [num (roBytes.foldl (fun a b => a + b.toNat) 0)] [] []) ∧
      s.heap = roStart.heap := by
  suffices WP Ro.machine roSchedule roStart
    (Returns roHeap (roBytes.foldl (fun a b => a + b.toNat) 0)) from this
  refine WP.memStep rfl rfl rfl (Eval.staticPtr rfl rfl rfl (by decide)) ?_
  refine WP.pureStep rfl rfl rfl Eval.const ?_
  refine WP.loop rfl rfl rfl ?_ (Ro.sum roBytes 0 0
    ((((SortedMap.empty : RegEnv).insert 0 (.ptr 0 0)).insert 1 (num roBytes.length)).insert 2 (num 0))
    ⟨rfl,rfl,rfl,rfl,True.intro⟩ (by decide))
  rfl

/-! The IO token is threaded through the interface and erased at execution. -/

def ioMain : Func :=
  {mainFn (.step (.pure (.const .u64 42) [] 0) <|
    .step (.effect (.ioEmit 0 0)) (.ret [0] [0] {})) 1 2 with
    paramCaps := [(0,.effect .io)], retCaps := [.effect .io]}

def ioProg := singleton ioMain

def ioTypes : RawFuncTypes := ⟨#[(ValTy.bits (P := PoolRef) (.int .u64))],#[.effect .io,top]⟩

namespace Io
open Verify

def params : Ctx :=
  {emptyCtx with cs := #[some (.effect .io)], live := 1, undo := [.cap 0 none]}
def start : Ctx :=
  {params with cs := params.cs.push (some top), live := 2, top := some 1,
               undo := .cap 1 none :: params.undo}
def ready := add start 0
def doneCtx : Ctx :=
  {ready with cs := #[none,some top], live := 1, undo := .cap 0 (some (.effect .io)) :: ready.undo}

theorem checked : Checked (envOf ioMain) ioMain start {} ioMain.body doneCtx ready ioTypes := by
  refine instr (a := ready) (v := ⟨#[],ioTypes.cs⟩) rfl rfl ?_
  refine instr (a := ready) (v := ioTypes) rfl rfl ?_
  exact ⟨rfl,rfl⟩

theorem replay : verifyProg ioProg = .ok () ∧ RawProgTypes.build ioProg = some (table ioTypes) :=
  Replay.program (p := envOf ioMain) (f := ioMain) (a := params) (x := start)
    (y := doneCtx) (z := ready) (u := ioTypes)
    rfl rfl rfl rfl rfl rfl rfl rfl checked
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

end Io

theorem ioVerified : verifyProg ioProg = .ok () := Io.replay.1
theorem ioBuilt : RawProgTypes.build ioProg = some (table ioTypes) := Io.replay.2

def ioStart : RawState := {heap := fibHeap, funcId := 0, expr := ioMain.body, nextAddr := 4096}

theorem ioInit : initRawState ioProg [] [(0,4096)] 4096 = some ioStart := rfl

theorem io_raw_ok :
    (runRaw ioProg (table ioTypes) zeroMmio noRawExtern 0 [{},{},{}] ioStart).outcome? =
      some (.halted [num 42] [42] []) := by
  suffices WP ⟨ioProg,table ioTypes,zeroMmio,noRawExtern,0⟩ [{},{},{}] ioStart
      (fun s => s.outcome? = some (.halted [num 42] [42] [])) from this
  refine WP.pureStep rfl rfl rfl Eval.const ?_
  refine WP.ioEmit (w := 42) rfl rfl rfl rfl ?_
  exact WP.halt (vs := [num 42]) rfl rfl rfl rfl rfl rfl rfl

end LambekProof.Examples
