import LambekLang.Format
import LambekLang.DataLower
import LambekText.DebugNames

namespace LambekLang
open LambekSpec LambekText
/-- Same child indices as LambekProof.subtree, without a frontend dependency
    on the proof library. -/
abbrev BranchPath := List Nat
abbrev Plan := List (FuncId × BranchPath × Nat)

structure ZeroInit where
  counter : VReg
  remaining : VReg
  len : VReg
  buf : VReg
deriving BEq, Inhabited

structure LowerLoop where
  path : BranchPath := []
  headers : List VReg
  bindings : List (String × VReg) := []
  spec : List Ast.Annotation := []
  zeroInit : Option ZeroInit := none
deriving BEq, Inhabited

structure LowerSite where
  path : BranchPath
  liveArm : Nat
  reason : Ast.DeadReason
deriving BEq, Inhabited

structure LowerFunc where
  funcId : FuncId
  name : String
  params : List (String × VReg)
  sliceLengths : List (String × VReg)
  loops : List LowerLoop
  sites : List LowerSite
deriving BEq, Inhabited

structure LowerSpecMap where
  funcs : List LowerFunc
deriving BEq, Inhabited

def LowerSpecMap.plan (m : LowerSpecMap) : Plan :=
  m.funcs.flatMap fun f => f.sites.map fun s => (f.funcId, s.path, s.liveArm)

private def elem : Verify.E := .bits (.int .u32) false
private def mem (l h : Nat) : Verify.C := .mem elem 0 (.var l) (.var h) Verify.full
private def len (l h : Nat) : Verify.V := .len 4 (.var l) (.var h)
private def topTy : Verify.C := .stackTop 0 0
private def baseTy : Verify.C := .base 0 (.var 0) (.var 1)
private def scalar : Ast.Ty → Result Verify.V
  | .u8 => pure (.bits (.int .u8))
  | .u16 => pure (.bits (.int .u16))
  | .u32 => pure (.bits (.int .u32))
  | .u64 | .bool => pure (.bits (.int .u64))
  | t => throw s!"expected scalar, got {repr t}"

/-- Paths are relative to the root of their fragment until final assembly. -/
private structure Tree where
  ir : Expr
  loops : List LowerLoop := []
  sites : List LowerSite := []
private instance : Inhabited Tree := ⟨{ ir := .ret [] [] {} }⟩

private def below (i : Nat) (t : Tree) : Tree :=
  { t with loops := t.loops.map fun l => { l with path := i :: l.path }
           sites := t.sites.map fun s => { s with path := i :: s.path } }

private def binaryTree (ir : Expr) (a b : Tree) : Tree :=
  let x := below 0 a
  let y := below 1 b
  ⟨ir, x.loops ++ y.loops, x.sites ++ y.sites⟩

private def fork (c : NarrowCond) (a b : Tree) (dead : Option Ast.DeadReason := none) : Tree :=
  let t := binaryTree (.branch c [a.ir,b.ir]) a b
  { t with sites := dead.toList.map (LowerSite.mk [] 0) ++ t.sites }

private def joinPoint (j : Nat) (cs : CapPorts) (a b : Tree) : Tree :=
  binaryTree (.jp j [] cs {} a.ir b.ir) a b

private inductive Frame where
  | step (i : Instr)
  | call (id : Nat) (vs cs ds es : List Nat) (subst : CallSubst)
  | externCall (id : Nat) (vs cs ds es : List Nat) (subst : CallSubst)

private def wrap (fs : List Frame) (tail : Tree) : Tree :=
  fs.foldl (fun t f =>
    let e := match f with
      | .step i => Expr.step i t.ir
      | .call id vs cs ds es sub => .call (.direct id) vs cs ds es sub {} t.ir
      | .externCall id vs cs ds es sub => .call (.extern id) vs cs ds es sub {} t.ir
    { below 0 t with ir := e }) tail

private structure Value where
  ty : Ast.Ty
  reg : Nat
deriving Inhabited

/-- M0 has one slice owner and an optional linear IoWait blocking capability.
    Γ may contain aliases of the Cartesian slice. -/
private structure Scope where
  loopNames : List String := []
  vars : List (String × Value) := []
  buf : Option (Nat × Nat) := none
  owner : String := ""
  cap : Nat := 0
  base : Option (String × Nat) := none
  io : Option (String × Nat) := none
  top : Nat := 0
deriving Inhabited
private def Scope.caps (s : Scope) :=
  (if s.owner.isEmpty then [] else [s.cap]) ++ (s.io.toList.map Prod.snd)
private def Scope.ioName (s : Scope) := (s.io.map Prod.fst).getD ""

private structure Gen where
  mod : Ast.Module
  opt : Bool
  region : String
  names : FuncNames
  nv : Nat := 0
  nc : Nat := 0
  np : Nat := 2
  scope : Scope := {}
  frames : List Frame := []
  statics : Array StaticDecl := #[]
  externs : Array ExternDecl := #[]

private abbrev M := StateT Gen (Except String)
private def vr (x := "") : M Nat := do
  let i := (← get).nv
  modify fun s => { s with nv := i+1, names := s.names.addVal i x }
  return i
private def cr (x := "") : M Nat := do
  let i := (← get).nc
  modify fun s => { s with nc := i+1, names := s.names.addCap i x }
  return i
private def pos : M Nat := do
  let i := (← get).np
  modify fun s => { s with np := i+1 }
  return i
private def enter (ctx : Scope) : M Unit := modify fun s => { s with scope := ctx }
private def bindVar (x : String) (v : Value) : M Unit := do
  let s := (← get).scope
  enter { s with vars := (x,v) :: s.vars }
private def lookup (x : String) : M Value := do
  let some v := (← get).scope.vars.lookup x | throw s!"unbound {x}"
  return v
private def push (f : Frame) : M Unit := modify fun s => { s with frames := f :: s.frames }
private def emit (i : Instr) := push (.step i)
private def takeFrames : M (List Frame) := do
  let fs := (← get).frames
  modify fun s => { s with frames := [] }
  return fs
private def pureOp (op : PureOp) (args : List Nat) (name := "") : M Nat := do
  let d ← vr name
  emit (.pure op args d)
  return d
private def lit (n : Nat) := pureOp (.const .u64 n.toUInt64) []
private def buffer (v : Value) : M (Nat × Nat) := do
  let some (ptr,n) := (← get).scope.buf | throw "no live slice"
  unless (v.ty matches .slice _ _) && v.reg == ptr do throw "expected owned slice"
  return (ptr,n)

private def access (p i name : String) (val : Option Nat) : M Value := do
  let (ptr,n) ← buffer (← lookup p)
  let idx ← lookup i
  unless idx.ty == .idx p do throw s!"expected {i}: Index[{p}]"
  let s := (← get).scope
  let a ← vr; let one ← vr; let b ← vr
  emit (.mem (.splitIdxPos a one b (← pos) (← pos) idx.reg n))
  let k ← vr; let tail ← vr
  emit (.mem (.oneLen k one))
  emit (.mem (.lenJoin tail k b))
  let left ← vr; let right ← vr; let addr ← vr
  emit (.mem (.ptrSplit left right 4 ptr a tail))
  emit (.mem (.ptrSplit addr (← vr) 4 right k b))
  let lo ← cr; let rest ← cr; let mid ← cr; let hi ← cr
  emit (.ghost (.memSplit s.cap lo rest a tail))
  emit (.ghost (.memSplit rest mid hi k b))
  let d ← match val with
    | none => do
      let d ← vr name
      emit (.mem (.load addr one mid [] none [d]))
      pure d
    | some v => do emit (.mem (.store addr one mid [] none [v])); pure v
  let tailMem ← cr; let whole ← cr s.owner
  emit (.ghost (.joinMem mid hi tailMem))
  emit (.ghost (.joinMem lo tailMem whole))
  enter { s with cap := whole }
  return ⟨.u32,d⟩

private def alu : String → M AluOp
  | "+" => pure .add | "-" => pure .sub | "*" => pure .mul | ">>" => pure .shr
  | "<<" => pure .shl | "&" => pure .and | "|" => pure .or | "^" => pure .xor
  | "==" => pure .eq | "<" => pure .lt | "<=" => pure .le
  | op => throw s!"unsupported operator {op}"

private def internStaticBytes (bs : List UInt8) : M Nat := do
  let g ← get
  if let some s := g.statics.find? (fun s => s.bytes == bs && s.align == 1 &&
      s.elemTy == .bits (.int .u8) false && s.relocs.isEmpty) then
    return s.id
  let id := g.statics.size
  let decl : StaticDecl := { id, align := 1, elemTy := .bits (.int .u8) false, bytes := bs, relocs := [] }
  modify fun s => { s with statics := s.statics.push decl }
  return id

private def internWriteFd : M Nat := do
  let g ← get
  let sig : FuncSig := {
    quant := { forallPos := [0, 1] }
    paramVals := [
      .bits (.int .u64),
      .ptr (.bits (.int .u8) false) (.pool .static) (.var 0) (.var 1),
      .len 1 (.var 0) (.var 1)
    ]
    paramCaps := [.effect .io]
    retVals := [.bits (.int .u64)]
    retCaps := [.effect .io]
  }
  if let some e := g.externs.find? (fun e => e.name == "writeFd" && decide (e.sig = sig)) then
    return e.id
  let id := g.externs.size
  let decl : ExternDecl := { id, cc := .fast, name := "writeFd", sig, stackBytes := 0 }
  modify fun s => { s with externs := s.externs.push decl }
  return id

private def writeStdout (text name : String) : M Value := do
  let s := (← get).scope
  let some (wName, ioReg) := s.io | throw "write_stdout requires IoWait"
  let bs := text.toUTF8.toList
  if bs.isEmpty then
    return ⟨.u64, ← pureOp (.const .u64 0) [] name⟩
  let sid ← internStaticBytes bs
  let eid ← internWriteFd
  let p0 ← pos; let p1 ← pos
  let ptr ← vr; let n ← vr
  emit (.mem (.staticPtr ptr n p0 p1 sid))
  let fd ← lit 1
  let res ← vr name
  let ioNext ← cr wName
  push (.externCall eid [fd, ptr, n] [ioReg] [res] [ioNext] { pos := [(0, .var p0), (1, .var p1)] })
  enter { s with io := some (wName, ioNext) }
  return ⟨.u64, res⟩

private def invoke (f : String) (args : List Value) (name := "") : M (Option Value) := do
  let some (fn,id) := (← get).mod.funcs.zipIdx.find? (·.1.name == f) | throw s!"unknown function {f}"
  unless args.length == fn.params.length do throw s!"arity of {f}"
  let mut regs := #[]
  for (v,(_,t)) in args.zip fn.params do
    if let .slice _ _ := t then
      let (ptr,n) ← buffer v
      regs := regs.push ptr |>.push n
    else
      unless v.ty == t do throw s!"argument type for {f}"
      regs := regs.push v.reg
  let mut s := (← get).scope
  let ds ← if fn.result == .unit then pure [] else pure [← vr name]
  let mut sub : CallSubst := {}
  let mut inCaps := #[]
  let mut outCaps := #[]
  if fn.region.isSome then
    if s.owner.isEmpty then throw "missing Memory"
    sub := { cells := [(0,0)], pos := [(0,.var 0),(1,.var 1)] }
    let d ← cr s.owner
    inCaps := inCaps.push s.cap
    outCaps := outCaps.push d
    s := { s with cap := d }
  if !(fnIo fn).isEmpty then
    let some (wName, ioReg) := s.io | throw "missing IoWait"
    let d ← cr wName
    inCaps := inCaps.push ioReg
    outCaps := outCaps.push d
    s := { s with io := some (wName, d) }
  enter s
  push (.call id regs.toList inCaps.toList ds outCaps.toList sub)
  return ds.head?.map (Value.mk fn.result ·)

private def intWidthOf : Ast.Ty → M IntWidth
  | .u8 => pure .u8
  | .u16 => pure .u16
  | .u32 => pure .u32
  | .u64 | .bool => pure .u64
  | t => throw s!"expected integer scalar, got {repr t}"

private def comparison (w : IntWidth) (k : AluOp) (x y : Nat) (name : String) : M Value := do
  if w == .u64 then return ⟨.bool, ← pureOp (.alu k) [x,y] name⟩
  let bit ← pureOp (.alu k) [x,y]
  return ⟨.bool, ← pureOp .toWord [bit] name⟩

private partial def eval (e : Ast.Expr) (name := "") : M Value := do
  match e with
  | .var x => lookup x
  | .lit n => return ⟨.u64, ← pureOp (.const .u64 n.toUInt64) [] name⟩
  | .boolLit b => return ⟨.bool, ← pureOp (.const .u64 (if b then 1 else 0)) [] name⟩
  | .str _ => throw "string literal is only supported in write_stdout"
  | .op f .. => throw s!"unexpected data operation {f}"
  | .get p i => access p i name none
  | .unary "!" a =>
    let x ← eval a
    let w ← intWidthOf x.ty
    let z ← pureOp (.const w 0) []
    comparison w .eq x.reg z name
  | .unary op _ => throw s!"unsupported unary operator {op}"
  | .bin "!=" a b => eval (.unary "!" (.bin "==" a b)) name
  | .bin op a b =>
    let swap := op == ">" || op == ">="
    let k ← alu (if op == ">" then "<" else if op == ">=" then "<=" else op)
    let cmp := k == .eq || k == .lt || k == .le
    if (← get).opt then
      if let (.lit x,.lit y) := (a,b) then
        let (x,y) := if swap then (y,x) else (x,y)
        let v := evalAluOp k .u64 x.toUInt64 y.toUInt64
        return ⟨if cmp then .bool else .u64, ← pureOp (.const .u64 v) [] name⟩
    let x ← eval a
    let y ← eval b
    unless x.ty == y.ty && ([.u8,.u16,.u32,.u64].contains x.ty || (x.ty == .bool && k == .eq)) do
      throw "expected like-width integers or Bool equality"
    let (x,y) := if swap then (y,x) else (x,y)
    if cmp then return ← comparison (← intWidthOf x.ty) k x.reg y.reg name
    return ⟨x.ty, ← pureOp (.alu k) [x.reg,y.reg] name⟩
  | .call "U64" [a] => return ⟨.u64, ← pureOp .toWord [(← eval a).reg] name⟩
  | .call "U32" [a] => return ⟨.u32, ← pureOp (.unop (.trunc .u32)) [(← eval a).reg] name⟩
  | .call "U16" [a] => return ⟨.u16, ← pureOp (.unop (.trunc .u16)) [(← eval a).reg] name⟩
  | .call "U8" [a] => return ⟨.u8, ← pureOp (.unop (.trunc .u8)) [(← eval a).reg] name⟩
  | .call "write_stdout" [arg] =>
    let .str text := arg | throw "write_stdout expects string literal"
    writeStdout text name
  | .call "write_stdout" _ => throw "arity of write_stdout"
  | .call f args =>
    let some v ← invoke f (← args.mapM (eval ·)) name | throw "Unit call in value position"
    return v

/-- The midpoint separates initialized and uninitialized intervals. The empty
    arm transports the midpoint to the upper endpoint before leaving the loop. -/
private def zeroInit (p n u b : Nat) (io : Option Nat) (top done : Nat) : M Tree := do
  let x ← pureOp (.const .u32 0) []
  let z ← vr; let a ← cr; let r ← cr; let init ← cr
  emit (.mem (.zeroLen z 4 n false))
  emit (.ghost (.memSplit u a r z n))
  emit (.ghost (.emptyMem true a init))
  let fs ← takeFrames
  let m ← pos; let next ← pos
  let pre ← vr; let tail ← vr
  let l ← cr; let h ← cr; let base ← cr
  let ioLoop ← io.mapM fun _ => cr
  let t ← cr
  let eq ← vr; let one ← vr; let rest ← vr
  let empty ← cr; let share ← cr; let whole ← cr; let out ← cr
  emit (.ghost (.castPosCap eq true h empty))
  emit (.ghost (.emptyMem true empty share))
  emit (.ghost (.joinMem l share whole))
  emit (.ghost (.castPosCap eq false whole out))
  let stop := wrap (← takeFrames) { ir := .jmp done [] ([out,base] ++ ioLoop.toList ++ [t]) {} }
  let k ← vr; let left ← vr; let right ← vr; let addr ← vr
  let mid ← cr; let hi ← cr; let ready ← cr; let filled ← cr
  emit (.mem (.oneLen k one))
  emit (.mem (.ptrSplit left right 4 p pre tail))
  emit (.mem (.ptrSplit addr (← vr) 4 right k rest))
  emit (.ghost (.memSplit h mid hi k rest))
  emit (.mem (.put addr one mid ready [] none [x]))
  emit (.ghost (.joinMem l ready filled))
  let acc ← vr
  emit (.mem (.lenJoin acc pre k))
  let step := wrap (← takeFrames) { ir := .contLoop [acc,rest] ([filled,hi,base] ++ ioLoop.toList ++ [t]) {pos := [(m,.var next)]} }
  let test := fork (.brUnconsLen tail next eq one rest) stop step
  let ioPort := ioLoop.toList.map (·, .effect .io)
  let loopIR := Expr.loop [z,n] ([init,r,b] ++ io.toList ++ [top]) {pos := [(m,.var 0)]}
    [(pre,len 0 m),(tail,len m 1)]
    ([(l,mem 0 m),(h,.mem elem 0 (.var m) (.var 1) .uninit),(base,baseTy)] ++ ioPort ++ [(t,topTy)])
    {pos := [m]} test.ir
  let info : LowerLoop := { headers := [pre,tail], zeroInit := some ⟨pre,tail,n,p⟩ }
  return wrap fs { ir := loopIR, loops := [info] }

private def checkBinding (b : Ast.Binding) (v : Value) : M Unit := do
  if v.ty == .unit || b.2.any (· != v.ty) then throw s!"incorrect type for {b.1}"
  bindVar b.1 v

private def checkRail (cmd : Ast.Cmd) (r : Ast.Rail) : M Unit := do
  let g ← get
  let expected := capForm g.mod g.scope.owner g.region g.scope.ioName cmd
  let short := capShortForm g.mod g.scope.owner g.scope.ioName cmd
  unless r.cap.isEmpty || r.cap == expected || (!short.isEmpty && r.cap == short) do
    throw s!"capability mismatch {r.cap}, expected {expected}"

private def freeBuf (p : String) (r : Ast.Rail) : M Unit := do
  let (ptr,_) ← buffer (← lookup p)
  let s := (← get).scope
  let some (b,base) := s.base | throw "free requires the allocation base"
  unless r.cap == [b,",",s.owner] do throw "free requires # base, mem"
  let u ← cr; let raw ← cr; let bytes ← vr
  emit (.ghost (.dropMem s.cap u))
  emit (.ghost (.uncastMem bytes ptr (some (u,raw))))
  emit (.mem (.freeCell bytes base raw))
  enter { s with buf := none, base := none, owner := "" }

private def unreachableArm (r : Ast.Rail) : M (Option Ast.DeadReason) := do
  unless r.cap.isEmpty do throw "unexpected else capability"
  match r.spec with
  | [] => return none
  | [.unreachable reason] => return some reason
  | _ => throw "expected unreachable by auto or lemma"

mutual
private partial def statements (xs : List Ast.Stmt) : M Tree := do
  let .node c r body :: tail := xs | throw "expected return or continue"
  if let .eval (.call "free_u32_buf" [.var p]) := c then
    freeBuf p r
    return ← statements tail
  checkRail c r
  match c with
  | .bind [b] e => checkBinding b (← eval e b.1); statements tail
  | .eval (.call f args) =>
    if (← invoke f (← args.mapM (eval ·))).isSome then throw "expected Unit"
    statements tail
  | .store p i e =>
    let v ← eval e
    unless v.ty == .u32 do throw "expected U32 store"
    discard <| access p i "" (some v.reg)
    statements tail
  | .test test =>
    let (other,dead) ← match tail with
      | [.node .otherwise rail b] => do pure (b,← unreachableArm rail)
      | _ => pure (tail,none)
    if dead.isSome then throw "unreachable requires check_index"
    let cond ← match test with
      | .bin "==" e (.lit 0) => do
        let v ← eval e
        unless v.ty == .u64 do throw "expected like-width integers"
        pure (NarrowCond.brNz v.reg (← vr))
      | e => do pure (.brSwitch (← eval e).reg 1)
    let fs ← takeFrames
    let s := (← get).scope
    let no ← statements other
    enter s
    return wrap fs (fork cond no (← statements body))
  | _ =>
    unless tail.isEmpty do throw "statement after terminator"
    match c with
    | .ret e =>
      let vals ← e.mapM fun a => do return (← eval a).reg
      let s := (← get).scope
      if s.base.isSome then throw "allocation must be freed"
      return wrap (← takeFrames) { ir := .ret vals s.caps {} }
    | .next args =>
      Ast.checkContinue (← get).scope.loopNames args
      let vs ← args.mapM fun (_, a) => do return (← eval a).reg
      let s := (← get).scope
      let loopCaps := (if s.owner.isEmpty then [] else [s.cap]) ++
                      s.base.toList.map Prod.snd ++ s.io.toList.map Prod.snd ++ [s.top]
      return wrap (← takeFrames) { ir := .contLoop vs loopCaps {} }
    | .loop args =>
      let init ← args.mapM fun a => eval a.2
      let fs ← takeFrames
      let s := (← get).scope
      let mut vs := #[]
      for ((b,_),v) in args.zip init do
        let d ← vr b.1
        checkBinding b { v with reg := d }
        vs := vs.push (d,← scalar v.ty)
      let mut ports := #[]
      let mut ctx := (← get).scope
      if !s.owner.isEmpty then
        ctx := { ctx with cap := ← cr s.owner }
        ports := ports.push (ctx.cap,mem 0 1)
      if let some (b,_) := s.base then
        let d ← cr b
        ctx := { ctx with base := some (b,d) }
        ports := ports.push (d,baseTy)
      if let some (w,_) := s.io then
        let d ← cr w
        ctx := { ctx with io := some (w,d) }
        ports := ports.push (d,.effect .io)
      let t ← cr
      enter { ctx with top := t, loopNames := args.map (·.1.1) }
      let tree ← statements body
      let cs := (if s.owner.isEmpty then [] else [s.cap]) ++
                s.base.toList.map Prod.snd ++ s.io.toList.map Prod.snd ++ [s.top]
      let ir := Expr.loop (init.map Value.reg) cs {} vs.toList (ports.push (t,topTy)).toList {} tree.ir
      let headers := vs.toList.map Prod.fst
      let bindings := (args.map (·.1.1)).zip headers
      let nested := below 0 tree
      let info : LowerLoop := { headers, bindings, spec := r.spec }
      return wrap fs { nested with ir, loops := info :: nested.loops }
    | .inspect (.call "check_index" [cur, .var p]) =>
      let arms ← Ast.indexMatch p body
      let dead ← unreachableArm arms.missRail
      let v ← eval cur
      unless v.ty == .u64 do throw "check_index expects U64"
      let (_,n) ← buffer (← lookup p)
      let d ← vr arms.binder.1
      let fs ← takeFrames
      let s := (← get).scope
      checkBinding arms.binder ⟨.idx p,d⟩
      let yes ← statements arms.hit
      enter s
      return wrap fs (fork (.brLt v.reg n d) yes (← statements arms.miss) dead)
    | .inspect (.call "alloc_u32_buf" [n]) => allocate n body
    | _ => throw "expected Option match on alloc_u32_buf"

private partial def allocate (size : Ast.Expr) (arms : List Ast.Stmt) : M Tree := do
  let s := (← get).scope
  unless s.owner.isEmpty && (← get).region.isEmpty do throw "allocation requires an empty linear context"
  let (noneArms,someArms) := arms.partition (fun a => a matches .node (.arm "None" [] []) ..)
  let [.node (.arm "None" [] []) nr no, .node (.arm "Some" [] [(p,none)]) sr yes] :=
    noneArms ++ someArms
    | throw "expected exactly None and Some(p)"
  unless nr.spec.isEmpty && sr.spec.isEmpty do throw "unexpected allocation annotation"
  let [b,",",m] := sr.cap | throw "Some requires # base, mem"
  unless b != m && nr.cap.isEmpty do throw "invalid allocation capabilities"
  let n ← eval size
  unless n.ty == .u64 do throw "allocation size must be U64"
  let al ← lit 4
  let maxN ← lit ((2^64-1)/4)
  let valid ← pureOp (.alu .le) [n.reg,maxN]
  let bytes ← pureOp (.alu .mul) [n.reg,al]
  let checked ← pureOp (.alu .mul) [bytes,valid]
  let fs ← takeFrames
  -- Each join is named by its first fresh capability parameter.
  let failIo ← s.io.mapM fun (w,_) => do pure (w, ← cr w)
  let failTop ← cr
  let failId := (failIo.map Prod.snd).getD failTop
  enter { s with io := failIo, top := failTop }
  let failure ← statements no
  let miss : Tree := { ir := .jmp failId [] (s.io.toList.map Prod.snd ++ [s.top]) {} }
  let nz ← vr; let count ← vr; let raw ← vr; let align ← vr
  let u ← cr; let base ← cr b; let length ← vr (p ++ "_len")
  let ptr ← vr p; let uninit ← cr
  emit (.ghost (.castMem elem ptr raw align length u uninit))
  let cast ← takeFrames
  let memIn ← cr m; let baseIn ← cr b
  let ioIn ← s.io.mapM fun (w,_) => do pure (w, ← cr w)
  let topIn ← cr
  enter { s with buf := some (ptr,length), owner := m, cap := memIn, base := some (b,baseIn), io := ioIn, top := topIn }
  bindVar p ⟨.slice "" .u32,ptr⟩
  let someBody ← statements yes
  let fill ← zeroInit ptr length uninit base (s.io.map Prod.snd) s.top memIn
  let succPorts := [(memIn,mem 0 1),(baseIn,baseTy)] ++ (ioIn.toList.map fun (_,d) => (d,.effect .io)) ++ [(topIn,topTy)]
  let success := wrap cast (joinPoint memIn succPorts someBody fill)
  let release := wrap [.step (.mem (.freeCell raw base u))] miss
  let div := fork (.brDivLen count 4 length) success release
  let alloc := fork (.brAllocCell nz al 4 0 0 1 count raw align u base) div miss
  let failPorts := (failIo.toList.map fun (_,d) => (d,.effect .io)) ++ [(failTop,topTy)]
  return wrap fs (joinPoint failId failPorts failure (fork (.brNz checked nz) alloc miss))
end

private def function (id : Nat) (f : Ast.FnDecl) : M (Func × LowerFunc) := do
  let mut regs := #[]
  let mut lengths := #[]
  let mut params := #[]
  let mut buf := none
  let mut caps : List (Nat × Verify.C) := []
  let mut quant : FuncQuant := {}
  unless Verify.distinctNames (f.params.map Prod.fst) do throw "duplicate parameter"
  for (x,t) in f.params do
    let d ← vr x
    regs := regs.push (x,d)
    bindVar x ⟨t,d⟩
    if let .slice c elemTy := t then
      unless elemTy == .u32 do throw "M0 slice lowering supports U32 elements"
      if buf.isSome || f.region != some c then throw "expected a single bound slice"
      let n ← vr (x ++ "_len")
      lengths := lengths.push (x,n)
      buf := some (d,n)
      params := params.push (d,.ptr elem (.cell 0) (.var 0) (.var 1)) |>.push (n,len 0 1)
    else params := params.push (d,← scalar t)
  let m := fnMem f
  let w := fnIo f
  let mut expectedCap : List Ast.Tokens := []
  if let some c := f.region then
    unless buf.isSome && !m.isEmpty do throw "expected unchanged Memory@region[Unique; U32]"
    expectedCap := expectedCap ++ [memDecl c m]
  if !w.isEmpty then
    if m == w then throw "duplicate capability binder"
    expectedCap := expectedCap ++ [ioDecl w]
  let decl := match expectedCap with
    | [] => []
    | [x] => x
    | [x, y] => x ++ [","] ++ y
    | _ => []
  unless f.rail.cap == decl || (!decl.isEmpty && f.rail.cap == decl ++ ["->"] ++ decl) do
    throw (if f.region.isSome then "expected unchanged Memory@region[Unique; U32]" else "unexpected signature capability")
  if f.region.isSome then
    caps := caps ++ [(← cr m, mem 0 1)]
    quant := { forallNoms := ⟨[0],[],[],[],[],[]⟩, forallPos := [0,1] }
  let mut ioScope : Option (String × Nat) := none
  if !w.isEmpty then
    let ioReg ← cr w
    caps := caps ++ [(ioReg, .effect .io)]
    ioScope := some (w, ioReg)
  let top ← cr
  enter { (← get).scope with buf, owner := m, io := ioScope, top }
  let tree ← statements f.body
  let ret ← if f.result == .unit then pure [] else pure [← scalar f.result]
  let g ← get
  let fn : Func := {
    id, quant, paramVals := params.toList, paramCaps := caps, retVals := ret,
    retCaps := caps.map Prod.snd, body := tree.ir, numVals := g.nv, numCaps := g.nc, numPacks := 0 }
  return (fn,⟨id,f.name,regs.toList,lengths.toList,tree.loops,tree.sites⟩)

def lowerWithSpecMap (m : Ast.Module) (entryName : String) (opt := false) :
    Result (Prog × DebugNames × LowerSpecMap) := do
  unless Verify.distinctNames (m.funcs.map (·.name)) do throw "duplicate function"
  let some (entry,id) := m.funcs.zipIdx.find? (·.1.name == entryName) | throw s!"unknown entry {entryName}"
  unless entry.params.isEmpty do throw "entry must be closed"
  let mut names : DebugNames := {}
  let mut funcs := #[]
  let mut info := #[]
  if m.isData then
    let p ← Data.program m id
    for (f,i) in m.funcs.zipIdx do
      names := names.addFunc i { name := m.pkg ++ "." ++ f.name }
      info := info.push (LowerFunc.mk i f.name (f.params.map Prod.fst).zipIdx [] [] [])
    return (p,names,⟨info.toList⟩)
  let mut statics : Array StaticDecl := #[]
  let mut externs : Array ExternDecl := #[]
  for (f,i) in m.funcs.zipIdx do
    let init : Gen := {
      mod := m, opt, region := f.region.getD "",
      names := { name := m.pkg ++ "." ++ f.name }, statics, externs }
    let ((fn,metaFn),g) ← ((function i f).run init).mapError fun e => f.name ++ ": " ++ e
    funcs := funcs.push fn
    names := names.addFunc i g.names
    info := info.push metaFn
    statics := g.statics
    externs := g.externs
  let p : Prog := {
    schema := [], packs := [], sigs := [], statics := statics.toList, externs := externs.toList,
    funcs := funcs.toList, main := id, hasExtern := !externs.isEmpty }
  if let .error e := verifyProg p then
    for fn in p.funcs do
      unless verifyFunc p fn do throw (e ++ ": " ++ (names.funcNames fn.id).name)
    throw e
  return (p,names,⟨info.toList⟩)

def lower (m : Ast.Module) (entryName : String) (opt := false) : Result (Prog × DebugNames × Plan) := do
  let (p,names,info) ← lowerWithSpecMap m entryName opt
  return (p,names,info.plan)
end LambekLang
