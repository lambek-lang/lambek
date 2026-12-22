import LambekSpec.Syntax
import LambekText.DebugNames

/-! Parser for human-readable Forthish `.lirt`, inverting `PrintLirt.printLirt`.
Strictly outside the TCB: returns a `LambekSpec.Prog` that is subsequently
verified by `LambekSpec.verifyProg`. -/

namespace LambekText
open LambekSpec

private def isDelim (c : Char) : Bool :=
  "()[]|;:=+*/#".contains c

private structure Tok where
  text : String
  line : Nat
deriving Inhabited

private def tokenize (src : String) : Except String (Array Tok) := do
  let cs := src.toList.toArray
  let n := cs.size
  let mut i := 0
  let mut ln : Nat := 1
  let mut out : Array Tok := #[]
  while i < n do
    let c := cs[i]!
    if c == '\n' then
      ln := ln + 1; i := i + 1
    else if c.isWhitespace then
      i := i + 1
    else if c == '/' && i + 1 < n && cs[i + 1]! == '/' then
      i := i + 2
      while i < n && cs[i]! != '\n' do i := i + 1
    else if c == '"' then
      let start := i
      i := i + 1
      while i < n && cs[i]! != '"' do i := i + 1
      if i >= n then throw "unterminated hex string"
      i := i + 1
      out := out.push ⟨String.ofList (cs.extract start i).toList, ln⟩
    else if c == '-' && i + 1 < n && cs[i + 1]! == '>' then
      out := out.push ⟨"->", ln⟩; i := i + 2
    else if c == '=' && i + 1 < n && cs[i + 1]! == '>' then
      out := out.push ⟨"=>", ln⟩; i := i + 2
    else if c == ':' && i + 1 < n && cs[i + 1]! == '=' then
      out := out.push ⟨":=", ln⟩; i := i + 2
    else if isDelim c then
      out := out.push ⟨String.singleton c, ln⟩; i := i + 1
    else
      let start := i
      while i < n do
        let d := cs[i]!
        if d.isWhitespace || isDelim d || d == '"' ||
           (d == '-' && i + 1 < n && cs[i + 1]! == '>') then
          break
        i := i + 1
      out := out.push ⟨String.ofList (cs.extract start i).toList, ln⟩
  return out

private structure NsState where
  names : Array (String × Nat) := #[]
  next : Nat := 0
deriving Inhabited

private def NsState.lookup (s : NsState) (nm : String) : Option Nat :=
  (s.names.find? fun p => p.1 == nm).map Prod.snd

private def NsState.bind (s : NsState) (nm : String) (id : Nat) : NsState :=
  let next := max s.next (id + 1)
  match s.lookup nm with
  | some _ => { s with next }
  | none => { names := s.names.push (nm, id), next }

private structure TopState where
  funcs : NsState := {}
  types : NsState := {}
  packs : NsState := {}
  sigs : NsState := {}
  statics : NsState := {}
  externs : NsState := {}
deriving Inhabited

private structure LocalState where
  vals : NsState := {}
  caps : NsState := {}
  cells : NsState := {}
  pools : NsState := {}
  brands : NsState := {}
  packs : NsState := {}
  handles : NsState := {}
  stacks : NsState := {}
  pos : NsState := {}
  shares : NsState := {}
  joins : NsState := {}
deriving Inhabited

private structure PState where
  toks : Array Tok
  idx : Nat := 0
  top : TopState := {}
  loc : LocalState := {}

private abbrev PM := EStateM String PState

private def peek : PM String := do
  let s ← get
  return if s.idx < s.toks.size then s.toks[s.idx]!.text else ""

private def peekAt (k : Nat) : PM String := do
  let s ← get
  let j := s.idx + k
  return if j < s.toks.size then s.toks[j]!.text else ""

private def pop : PM String := do
  let s ← get
  if s.idx >= s.toks.size then throw "unexpected end of input"
  let t := s.toks[s.idx]!.text
  set { s with idx := s.idx + 1 }
  return t

private def eat (tok : String) : PM Bool := do
  if (← peek) == tok then
    let _ ← pop
    return true
  return false

/-- Eat a token only if it sits on the same source line as the previously consumed token. -/
private def eatSameLine (tok : String) : PM Bool := do
  let s ← get
  if s.idx > 0 && s.idx < s.toks.size then
    let prev := s.toks[s.idx - 1]!
    let cur := s.toks[s.idx]!
    if cur.text == tok && cur.line == prev.line then
      set { s with idx := s.idx + 1 }
      return true
  return false

private def expect (tok : String) : PM Unit := do
  let got ← pop
  unless got == tok do
    let s ← get
    throw s!"at token {s.idx - 1}: expected '{tok}', got '{got}'"

private def parseNat : PM Nat := do
  let t ← pop
  let some n := t.toNat? | throw s!"expected natural number, got '{t}'"
  return n

private def parseUInt64 : PM UInt64 := do
  let n ← parseNat
  if n >= 2 ^ 64 then throw s!"u64 out of range: {n}"
  return UInt64.ofNat n

private def stripSigil (sigil : String) (tok : String) : Except String (Option Nat × String) := do
  let pfx := if sigil.endsWith "." then (sigil.dropEnd 1).toString else sigil
  if sigil.endsWith "." then
    if tok.startsWith sigil then
      let rest := (tok.drop sigil.length).toString
      if rest.isEmpty then throw s!"empty name after '{sigil}'"
      return (none, rest)
    else if tok.startsWith pfx then
      let rest := (tok.drop pfx.length).toString
      let some n := rest.toNat? | throw s!"expected '{sigil}<name>' or '{pfx}<nat>', got '{tok}'"
      return (some n, rest)
    else throw s!"expected '{pfx}...', got '{tok}'"
  else
    unless tok.startsWith sigil do throw s!"expected '{sigil}...', got '{tok}'"
    let rest := (tok.drop sigil.length).toString
    if rest.isEmpty then throw s!"empty name after '{sigil}'"
    match rest.toNat? with
    | some n => return (some n, rest)
    | none => return (none, rest)

private def resolveNs (ns : NsState) (sigil tok : String) : Except String Nat := do
  let (num?, name) ← stripSigil sigil tok
  match num? with
  | some n => return n
  | none =>
    let some id := ns.lookup name | throw s!"unbound identifier '{tok}'"
    return id

private def bindNs (getNs : PState → NsState) (setNs : PState → NsState → PState)
    (sigil : String) : PM Nat := do
  let tok ← pop
  let (num?, name) ← match stripSigil sigil tok with
    | .ok r => pure r
    | .error e => throw e
  let explicit? ← if ← eat "=" then pure (some (← parseNat)) else pure none
  let s ← get
  let ns := getNs s
  let id := match explicit?, num? with
    | some n, _ => n
    | none, some n => n
    | none, none => ns.next
  let ns' := match num? with
    | some _ => { ns with next := max ns.next (id + 1) }
    | none => ns.bind name id
  set (setNs s ns')
  return id

private def useNs (getNs : PState → NsState) (sigil : String) : PM Nat := do
  let tok ← pop
  match resolveNs (getNs (← get)) sigil tok with
  | .ok n => return n
  | .error e => throw e

-- Top-level refs
private def useFunc : PM FuncId := useNs (·.top.funcs) "&"
private def useType : PM TypeId := useNs (·.top.types) "T."
private def usePackDecl : PM PackId := useNs (·.top.packs) "P."
private def useSig : PM SigId := useNs (·.top.sigs) "S."
private def useStatic : PM Nat := useNs (·.top.statics) "D."
private def useExtern : PM Nat := useNs (·.top.externs) "E."

private def bindTopFunc : PM FuncId := bindNs (·.top.funcs) (fun s ns => { s with top := { s.top with funcs := ns } }) "&"
private def bindTopType : PM TypeId := bindNs (·.top.types) (fun s ns => { s with top := { s.top with types := ns } }) "T."
private def bindTopPack : PM PackId := bindNs (·.top.packs) (fun s ns => { s with top := { s.top with packs := ns } }) "P."
private def bindTopSig : PM SigId := bindNs (·.top.sigs) (fun s ns => { s with top := { s.top with sigs := ns } }) "S."
private def bindTopStatic : PM Nat := bindNs (·.top.statics) (fun s ns => { s with top := { s.top with statics := ns } }) "D."
private def bindTopExtern : PM Nat := bindNs (·.top.externs) (fun s ns => { s with top := { s.top with externs := ns } }) "E."

-- Local binders & uses
private def bindVal : PM VReg := bindNs (·.loc.vals) (fun s ns => { s with loc := { s.loc with vals := ns } }) "%"
private def bindCap : PM CapVar := bindNs (·.loc.caps) (fun s ns => { s with loc := { s.loc with caps := ns } }) "@"
private def bindCell : PM CellVar := bindNs (·.loc.cells) (fun s ns => { s with loc := { s.loc with cells := ns } }) "c."
private def bindPool : PM PoolVar := bindNs (·.loc.pools) (fun s ns => { s with loc := { s.loc with pools := ns } }) "$"
private def bindBrand : PM BrandVar := bindNs (·.loc.brands) (fun s ns => { s with loc := { s.loc with brands := ns } }) "~"
private def bindPackVar : PM PackVar := bindNs (·.loc.packs) (fun s ns => { s with loc := { s.loc with packs := ns } }) "!"
private def bindHandle : PM HandleVar := bindNs (·.loc.handles) (fun s ns => { s with loc := { s.loc with handles := ns } }) "^"
private def bindStack : PM StackVar := bindNs (·.loc.stacks) (fun s ns => { s with loc := { s.loc with stacks := ns } }) "s."
private def bindPos : PM PosVar := bindNs (·.loc.pos) (fun s ns => { s with loc := { s.loc with pos := ns } }) "'"
private def bindShare : PM ShareVar := bindNs (·.loc.shares) (fun s ns => { s with loc := { s.loc with shares := ns } }) "?"
private def bindJoin : PM JoinId := bindNs (·.loc.joins) (fun s ns => { s with loc := { s.loc with joins := ns } }) "j."

private def useVal : PM VReg := useNs (·.loc.vals) "%"
private def useCap : PM CapVar := useNs (·.loc.caps) "@"
private def useCell : PM CellVar := useNs (·.loc.cells) "c."
private def usePool : PM PoolVar := useNs (·.loc.pools) "$"
private def useBrand : PM BrandVar := useNs (·.loc.brands) "~"
private def usePackVar : PM PackVar := useNs (·.loc.packs) "!"
private def useHandle : PM HandleVar := useNs (·.loc.handles) "^"
private def useStack : PM StackVar := useNs (·.loc.stacks) "s."
private def usePos : PM PosVar := useNs (·.loc.pos) "'"
private def useShare : PM ShareVar := useNs (·.loc.shares) "?"
private def useJoin : PM JoinId := useNs (·.loc.joins) "j."

private def parseParenList {α : Type} (p : PM α) : PM (List α) := do
  expect "("
  let mut out : Array α := #[]
  while (← peek) != ")" do
    out := out.push (← p)
  expect ")"
  return out.toList

private def parseBrackList {α : Type} (p : PM α) : PM (List α) := do
  expect "["
  let mut out : Array α := #[]
  while (← peek) != "]" do
    out := out.push (← p)
  expect "]"
  return out.toList

private def parseIntWidthStr : String → Except String IntWidth
  | "u8" => .ok .u8 | "u16" => .ok .u16 | "u32" => .ok .u32 | "u64" => .ok .u64
  | s => .error s!"expected int width, got '{s}'"

private def parseIntWidth : PM IntWidth := do
  match parseIntWidthStr (← pop) with | .ok w => return w | .error e => throw e

private def parseSimdWidthStr : String → Except String SimdWidth
  | "v128" => .ok .v128 | "v256" => .ok .v256 | "v512" => .ok .v512
  | s => .error s!"expected SIMD width, got '{s}'"

private def parseSimdShapeStr (s : String) : Except String SimdShape := do
  let [ws, ls] := s.splitOn "x" | throw s!"expected SIMD shape, got '{s}'"
  let w ← parseSimdWidthStr ws
  let l ← match ls with
    | "8" => pure IntWidth.u8 | "16" => pure IntWidth.u16
    | "32" => pure IntWidth.u32 | "64" => pure IntWidth.u64
    | _ => throw s!"invalid SIMD lane width '{ls}'"
  return ⟨w, l⟩

private def parseBitsRepStr (s : String) : Except String BitsRep :=
  match s with
  | "u8" => .ok (.int .u8) | "u16" => .ok (.int .u16)
  | "u32" => .ok (.int .u32) | "u64" => .ok (.int .u64)
  | "f32" => .ok (.float .f32) | "f64" => .ok (.float .f64)
  | _ => (parseSimdShapeStr s).map .vec

private def parseCallConv : PM CallConv := do
  match ← pop with
  | "fast" => return .fast | "sysv" => return .sysv | "bare" => return .bare
  | t => throw s!"expected calling convention, got '{t}'"

private def parseEffectKind : PM EffectKind := do
  match ← pop with
  | "io" => return .io | "exit" => return .exit | "mmio" => return .mmio
  | "tau" => return .tau | "sync" => return .sync
  | t => throw s!"expected effect kind, got '{t}'"

private def parseIsaFeat : PM IsaFeat := do
  match ← pop with
  | "cx16" => return .cx16 | "avx2" => return .avx2 | "fma3" => return .fma3
  | "avx512" => return .avx512 | "neon" => return .neon | "ssse3" => return .ssse3
  | "pclmul" => return .pclmul | "vpclmul" => return .vpclmul | "vnni" => return .vnni
  | "popcnt" => return .popcnt
  | t => throw s!"expected ISA feature, got '{t}'"

private def parseSyncOrder : PM SyncOrder := do
  match ← pop with
  | "relaxed" => return .relaxed | "acquire" => return .acquire | "release" => return .release
  | "acqRel" => return .acqRel | "seqCst" => return .seqCst
  | t => throw s!"expected sync order, got '{t}'"

private def parseSyncScope : PM SyncScope := do
  match ← pop with
  | "system" => return .system | "dma" => return .dma
  | t => throw s!"expected sync scope, got '{t}'"

private def parseFenceKind : PM FenceKind := do
  match ← pop with
  | "compiler" => return .compiler
  | "globalExpedited" => return .globalExpedited
  | s =>
    let ["mem", ks, scs] := s.splitOn "." | throw s!"expected fence kind, got '{s}'"
    let k ← match ks with
      | "acquire" => pure SyncFenceKind.acquire | "release" => pure SyncFenceKind.release
      | "acqRel" => pure SyncFenceKind.acqRel | "seqCst" => pure SyncFenceKind.seqCst
      | "storeStore" => pure SyncFenceKind.storeStore
      | _ => throw s!"unknown fence kind '{ks}'"
    let sc ← match scs with
      | "system" => pure SyncScope.system | "dma" => pure SyncScope.dma
      | _ => throw s!"unknown fence scope '{scs}'"
    return .mem k sc

private def parseAtomicRmw : PM AtomicRmwOp := do
  match ← pop with
  | "xchg" => return .xchg | "add" => return .add | "sub" => return .sub
  | "and" => return .and | "or" => return .or | "xor" => return .xor
  | t => throw s!"expected atomic RMW op, got '{t}'"

private def parseSlotRep : PM SlotRep := do
  match ← pop with
  | "word" => return .word false | "nz" => return .word true
  | "ptr" => return .ptr | "optPtr" => return .optPtr
  | t => throw s!"expected slot rep, got '{t}'"

private def parseDiscSpec : PM DiscSpec := do
  match ← pop with
  | "unit" => return .unit
  | "tag" =>
    expect "["; let off ← parseNat; let w ← parseIntWidth; expect "]"
    return .tag off w
  | "niche-zero" =>
    expect "["; let off ← parseNat; expect "]"
    return .nicheZero off
  | t => throw s!"expected disc spec, got '{t}'"

private def parsePackDisc : PM PackDisc := do
  match ← pop with
  | "unit" => return .unit
  | "tag" => return .tag
  | "niche-null" => expect "["; let i ← parseNat; expect "]"; return .nicheNull i
  | "niche-zero" => expect "["; let i ← parseNat; expect "]"; return .nicheZero i
  | t => throw s!"expected pack disc, got '{t}'"

private def parsePoolMode : PM PoolMode := do
  match ← pop with
  | "rw" => return .rw | "ro" => return .ro true | "ro-nosync" => return .ro false
  | t => throw s!"expected pool mode, got '{t}'"

private def parseDeclPool : PM DeclPool := do
  let t ← pop
  if t == "static" then return .static
  if t.startsWith "$p" then
    let some n := (t.drop 2).toString.toNat? | throw s!"invalid DeclPool '{t}'"
    return .param n
  throw s!"expected DeclPool, got '{t}'"

private def parsePackPool : PM PackPool := do
  let t ← pop
  if t == "static" then return .static
  if t.startsWith "$p" then
    let some n := (t.drop 2).toString.toNat? | throw s!"invalid PackPool '{t}'"
    return .param n
  if t.startsWith "$l" then
    let some n := (t.drop 2).toString.toNat? | throw s!"invalid PackPool '{t}'"
    return .local n
  throw s!"expected PackPool, got '{t}'"

private def parsePoolRef : PM PoolRef := do
  if (← peek) == "static" then let _ ← pop; return .static
  return .var (← usePool)

private def parsePosExpr : PM PosExpr := do
  let p ← usePos
  if ← eat "+" then return .offset p (← parseNat)
  return .var p

private def exactLog2 : Nat → Option Nat
  | 0 => none
  | 1 => some 0
  | n => Id.run do
    let mut x := n
    let mut e := 0
    while x > 1 do
      if x % 2 != 0 then return none
      x := x / 2
      e := e + 1
    return some e

private def parsePow2Tok : PM Nat := do
  let t ← pop
  if t.startsWith "2^" then
    let some e := (t.drop 2).toString.toNat? | throw s!"invalid power of two '{t}'"
    return e
  let some d := t.toNat? | throw s!"expected denominator, got '{t}'"
  let some e := exactLog2 d | throw s!"denominator '{d}' is not a power of two"
  return e

private def mkPosDyadic (num exp : Nat) : Except String PosDyadic :=
  if h1 : num % 2 = 1 then
    if h2 : num ≤ 2 ^ exp then .ok ⟨num, exp, h1, h2⟩
    else .error s!"dyadic {num}/2^{exp} exceeds 1"
  else .error s!"dyadic numerator {num} must be odd"

private def mkPosCoeff (num : Nat) (exp : Int) : Except String PosDyadicCoeff :=
  if h : num % 2 = 1 then .ok ⟨num, exp, h⟩
  else .error s!"coefficient numerator {num} must be odd"

private def buildSorted : (xs : List (Nat × PosDyadicCoeff)) →
    Except String { ts : List (Nat × PosDyadicCoeff) // ts.Pairwise (fun a b => a.1 < b.1) }
  | [] => .ok ⟨[], .nil⟩
  | x :: xs => do
    let ⟨ts, ht⟩ ← buildSorted xs
    have hrel : ∀ y ∈ ts, x.1 < y.1 ∨ ¬ (x.1 < y.1) := fun y _ =>
      if h : x.1 < y.1 then .inl h else .inr h
    let _ := hrel
    if hall : ts.all (fun y => decide (x.1 < y.1)) = true then
      have hp : ∀ y ∈ ts, x.1 < y.1 := fun y hy => by
        have := List.all_eq_true.mp hall y hy
        exact of_decide_eq_true this
      .ok ⟨x :: ts, .cons hp ht⟩
    else .error "share variables must be strictly sorted"

private def parseShareExpr : PM ShareExpr := do
  let mut const? : Option PosDyadic := none
  let mut terms : Array (Nat × PosDyadicCoeff) := #[]
  let mut first := true
  while first || (← eat "+") do
    first := false
    let t ← peek
    if t.startsWith "?" then
      let v ← useShare
      match mkPosCoeff 1 0 with
      | .ok c => terms := terms.push (v, c)
      | .error e => throw e
    else
      let num ← parseNat
      if ← eat "/" then
        let exp ← parsePow2Tok
        if ← eat "*" then
          let v ← useShare
          match mkPosCoeff num (Int.ofNat exp) with
          | .ok c => terms := terms.push (v, c)
          | .error e => throw e
        else
          if const?.isSome then throw "duplicate constant in share expression"
          match mkPosDyadic num exp with
          | .ok d => const? := some d
          | .error e => throw e
      else if ← eat "*" then
        let exp ← parsePow2Tok
        expect "*"
        let v ← useShare
        match mkPosCoeff num (-Int.ofNat exp) with
        | .ok c => terms := terms.push (v, c)
        | .error e => throw e
      else
        if const?.isSome then throw "duplicate constant in share expression"
        match mkPosDyadic num 0 with
        | .ok d => const? := some d
        | .error e => throw e
  let ⟨ts, hsorted⟩ ← match buildSorted terms.toList with
    | .ok r => pure r
    | .error e => throw e
  match const? with
  | some d => return ⟨some d, ts, hsorted, Or.inl rfl⟩
  | none =>
    match ts, hsorted with
    | [], _ => throw "empty share expression"
    | t :: rest, hs => return ⟨none, t :: rest, hs, Or.inr (by intro hc; cases hc)⟩

private def parseReadPerm : PM ReadPerm := do
  if ← eat "imm" then return .imm
  return .share (← parseShareExpr)

private def parseMemPerm : PM MemPerm := do
  if ← eat "uninit" then return .uninit
  return .read (← parseReadPerm)

private def parseOwner {P : Type} (pp : PM P) : PM (Owner P) := do
  let t ← peek
  if t == "dep" then
    let _ ← pop; expect "("; let r ← pp; expect ")"; return .pool r true
  if t.startsWith "c." || (t.startsWith "c" && (t.drop 1).toString.toNat?.isSome) then
    return .cell (← useCell)
  return .pool (← pp) false

private def parseElemTy {P : Type} (pp : PM P) : PM (ElemTy P) := do
  let t ← peek
  if t.startsWith "T." || (t.startsWith "T" && (t.drop 1).toString.toNat?.isSome) then
    let tid ← useType
    let ps ← if (← peek) == "[" then parseBrackList pp else pure []
    return .data tid ps
  if t.startsWith "P." || (t.startsWith "P" && (t.drop 1).toString.toNat?.isSome) then
    let pid ← usePackDecl
    expect "["
    let mut ps : Array P := #[]
    while (← peek) != ";" do ps := ps.push (← pp)
    expect ";"
    let mut reps : Array SlotRep := #[]
    while (← peek) != "]" do reps := reps.push (← parseSlotRep)
    expect "]"
    return .pack pid ps.toList reps.toList
  let tok ← pop
  let (repStr, align1) :=
    if tok.endsWith "@1" then ((tok.dropEnd 2).toString, true) else (tok, false)
  match parseBitsRepStr repStr with
  | .ok rep => return .bits rep align1
  | .error e => throw e

private def parseAtomicTy {P : Type} (pp : PM P) : PM (AtomicTy P) := do
  let t ← peek
  if t == "pair128" then
    let _ ← pop; expect "["; let tid ← useType; expect "]"; return .pair128 tid
  if t == "aptr" then
    let _ ← pop; expect "["; let pid ← usePackDecl
    let mut ps : Array P := #[]
    while (← peek) != "]" do ps := ps.push (← pp)
    expect "]"
    return .ptr pid ps.toList
  return .scalar (← parseIntWidth)

private def parseValTy {P : Type} (pp : PM P) : PM (ValTy P) := do
  match ← peek with
  | "nz" => let _ ← pop; return .nz
  | "fn-ptr" => let _ ← pop; expect "["; let s ← useSig; expect "]"; return .fnPtr s
  | "closure" =>
    let _ ← pop; expect "["
    let r ← pp; let sid ← useSig; let env ← parseNat
    let mut extra : Array (P × Nat) := #[]
    while (← peek) != "]" do
      let pr ← pp; expect ":"; let i ← parseNat
      extra := extra.push (pr, i)
    expect "]"
    return .closure r sid env extra.toList
  | "mmio-ptr" => let _ ← pop; expect "["; let w ← parseIntWidth; expect "]"; return .mmioPtr w
  | "ptr" =>
    let _ ← pop; expect "["
    let ty ← parseElemTy pp; let o ← parseOwner pp; let lo ← parsePosExpr; let hi ← parsePosExpr
    expect "]"
    return .ptr ty o lo hi
  | "len" =>
    let _ ← pop; expect "["; let st ← parseNat; let lo ← parsePosExpr; let hi ← parsePosExpr; expect "]"
    return .len st lo hi
  | "idx" =>
    let _ ← pop; expect "["; let st ← parseNat; let lo ← parsePosExpr; let hi ← parsePosExpr; expect "]"
    return .idx st lo hi
  | "cut" =>
    let _ ← pop; expect "["; let st ← parseNat; let lo ← parsePosExpr; let hi ← parsePosExpr; expect "]"
    return .cut st lo hi
  | "is-one" =>
    let _ ← pop; expect "["; let st ← parseNat; let lo ← parsePosExpr; let hi ← parsePosExpr; expect "]"
    return .isOne st lo hi
  | "eq-pos" =>
    let _ ← pop; expect "["; let p1 ← parsePosExpr; let p2 ← parsePosExpr; expect "]"
    return .eqPos p1 p2
  | "lt-pos" =>
    let _ ← pop; expect "["; let lo ← parsePosExpr; let hi ← parsePosExpr; expect "]"
    return .ltPos lo hi
  | "align" =>
    let _ ← pop; expect "["; let c ← useCell; let p ← parsePosExpr; let a ← parseNat; expect "]"
    return .align c p a
  | "pack-tag" =>
    let _ ← pop; expect "["
    let pid ← usePackDecl
    let ps ← if (← peek) == "(" then parseParenList pp else pure []
    let pv ← usePackVar
    let pown ← if ← eat "ro" then do expect "("; let r ← pp; expect ")"; pure (.ro r) else pure .own
    expect "]"
    return .packTag pid ps pv pown
  | "pack-slot" =>
    let _ ← pop; expect "["
    let pid ← usePackDecl
    let ps ← if (← peek) == "(" then parseParenList pp else pure []
    let pv ← usePackVar
    let idx ← parseNat
    let dep ← eat "dep"
    let pown ← if ← eat "ro" then do expect "("; let r ← pp; expect ")"; pure (.ro r) else pure .own
    expect "]"
    return .packSlot pid ps pv idx dep pown
  | "thread-id" =>
    let _ ← pop; expect "["; let h ← useHandle; expect "]"; return .threadId h
  | tok =>
    let _ ← pop
    match parseBitsRepStr tok with
    | .ok rep => return .bits rep
    | .error e => throw e

private def parseTargetNat (sigil : String) : PM Nat := do
  let tok ← pop
  let (num?, _) ← match stripSigil sigil tok with
    | .ok r => pure r
    | .error e => throw e
  let some n := num? | throw s!"expected numeric target '{sigil}<nat>', got '{tok}'"
  return n

private def parseCallSubst : PM CallSubst := do
  unless ← eat "subst" do return {}
  expect "["
  let mut cs : Array (CellVar × CellVar) := #[]
  let mut ps : Array (PoolVar × PoolRef) := #[]
  let mut bs : Array (BrandVar × BrandVar) := #[]
  let mut ks : Array (PackVar × PackVar) := #[]
  let mut hs : Array (HandleVar × HandleVar) := #[]
  let mut os : Array (PosVar × PosExpr) := #[]
  let mut ss : Array (ShareVar × ShareExpr) := #[]
  while (← peek) != "]" do
    let t ← peek
    if t.startsWith "c" then
      let a ← parseTargetNat "c."; expect ":="; let b ← useCell; cs := cs.push (a, b)
    else if t.startsWith "$" then
      let a ← parseTargetNat "$"; expect ":="; let b ← parsePoolRef; ps := ps.push (a, b)
    else if t.startsWith "~" then
      let a ← parseTargetNat "~"; expect ":="; let b ← useBrand; bs := bs.push (a, b)
    else if t.startsWith "!" then
      let a ← parseTargetNat "!"; expect ":="; let b ← usePackVar; ks := ks.push (a, b)
    else if t.startsWith "^" then
      let a ← parseTargetNat "^"; expect ":="; let b ← useHandle; hs := hs.push (a, b)
    else if t.startsWith "'" then
      let a ← parseTargetNat "'"; expect ":="; let b ← parsePosExpr; os := os.push (a, b)
    else if t.startsWith "?" then
      let a ← parseTargetNat "?"; expect ":="; let b ← parseShareExpr; ss := ss.push (a, b)
    else throw s!"unexpected token '{t}' in subst"
  expect "]"
  return ⟨cs.toList, ps.toList, bs.toList, ks.toList, hs.toList, os.toList, ss.toList⟩

private def parseExistsWits : PM ExistsWits := do
  unless ← eat "wits" do return {}
  expect "["
  let mut cs : Array (CellVar × CellVar) := #[]
  let mut ps : Array (PoolVar × PoolRef) := #[]
  let mut ks : Array (PackVar × PackVar) := #[]
  let mut hs : Array (HandleVar × HandleVar) := #[]
  let mut os : Array (PosVar × PosExpr) := #[]
  while (← peek) != "]" do
    let t ← peek
    if t.startsWith "c" then
      let a ← parseTargetNat "c."; expect ":="; let b ← useCell; cs := cs.push (a, b)
    else if t.startsWith "$" then
      let a ← parseTargetNat "$"; expect ":="; let b ← parsePoolRef; ps := ps.push (a, b)
    else if t.startsWith "!" then
      let a ← parseTargetNat "!"; expect ":="; let b ← usePackVar; ks := ks.push (a, b)
    else if t.startsWith "^" then
      let a ← parseTargetNat "^"; expect ":="; let b ← useHandle; hs := hs.push (a, b)
    else if t.startsWith "'" then
      let a ← parseTargetNat "'"; expect ":="; let b ← parsePosExpr; os := os.push (a, b)
    else throw s!"unexpected token '{t}' in wits"
  expect "]"
  return ⟨cs.toList, ps.toList, ks.toList, hs.toList, os.toList⟩

private def parseCapTy {P : Type} (pp : PM P) : PM (CapTy P) := do
  match ← pop with
  | "mem" =>
    expect "["
    let ty ← parseElemTy pp; let c ← useCell; let lo ← parsePosExpr; let hi ← parsePosExpr; let m ← parseMemPerm
    expect "]"
    return .mem ty c lo hi m
  | "pad" =>
    expect "["; let c ← useCell; let lo ← parsePosExpr; let hi ← parsePosExpr; let m ← parseMemPerm; expect "]"
    return .pad c lo hi m
  | "tag-tok" =>
    expect "["
    let tid ← useType; let arm ← parseNat; let c ← useCell
    let lo ← parsePosExpr; let hi ← parsePosExpr; let off ← parseNat; let len ← parseNat; let m ← parseMemPerm
    expect "]"
    return .tagTok tid arm c lo hi off len m
  | "base" =>
    expect "["; let c ← useCell; let lo ← parsePosExpr; let hi ← parsePosExpr; expect "]"
    return .base c lo hi
  | "pool-cap" =>
    expect "["; let r ← pp; let p ← parseReadPerm; let mode ← parsePoolMode; expect "]"
    return .poolCap r p mode
  | "pool-dead" => expect "["; let r ← pp; expect "]"; return .poolDead r
  | "reclaim" =>
    expect "["
    let r ← pp; let ty ← parseElemTy pp; let c ← useCell; let lo ← parsePosExpr; let hi ← parsePosExpr; let m ← parseMemPerm
    expect "]"
    return .reclaim r ty c lo hi m
  | "brand" => expect "["; let r ← useBrand; expect "]"; return .brand r
  | "pack-cap" =>
    expect "["
    let pid ← usePackDecl
    let ps ← if (← peek) == "(" then parseParenList pp else pure []
    let pv ← usePackVar
    expect "]"
    return .packCap pid ps pv
  | "stack-top" => expect "["; let d ← parseNat; let s ← useStack; expect "]"; return .stackTop d s
  | "stack-frame" =>
    expect "["
    let c ← useCell; let lo ← parsePosExpr; let hi ← parsePosExpr
    let pd ← parseNat; let pb ← parseNat; let al ← parseNat; let sp ← useStack; let sn ← useStack
    expect "]"
    return .stackFrame c lo hi pd pb al sp sn
  | "effect" => expect "["; let e ← parseEffectKind; expect "]"; return .effect e
  | "feat" => expect "["; let f ← parseIsaFeat; expect "]"; return .feat f
  | "opaque" =>
    expect "["
    let oid ← parseNat; let tag ← parseNat; let sh ← parseShareExpr
    let send ← match ← pop with
      | "send" => pure true | "nosend" => pure false
      | t => throw s!"expected send/nosend, got '{t}'"
    expect "]"
    return .opaque oid tag sh send
  | "atomic" =>
    expect "["
    let ty ← parseAtomicTy pp; let c ← useCell; let lo ← parsePosExpr; let hi ← parsePosExpr; let sh ← parseShareExpr
    expect "]"
    return .atomic ty c lo hi sh
  | "thread-handle" =>
    expect "["; let h ← useHandle; let fn ← useFunc; let σ ← parseCallSubst; expect "]"
    return .threadHandle h fn σ
  | t => throw s!"expected CapTy, got '{t}'"

private def parseNomQuant (doBind : Bool) : PM NomQuant := do
  expect "["
  let mut cs : Array CellVar := #[]
  let mut ps : Array PoolVar := #[]
  let mut ks : Array PackVar := #[]
  let mut hs : Array HandleVar := #[]
  let mut os : Array PosVar := #[]
  while (← peek) != "]" do
    let t ← peek
    if t.startsWith "c" then cs := cs.push (← if doBind then bindCell else parseTargetNat "c.")
    else if t.startsWith "$" then ps := ps.push (← if doBind then bindPool else parseTargetNat "$")
    else if t.startsWith "!" then ks := ks.push (← if doBind then bindPackVar else parseTargetNat "!")
    else if t.startsWith "^" then hs := hs.push (← if doBind then bindHandle else parseTargetNat "^")
    else if t.startsWith "'" then os := os.push (← if doBind then bindPos else parseTargetNat "'")
    else throw s!"unexpected token '{t}' in NomQuant"
  expect "]"
  return ⟨cs.toList, ps.toList, ks.toList, hs.toList, os.toList⟩

private def parseOptNomQuant (kw : String) (doBind : Bool) : PM NomQuant := do
  if ← eat kw then parseNomQuant doBind else return {}

private def parseFuncQuant (doBind : Bool) : PM FuncQuant := do
  let mut cells : Array Nat := #[]
  let mut pools : Array Nat := #[]
  let mut brands : Array Nat := #[]
  let mut packs : Array Nat := #[]
  let mut handles : Array Nat := #[]
  let mut stacks : Array Nat := #[]
  let mut pos : Array Nat := #[]
  let mut shares : Array Nat := #[]
  if ← eat "forall" then
    expect "["
    while (← peek) != "]" do
      let t ← peek
      if t.startsWith "c" then cells := cells.push (← if doBind then bindCell else parseTargetNat "c.")
      else if t.startsWith "$" then pools := pools.push (← if doBind then bindPool else parseTargetNat "$")
      else if t.startsWith "~" then brands := brands.push (← if doBind then bindBrand else parseTargetNat "~")
      else if t.startsWith "!" then packs := packs.push (← if doBind then bindPackVar else parseTargetNat "!")
      else if t.startsWith "^" then handles := handles.push (← if doBind then bindHandle else parseTargetNat "^")
      else if t.startsWith "s" then stacks := stacks.push (← if doBind then bindStack else parseTargetNat "s.")
      else if t.startsWith "'" then pos := pos.push (← if doBind then bindPos else parseTargetNat "'")
      else if t.startsWith "?" then shares := shares.push (← if doBind then bindShare else parseTargetNat "?")
      else throw s!"unexpected token '{t}' in forall"
    expect "]"
  let ex ← parseOptNomQuant "exists" false
  return ⟨⟨cells.toList, pools.toList, brands.toList, packs.toList, handles.toList, stacks.toList⟩,
    pos.toList, shares.toList, ex⟩

private def parseHexBytes : PM (List UInt8) := do
  let tok ← pop
  unless tok.startsWith "\"" && tok.endsWith "\"" && tok.length >= 2 do
    throw s!"expected hex string, got '{tok}'"
  let inner := (tok.drop 1 |>.dropEnd 1).toString
  let cs := inner.toList.toArray
  if cs.size % 2 != 0 then throw s!"odd-length hex string {tok}"
  let hexNib (c : Char) : Except String Nat :=
    if '0' ≤ c && c ≤ '9' then .ok (c.toNat - 48)
    else if 'a' ≤ c && c ≤ 'f' then .ok (c.toNat - 87)
    else if 'A' ≤ c && c ≤ 'F' then .ok (c.toNat - 55)
    else .error s!"invalid hex char '{c}'"
  let mut out : Array UInt8 := #[]
  let mut i := 0
  while i < cs.size do
    match hexNib cs[i]!, hexNib cs[i + 1]! with
    | .ok hi, .ok lo => out := out.push (UInt8.ofNat (hi * 16 + lo))
    | .error e, _ | _, .error e => throw e
    i := i + 2
  return out.toList

private def parseHexString : PM String := do
  let bs ← parseHexBytes
  match String.fromUTF8? bs.toByteArray with
  | some s => return s
  | none => throw "invalid UTF-8 in hex string"

private def parseFuncSig : PM FuncSig := do
  let saved ← get
  set { saved with loc := {} }
  let q ← parseFuncQuant false
  let pv ← parseParenList (parseValTy parsePoolRef)
  expect "->"
  let rv ← parseParenList (parseValTy parsePoolRef)
  let (pc, rc) ← if ← eatSameLine "#" then do
    let a ← parseParenList (parseCapTy parsePoolRef)
    expect "->"
    let b ← parseParenList (parseCapTy parsePoolRef)
    pure (a, b)
  else pure ([], [])
  modify fun s => { s with loc := saved.loc }
  return ⟨q, pv, pc, rv, rc⟩

private def parseSimdOpStr (s : String) : Except String SimdOp := do
  let ps := s.splitOn "."
  match ps with
  | ["simd", "bin", opS, shS] =>
    let op ← match opS with
      | "add" => pure SimdBinOp.add | "sub" => pure SimdBinOp.sub | "and" => pure SimdBinOp.and
      | "or" => pure SimdBinOp.or | "xor" => pure SimdBinOp.xor | "umin" => pure SimdBinOp.umin
      | "umax" => pure SimdBinOp.umax | "smin" => pure SimdBinOp.smin | "smax" => pure SimdBinOp.smax
      | "eq" => pure SimdBinOp.eq | "lt" => pure SimdBinOp.lt | "slt" => pure SimdBinOp.slt
      | "hadd" => pure SimdBinOp.hadd | "mul" => pure SimdBinOp.mul | "andnot" => pure SimdBinOp.andnot
      | "uaddSat" => pure SimdBinOp.uaddSat | "usubSat" => pure SimdBinOp.usubSat
      | "saddSat" => pure SimdBinOp.saddSat | "ssubSat" => pure SimdBinOp.ssubSat
      | "umulhi" => pure SimdBinOp.umulhi | "smulhi" => pure SimdBinOp.smulhi
      | _ => throw s!"unknown simd bin op '{opS}'"
    return .bin op (← parseSimdShapeStr shS)
  | ["simd", "shift", opS, shS] =>
    let op ← match opS with
      | "shl" => pure SimdShiftOp.shl | "shr" => pure SimdShiftOp.shr | "sar" => pure SimdShiftOp.sar
      | _ => throw s!"unknown simd shift op '{opS}'"
    return .shift op (← parseSimdShapeStr shS)
  | ["simd", "splat", shS] => return .splat (← parseSimdShapeStr shS)
  | ["simd", "extract", shS, iS] =>
    let some i := iS.toNat? | throw s!"invalid simd extract index '{iS}'"
    return .extract (← parseSimdShapeStr shS) i
  | ["simd", "insert", shS, iS] =>
    let some i := iS.toNat? | throw s!"invalid simd insert index '{iS}'"
    return .insert (← parseSimdShapeStr shS) i
  | ["simd", "hsum", shS] => return .hsum (← parseSimdShapeStr shS)
  | ["simd", "bitcast", aS, bS] => return .bitcast (← parseSimdShapeStr aS) (← parseSimdShapeStr bS)
  | ["simd", "permute", wS] => return .permute (← parseSimdWidthStr wS)
  | ["simd", "alignr", wS, iS] =>
    let some i := iS.toNat? | throw s!"invalid alignr imm '{iS}'"
    return .alignr (← parseSimdWidthStr wS) i
  | ["simd", "clmul", wS, iS] =>
    let some i := iS.toNat? | throw s!"invalid clmul imm '{iS}'"
    return .clmul (← parseSimdWidthStr wS) i
  | ["simd", "bitmask", shS] => return .bitmask (← parseSimdShapeStr shS)
  | ["simd", "widen", wS, lS, sS, hiS] =>
    let w ← parseSimdWidthStr wS; let l ← parseIntWidthStr lS
    let sg ← match sS with | "s" => pure true | "u" => pure false | _ => throw s!"bad sign '{sS}'"
    let hi ← match hiS with | "hi" => pure true | "lo" => pure false | _ => throw s!"bad hi '{hiS}'"
    return .widen w l sg hi
  | ["simd", "narrow", wS, lS, satS] =>
    let w ← parseSimdWidthStr wS; let l ← parseIntWidthStr lS
    let sat ← match satS with
      | "wrap" => pure none | "sat-s" => pure (some true) | "sat-u" => pure (some false)
      | _ => throw s!"bad narrow sat '{satS}'"
    return .narrow w l sat
  | ["simd", "dot4", wS, sbS] =>
    let w ← parseSimdWidthStr wS
    let sb ← match sbS with | "s" => pure true | "u" => pure false | _ => throw s!"bad dot4 '{sbS}'"
    return .dot4 w sb
  | ["simd", "select", wS] => return .select (← parseSimdWidthStr wS)
  | _ => throw s!"unknown simd op '{s}'"

private def parseTarget : PM CallTarget := do
  match ← peek with
  | "indirect" => let _ ← pop; expect "("; let r ← useVal; expect ")"; return .indirect r
  | "closure" => let _ ← pop; expect "("; let r ← useVal; expect ")"; return .closure r
  | t =>
    if t.startsWith "&" then return .direct (← useFunc)
    if t.startsWith "E." || (t.startsWith "E" && (t.drop 1).toString.toNat?.isSome) then
      return .extern (← useExtern)
    throw s!"expected call target, got '{t}'"

private def parseValPort : PM (VReg × ValTy PoolRef) := do
  let v ← bindVal; expect ":"; let ty ← parseValTy parsePoolRef; return (v, ty)

private def parseCapPort : PM (CapVar × CapTy PoolRef) := do
  let c ← bindCap; expect ":"; let ty ← parseCapTy parsePoolRef; return (c, ty)

private def parseGhostLine : PM GhostOp := do
  match ← peek with
  | "brand-new" =>
    let _ ← pop; let r ← bindBrand; expect "->"; let o ← bindCap; return .brandNew r o
  | "pool-new" =>
    let _ ← pop; let r ← bindPool; let m ← parsePoolMode; expect "->"; let o ← bindCap
    return .poolNew r o m
  | "static-cap" => let _ ← pop; expect "->"; return .staticCap (← bindCap)
  | "(" =>
    let inF ← parseParenList useCap
    let inP ← parseParenList useCap
    let one ← useVal
    expect "join-fields"; expect "["
    let tid ← useType; let cell ← useCell; let m ← parseMemPerm
    let pools ← if (← peek) == "[" then parseBrackList parsePoolRef else pure []
    expect "]"; expect "->"; let outC ← bindCap
    return .joinFields tid cell m inF inP one outC pools
  | t =>
    if t.startsWith "%" then
      let eqR ← useVal
      let inC ← useCap
      match ← pop with
      | "cast-pos-cap" => expect "->"; return .castPosCap eqR false inC (← bindCap)
      | "cast-pos-cap-sym" => expect "->"; return .castPosCap eqR true inC (← bindCap)
      | "promote-atomic" =>
        -- Wait: promote-atomic has two value args `%p %one @src [pool(@t)] promote-atomic -> @dst`
        throw "unexpected promote-atomic"
      | op =>
        -- Re-handle `%p %one @src [pool(@t)] promote/demote-atomic -> @dst`
        throw s!"unexpected ghost op '{op}'"
    else
      -- Starts with `@cap`
      let c1 ← useCap
      let nxt ← peek
      if nxt.startsWith "%" then
        let v1 ← useVal
        if (← peek).startsWith "%" then
          let v2 ← useVal
          match ← pop with
          | "mem-split" =>
            expect "->"; expect "("; let o1 ← bindCap; let o2 ← bindCap; expect ")"
            return .memSplit c1 o1 o2 v1 v2
          | "reclaim-split" =>
            expect "->"; expect "("; let o1 ← bindCap; let o2 ← bindCap; expect ")"
            return .reclaimSplit c1 o1 o2 v1 v2
          | op => throw s!"unexpected ghost op '{op}'"
        else
          match ← pop with
          | "split-fields" =>
            expect "->"
            let fs ← parseParenList bindCap
            let ps ← parseParenList bindCap
            return .splitFields c1 v1 fs ps
          | "split-uninit-variant" =>
            expect "["; let tid ← useType; let arm ← parseNat; expect "]"; expect "->"
            let outTag ← bindCap
            let fs ← parseParenList bindCap
            let ps ← parseParenList bindCap
            return .splitUninitVariant tid arm c1 v1 outTag fs ps
          | op => throw s!"unexpected ghost op '{op}'"
      else if nxt == "(" then
        let inF ← parseParenList useCap
        let inP ← parseParenList useCap
        let one ← useVal
        expect "join-variant"; expect "["
        let tid ← useType; let arm ← parseNat; let cell ← useCell; let m ← parseMemPerm
        let pools ← if (← peek) == "[" then parseBrackList parsePoolRef else pure []
        expect "]"; expect "->"; let outC ← bindCap
        return .joinVariant tid arm cell m c1 inF inP one outC pools
      else if nxt.startsWith "@" then
        let c2 ← useCap
        match ← pop with
        | "join-mem" => expect "->"; return .joinMem c1 c2 (← bindCap)
        | "join-cap" => expect "->"; return .joinCap c1 c2 (← bindCap)
        | "reclaim-uninit" => expect "->"; return .reclaimUninit c1 c2 (← bindCap)
        | "join-reclaim" => expect "->"; return .joinReclaim c1 c2 (← bindCap)
        | "redeem" => expect "->"; return .redeem c1 c2 (← bindCap)
        | op => throw s!"unexpected binary cap ghost '{op}'"
      else
        match ← pop with
        | "split-cap" =>
          expect "["; let s1 ← parseShareExpr; let s2 ← parseShareExpr; expect "]"
          expect "->"; expect "("; let o1 ← bindCap; let o2 ← bindCap; expect ")"
          return .splitCap c1 o1 o2 s1 s2
        | "dup-imm" =>
          expect "->"; expect "("; let o1 ← bindCap; let o2 ← bindCap; expect ")"
          return .dupImm c1 o1 o2
        | "drop-imm" => return .dropImm c1
        | "drop-tag" => expect "->"; return .dropTag c1 (← bindCap)
        | "pad-uninit" => expect "->"; return .padUninit c1 (← bindCap)
        | "uninit-pad" =>
          expect "["; let m ← parseMemPerm; expect "]"; expect "->"
          return .uninitPad c1 (← bindCap) m
        | "drop-mem" => expect "->"; return .dropMem c1 (← bindCap)
        | "empty-mem-share" => expect "->"; return .emptyMem true c1 (← bindCap)
        | "empty-mem-uninit" => expect "->"; return .emptyMem false c1 (← bindCap)
        | "drop-brand" => return .dropBrand c1
        | "pool-destroy" => expect "->"; return .poolDestroy c1 (← bindCap)
        | op => throw s!"unexpected unary cap ghost '{op}'"

-- Handle `# %p %one @src [pool(@t)] promote-atomic/demote-atomic` AND `# %eq @in cast-pos-cap`
private def parseGhostLineClean : PM GhostOp := do
  if (← peek).startsWith "%" && (← peekAt 1).startsWith "%" then
    let ptr ← useVal; let one ← useVal; let src ← useCap
    let tgt ← if ← eat "pool" then do expect "("; let t ← useCap; expect ")"; pure (some t) else pure none
    match ← pop with
    | "promote-atomic" => expect "->"; return .promoteAtomic ptr one src tgt (← bindCap)
    | "demote-atomic" => expect "->"; return .demoteAtomic ptr one src tgt (← bindCap)
    | op => throw s!"expected promote/demote-atomic, got '{op}'"
  parseGhostLine

private def parseOptPools : PM (List CapVar) := do
  if ← eat "pools" then parseParenList useCap else return []

private def parseOptPoolCap : PM (Option CapVar) := do
  if ← eat "pool" then do expect "("; let c ← useCap; expect ")"; return some c else return none

private def parseOptFeatCap : PM (Option CapVar) := do
  if ← eat "feat" then do expect "("; let c ← useCap; expect ")"; return some c else return none

private def parseOptPackBind : PM (Option (PackVar × Option CapVar)) := do
  if ← eat "pack" then
    expect "("
    let pv ← bindPackVar
    let cv ← if (← peek) != ")" then pure (some (← bindCap)) else pure none
    expect ")"
    return some (pv, cv)
  return none

private def parseOptPackVarBind : PM (Option PackVar) := do
  if ← eat "pack" then do expect "("; let pv ← bindPackVar; expect ")"; return some pv else return none

private def parseOptPackCapUse : PM (Option CapVar) := do
  if ← eat "pack" then do expect "("; let c ← useCap; expect ")"; return some c else return none

private def parseAluOpStr : String → Option AluOp
  | "add" => some .add | "sub" => some .sub | "mul" => some .mul
  | "umulhi" => some .umulhi | "smulhi" => some .smulhi
  | "and" => some .and | "or" => some .or | "xor" => some .xor
  | "shl" => some .shl | "shr" => some .shr | "sar" => some .sar
  | "rol" => some .rol | "ror" => some .ror
  | "eq" => some .eq | "lt" => some .lt | "le" => some .le
  | "slt" => some .slt | "sle" => some .sle
  | _ => none

private def parseUnOpStr (s : String) : Option UnOp :=
  match s.splitOn "." with
  | ["bnot", w] => (parseIntWidthStr w).toOption.map .bnot
  | ["trunc", w] => (parseIntWidthStr w).toOption.map .trunc
  | ["sext", w] => (parseIntWidthStr w).toOption.map .sext
  | ["clz", w] => (parseIntWidthStr w).toOption.map .clz
  | ["ctz", w] => (parseIntWidthStr w).toOption.map .ctz
  | ["bswap", w] => (parseIntWidthStr w).toOption.map .bswap
  | ["popcnt", w] => (parseIntWidthStr w).toOption.map .popcnt
  | _ => none

private def parseBranchArms (parseBody : PM Expr) (parseArmBind : Nat → PM Unit) : PM (List Expr) := do
  let mut arms : Array Expr := #[]
  let mut i := 0
  while ← eat "case" do
    let idx ← parseNat
    unless idx == i do throw s!"expected case {i}, got case {idx}"
    parseArmBind i
    expect "=>"
    arms := arms.push (← parseBody)
    i := i + 1
  expect "end-branch"
  return arms.toList

private partial def parseExpr : PM Expr := do
  match ← peek with
  | "#" =>
    let _ ← pop
    let g ← parseGhostLineClean
    return .step (.ghost g) (← parseExpr)
  | "trap" =>
    let _ ← pop; expect "#"; return .trap (← useCap)
  | "cpu-relax" =>
    let _ ← pop; expect "#"; let sc ← useCap
    return .step (.effect (.cpuRelax sc)) (← parseExpr)
  | "fence" =>
    let _ ← pop; expect "["; let k ← parseFenceKind; expect "]"; expect "#"; let sc ← useCap
    return .step (.effect (.fence k sc [] [])) (← parseExpr)
  | "push-stack" =>
    let _ ← pop; expect "["; let bytes ← parseNat; let al ← parseNat; expect "]"
    expect "->"; expect "("
    let cell ← bindCell; let lo ← bindPos; let hi ← bindPos; let sNext ← bindStack
    let dLen ← bindVal; let dPtr ← bindVal; let dAl ← bindVal
    expect ")"; expect "#"
    let inT ← useCap; expect "->"; expect "("
    let outT ← bindCap; let outF ← bindCap; let outM ← bindCap; expect ")"
    return .step (.mem (.pushStack bytes al cell lo hi sNext dLen dPtr dAl inT outT outF outM)) (← parseExpr)
  | "static-ptr" =>
    let _ ← pop; expect "["; let sid ← useStatic; expect "]"
    expect "->"; expect "("
    let lo ← bindPos; let hi ← bindPos; let dP ← bindVal; let dL ← bindVal; expect ")"
    return .step (.mem (.staticPtr dP dL lo hi sid)) (← parseExpr)
  | "mk-fn-ptr" =>
    let _ ← pop; expect "["; let fid ← useFunc; let sid ← useSig; expect "]"
    expect "->"; let dst ← bindVal
    return .step (.mem (.mkFnPtr dst fid sid)) (← parseExpr)
  | "br-has-feat" =>
    let _ ← pop; expect "["; let f ← parseIsaFeat; expect "]"
    let mut dstCap : CapVar := 0
    let mut arms : Array Expr := #[]
    let mut i := 0
    while ← eat "case" do
      let idx ← parseNat
      unless idx == i do throw s!"expected case {i}"
      if i == 0 then do expect "("; expect "|"; dstCap ← bindCap; expect ")"
      expect "=>"
      arms := arms.push (← parseExpr)
      i := i + 1
    expect "end-branch"
    return .branch (.brHasFeat f dstCap) arms.toList
  | "jp" =>
    let _ ← pop
    let j ← bindJoin
    let ex ← parseOptNomQuant "exists" true
    let pv ← parseParenList parseValPort
    let pc ← if ← eatSameLine "#" then parseParenList parseCapPort else pure []
    let joinBody ← parseExpr
    expect "in"
    let cont ← parseExpr
    expect "end-jp"
    return .jp j pv pc ex joinBody cont
  | "tag" =>
    -- `tag(%r) (%slots...) br-open-pack[P0 ($ps)] !pv [# @cap]`
    let _ ← pop; expect "("; let tagR ← useVal; expect ")"
    parseBrOpenPack (some tagR)
  | "(" =>
    -- Parenthesized leading value list: call, loop, jmp, cont-loop, tail-call, ret,
    -- mk-pack, open-pack, br-open-pack, br-spawn, fence-with-upgrades, or const-with-args
    let vs1 ← parseParenList useVal
    match ← peek with
    | "call" =>
      let _ ← pop
      let target ← parseTarget
      let σ ← parseCallSubst
      let fresh ← parseOptNomQuant "fresh" true
      expect "->"
      let outVals ← parseParenList bindVal
      let (caps, outCaps) ← if ← eatSameLine "#" then do
        let cs ← parseParenList useCap; expect "->"; let os ← parseParenList bindCap; pure (cs, os)
      else pure ([], [])
      return .call target vs1 caps outVals outCaps σ fresh (← parseExpr)
    | "loop" =>
      let _ ← pop
      let ex ← parseOptNomQuant "exists" true
      let initWits ← parseExistsWits
      let pv ← parseParenList parseValPort
      let (initCaps, pc) ← if ← eatSameLine "#" then do
        let cs ← parseParenList useCap; expect "->"; let ps ← parseParenList parseCapPort; pure (cs, ps)
      else pure ([], [])
      let body ← parseExpr
      expect "end-loop"
      return .loop vs1 initCaps initWits pv pc ex body
    | "jmp" =>
      let _ ← pop; let j ← useJoin; let wits ← parseExistsWits
      let cs ← if ← eatSameLine "#" then parseParenList useCap else pure []
      return .jmp j vs1 cs wits
    | "cont-loop" =>
      let _ ← pop; let wits ← parseExistsWits
      let cs ← if ← eatSameLine "#" then parseParenList useCap else pure []
      return .contLoop vs1 cs wits
    | "tail-call" =>
      let _ ← pop; let target ← parseTarget; let σ ← parseCallSubst; let wits ← parseExistsWits
      let cs ← if ← eatSameLine "#" then parseParenList useCap else pure []
      return .tailCall target vs1 cs σ wits
    | "ret" =>
      let _ ← pop; let wits ← parseExistsWits
      let cs ← if ← eatSameLine "#" then parseParenList useCap else pure []
      return .ret vs1 cs wits
    | "zero" | "mk-pack" =>
      let zArgs ← if ← eat "zero" then parseParenList useVal else pure []
      expect "mk-pack"; expect "["
      let pid ← usePackDecl; let arm ← parseNat
      let pools ← if (← peek) == "[" then parseBrackList parsePoolRef else pure []
      expect "]"
      let pv ← bindPackVar
      let wits ← parseExistsWits
      expect "->"
      let tagDst ← if ← eat "tag" then do expect "("; let t ← bindVal; expect ")"; pure (some t) else pure none
      let slotDsts ← parseParenList bindVal
      let (capArgs, capDst) ← if ← eatSameLine "#" then do
        let ca ← parseParenList useCap
        let cd ← if ← eat "->" then pure (some (← bindCap)) else pure none
        pure (ca, cd)
      else pure ([], none)
      return .step (.mem (.mkPack pid pools arm pv wits tagDst slotDsts capDst vs1 zArgs capArgs)) (← parseExpr)
    | "open-pack" =>
      let _ ← pop; expect "["
      let pid ← usePackDecl
      let pools ← if (← peek) == "[" then parseBrackList parsePoolRef else pure []
      expect "]"
      let pv ← usePackVar
      let binders ← parseOptNomQuant "exists" true
      expect "->"
      let valDsts ← parseParenList bindVal
      let zeroDsts ← if ← eat "zero" then parseParenList bindVal else pure []
      let (capSrc, capDsts) ← if ← eatSameLine "#" then do
        let cs ← if (← peek) != "->" then pure (some (← useCap)) else pure none
        expect "->"
        let cd ← parseParenList bindCap
        pure (cs, cd)
      else pure (none, [])
      return .step (.mem (.openPack pid pools pv binders vs1 capSrc valDsts zeroDsts capDsts)) (← parseExpr)
    | "br-open-pack" =>
      parseBrOpenPackAfterSlots none vs1
    | "br-spawn" =>
      let _ ← pop; expect "["; let fn ← useFunc; expect "]"
      let σ ← parseCallSubst
      expect "#"
      let argCs ← parseParenList useCap
      let syncC ← useCap
      let mut hVar : HandleVar := 0; let mut dstId : VReg := 0; let mut handle : CapVar := 0
      let mut arms : Array Expr := #[]
      let mut i := 0
      while ← eat "case" do
        let idx ← parseNat
        unless idx == i do throw s!"expected case {i}"
        if i == 0 then
          expect "("; hVar ← bindHandle; dstId ← bindVal; expect "|"; handle ← bindCap; expect ")"
        expect "=>"
        arms := arms.push (← parseExpr)
        i := i + 1
      expect "end-branch"
      return .branch (.brSpawn fn vs1 argCs syncC hVar dstId handle σ) arms.toList
    | "fence" =>
      let _ ← pop; expect "["; let k ← parseFenceKind; expect "]"; expect "->"
      let dsts ← parseParenList bindVal
      expect "#"; let sc ← useCap
      return .step (.effect (.fence k sc vs1 dsts)) (← parseExpr)
    | tok =>
      if tok.startsWith "const." then
        let _ ← pop
        let w ← match parseIntWidthStr (tok.drop 6).toString with | .ok w => pure w | .error e => throw e
        let v ← parseUInt64; expect "->"; let d ← bindVal
        return .step (.pure (.const w v) vs1 d) (← parseExpr)
      throw s!"unexpected token '{tok}' after value tuple"
  | tok =>
    if tok.startsWith "const." then
      let _ ← pop
      let w ← match parseIntWidthStr (tok.drop 6).toString with | .ok w => pure w | .error e => throw e
      let v ← parseUInt64; expect "->"; let d ← bindVal
      return .step (.pure (.const w v) [] d) (← parseExpr)
    -- Otherwise collect leading `%val` operands
    let mut vs : Array VReg := #[]
    while (← peek).startsWith "%" do
      vs := vs.push (← useVal)
    let args := vs.toList
    if (← peek) == "(" then
      -- Leading `%ptr %one (%vals...) store|put|atomic-store` or `%ptr %one (%exp...) (%des...) atomic-cas`
      let [ptr, one] := args | throw s!"expected 2 pointer args before value tuple, got {args.length}"
      let tup1 ← parseParenList useVal
      if (← peek) == "(" then
        let tup2 ← parseParenList useVal
        expect "atomic-cas"; expect "["
        let ty ← parseAtomicTy parsePoolRef
        let weak ← match ← pop with | "weak" => pure true | "strong" => pure false | t => throw s!"bad weak/strong '{t}'"
        let succ ← parseSyncOrder; let fail ← parseSyncOrder; let sc ← parseSyncScope
        expect "]"; expect "->"
        let dstOld ← parseParenList bindVal; let dstOk ← bindVal
        expect "#"
        let cap ← useCap; let syncC ← useCap
        let tgt ← parseOptPoolCap; let feat ← parseOptFeatCap; let outPk ← parseOptPackVarBind
        return .step (.effect (.atomicCas ty weak succ fail sc ptr one tup1 tup2 dstOld dstOk cap syncC tgt feat outPk)) (← parseExpr)
      match ← pop with
      | "store" =>
        expect "#"; let cap ← useCap; let tps ← parseOptPools; let feat ← parseOptFeatCap
        return .step (.mem (.store ptr one cap tps feat tup1)) (← parseExpr)
      | "put" =>
        expect "#"; let inC ← useCap; expect "->"; let outC ← bindCap
        let tps ← parseOptPools; let feat ← parseOptFeatCap; let inPk ← parseOptPackCapUse
        return .step (.mem (.put ptr one inC outC tps feat tup1 inPk)) (← parseExpr)
      | "atomic-store" =>
        expect "["; let ty ← parseAtomicTy parsePoolRef; let ord ← parseSyncOrder; let sc ← parseSyncScope; expect "]"
        expect "#"; let cap ← useCap; let syncC ← useCap
        let tgt ← parseOptPoolCap; let feat ← parseOptFeatCap
        return .step (.effect (.atomicStore ty ord sc ptr one tup1 cap syncC tgt feat)) (← parseExpr)
      | op => throw s!"unexpected op '{op}' after value tuple"
    -- Now dispatch on the operator token
    let op ← pop
    -- Pure ops
    if op == "to-word" then
      expect "->"; return .step (.pure .toWord args (← bindVal)) (← parseExpr)
    if op == "ptr-addr" then
      expect "->"; return .step (.pure .ptrAddr args (← bindVal)) (← parseExpr)
    if op == "ptr-eq" then
      expect "->"; return .step (.pure .ptrEq args (← bindVal)) (← parseExpr)
    if op == "udiv-nz" then
      expect "->"; return .step (.pure (.divNz false false) args (← bindVal)) (← parseExpr)
    if op == "urem-nz" then
      expect "->"; return .step (.pure (.divNz true false) args (← bindVal)) (← parseExpr)
    if op == "sdiv-nz" then
      expect "->"; return .step (.pure (.divNz false true) args (← bindVal)) (← parseExpr)
    if op == "srem-nz" then
      expect "->"; return .step (.pure (.divNz true true) args (← bindVal)) (← parseExpr)
    if op.startsWith "select." then
      let w ← match parseIntWidthStr (op.drop 7).toString with | .ok w => pure w | .error e => throw e
      expect "->"; return .step (.pure (.select w) args (← bindVal)) (← parseExpr)
    if op.startsWith "simd." then
      let sop ← match parseSimdOpStr op with | .ok s => pure s | .error e => throw e
      expect "->"; let dst ← bindVal
      let fcs ← if ← eatSameLine "#" then do
        let mut arr : Array CapVar := #[]
        while (← peek).startsWith "@" do arr := arr.push (← useCap)
        pure arr.toList
      else pure []
      return .step (.pure (.simd sop fcs) args dst) (← parseExpr)
    if let some aop := parseAluOpStr op then
      expect "->"; return .step (.pure (.alu aop) args (← bindVal)) (← parseExpr)
    if let some uop := parseUnOpStr op then
      expect "->"; return .step (.pure (.unop uop) args (← bindVal)) (← parseExpr)
    -- Value-producing ghosts
    if op == "cast-pos-val" || op == "cast-pos-val-sym" then
      let [eqR, src] := args | throw "cast-pos-val expects 2 args"
      expect "->"; return .step (.ghost (.castPosVal (← bindVal) eqR src (op == "cast-pos-val-sym"))) (← parseExpr)
    if op == "align-weaken" then
      let [src] := args | throw "align-weaken expects 1 arg"
      expect "["; let a ← parseNat; expect "]"; expect "->"
      return .step (.ghost (.alignWeaken (← bindVal) src a)) (← parseExpr)
    if op == "align-step" then
      let [alR, lenR] := args | throw "align-step expects 2 args"
      expect "->"; return .step (.ghost (.alignStep (← bindVal) alR lenR)) (← parseExpr)
    if op == "cast-mem" then
      let [ptr, alR, lenR] := args | throw "cast-mem expects 3 args"
      expect "["; let ty ← parseElemTy parsePoolRef; expect "]"; expect "->"
      let dstPtr ← bindVal; expect "#"; let inC ← useCap; expect "->"; let outC ← bindCap
      return .step (.ghost (.castMem ty dstPtr ptr alR lenR inC outC)) (← parseExpr)
    if op == "uncast-mem" then
      let [ptr] := args | throw "uncast-mem expects 1 arg"
      expect "->"; let dstPtr ← bindVal
      let caps ← if ← eatSameLine "#" then do let i ← useCap; expect "->"; let o ← bindCap; pure (some (i, o)) else pure none
      return .step (.ghost (.uncastMem dstPtr ptr caps)) (← parseExpr)
    if op == "deposit" then
      let [ptr] := args | throw "deposit expects 1 arg"
      expect "->"; let dstPtr ← bindVal; expect "#"
      let poolC ← useCap; let memC ← useCap; expect "->"; let outRec ← bindCap
      return .step (.ghost (.deposit dstPtr poolC ptr memC outRec)) (← parseExpr)
    -- Mem ops
    if op == "load" then
      let [ptr, one] := args | throw "load expects 2 args"
      expect "->"; let dsts ← parseParenList bindVal; expect "#"
      let cap ← useCap; let tps ← parseOptPools; let feat ← parseOptFeatCap; let outPk ← parseOptPackBind
      return .step (.mem (.load ptr one cap tps feat dsts outPk)) (← parseExpr)
    if op == "take" then
      let [ptr, one] := args | throw "take expects 2 args"
      expect "->"; let dsts ← parseParenList bindVal; expect "#"
      let inC ← useCap; expect "->"; let outC ← bindCap
      let tps ← parseOptPools; let feat ← parseOptFeatCap; let outPk ← parseOptPackBind
      return .step (.mem (.take ptr one inC outC tps feat dsts outPk)) (← parseExpr)
    if op == "put-tag" then
      let [ptr, one] := args | throw "put-tag expects 2 args"
      expect "["; let tid ← useType; let arm ← parseNat; expect "]"; expect "#"
      let inT ← useCap; expect "->"; let outT ← bindCap
      return .step (.mem (.putTag tid arm ptr one inT outT)) (← parseExpr)
    if op == "split-cut" then
      let [cutR, lenR] := args | throw "split-cut expects 2 args"
      expect "->"; expect "("; let mid ← bindPos; let d1 ← bindVal; let d2 ← bindVal; expect ")"
      return .step (.mem (.splitCut d1 d2 mid cutR lenR)) (← parseExpr)
    if op == "split-idx-pos" then
      let [idxR, lenR] := args | throw "split-idx-pos expects 2 args"
      expect "->"; expect "("
      let i0 ← bindPos; let i1 ← bindPos; let d1 ← bindVal; let d2 ← bindVal; let d3 ← bindVal
      expect ")"
      return .step (.mem (.splitIdxPos d1 d2 d3 i0 i1 idxR lenR)) (← parseExpr)
    if op == "len-join" then
      let [l1, l2] := args | throw "len-join expects 2 args"
      expect "->"; return .step (.mem (.lenJoin (← bindVal) l1 l2)) (← parseExpr)
    if op == "len-bytes" then
      let [l] := args | throw "len-bytes expects 1 arg"
      expect "["; let st ← parseNat; expect "]"; expect "->"
      return .step (.mem (.lenBytes (← bindVal) st l)) (← parseExpr)
    if op == "one-len" then
      let [o] := args | throw "one-len expects 1 arg"
      expect "->"; return .step (.mem (.oneLen (← bindVal) o)) (← parseExpr)
    if op == "zero-len" then
      let [a] := args | throw "zero-len expects 1 arg"
      expect "["; let st ← parseNat
      let hi ← match ← pop with | "hi" => pure true | "lo" => pure false | t => throw s!"expected hi/lo, got '{t}'"
      expect "]"; expect "->"
      return .step (.mem (.zeroLen (← bindVal) st a hi)) (← parseExpr)
    if op == "ptr-split" then
      let [p, l1, l2] := args | throw "ptr-split expects 3 args"
      expect "["; let st ← parseNat; expect "]"; expect "->"; expect "("
      let d1 ← bindVal; let d2 ← bindVal; expect ")"
      return .step (.mem (.ptrSplit d1 d2 st p l1 l2)) (← parseExpr)
    if op == "ptr-join" then
      let [p1, p2] := args | throw "ptr-join expects 2 args"
      expect "->"; return .step (.mem (.ptrJoin (← bindVal) p1 p2)) (← parseExpr)
    if op == "ptr-field" then
      let [p, one] := args | throw "ptr-field expects 2 args"
      expect "["; let tid ← useType; let arm ← parseNat; let fld ← parseNat; expect "]"
      expect "->"; expect "("; let dP ← bindVal; let dO ← bindVal; expect ")"
      return .step (.mem (.ptrField dP dO tid arm fld p one)) (← parseExpr)
    if op == "pop-stack" then
      let [ptr] := args | throw "pop-stack expects 1 arg"
      expect "#"; let inT ← useCap; let inF ← useCap; let inM ← useCap; expect "->"; let outT ← bindCap
      return .step (.mem (.popStack ptr inT inF inM outT)) (← parseExpr)
    if op == "free-cell" then
      let [ptr] := args | throw "free-cell expects 1 arg"
      expect "#"; let bC ← useCap; let mC ← useCap
      return .step (.mem (.freeCell ptr bC mC)) (← parseExpr)
    if op == "mk-closure" then
      let [p, one] := args | throw "mk-closure expects 2 args"
      expect "["; let sid ← useSig; let env ← parseNat
      let mut extra : Array (PoolRef × Nat) := #[]
      while (← peek) != "]" do
        let pr ← parsePoolRef; expect ":"; let idx ← parseNat; extra := extra.push (pr, idx)
      expect "]"; expect "->"; let dst ← bindVal; expect "#"; let poolC ← useCap
      return .step (.mem (.mkClosure dst sid env p one poolC extra.toList)) (← parseExpr)
    -- Effects & control
    if op == "io-emit" then
      let [v] := args | throw "io-emit expects 1 arg"
      expect "#"; return .step (.effect (.ioEmit v (← useCap))) (← parseExpr)
    if op.startsWith "mmio-load." then
      let [a] := args | throw "mmio-load expects 1 arg"
      let w ← match parseIntWidthStr (op.drop 10).toString with | .ok w => pure w | .error e => throw e
      expect "->"; let dst ← bindVal; expect "#"
      return .step (.effect (.mmioLoad dst w a (← useCap))) (← parseExpr)
    if op.startsWith "mmio-store." then
      let [a, v] := args | throw "mmio-store expects 2 args"
      let w ← match parseIntWidthStr (op.drop 11).toString with | .ok w => pure w | .error e => throw e
      expect "#"; return .step (.effect (.mmioStore w a v (← useCap))) (← parseExpr)
    if op == "atomic-load" then
      let [p, one] := args | throw "atomic-load expects 2 args"
      expect "["; let ty ← parseAtomicTy parsePoolRef; let ord ← parseSyncOrder; let sc ← parseSyncScope; expect "]"
      expect "->"; let dsts ← parseParenList bindVal; expect "#"
      let cap ← useCap; let syncC ← useCap
      let tgt ← parseOptPoolCap; let feat ← parseOptFeatCap; let outPk ← parseOptPackVarBind
      return .step (.effect (.atomicLoad ty ord sc p one cap syncC tgt feat dsts outPk)) (← parseExpr)
    if op == "atomic-rmw" then
      let [p, one, v] := args | throw "atomic-rmw expects 3 args"
      expect "["; let rmw ← parseAtomicRmw; let w ← parseIntWidth; let ord ← parseSyncOrder; let sc ← parseSyncScope; expect "]"
      let dstOld ← if ← eat "->" then pure (some (← bindVal)) else pure none
      expect "#"; let cap ← useCap; let syncC ← useCap
      return .step (.effect (.atomicRmw rmw w ord sc p one v dstOld cap syncC)) (← parseExpr)
    if op == "atomic-wait-eq" then
      let [p, one, e] := args | throw "atomic-wait-eq expects 3 args"
      expect "["; let w ← parseIntWidth; expect "]"; expect "#"; let cap ← useCap; let syncC ← useCap
      return .step (.effect (.atomicWaitEq w p one e cap syncC)) (← parseExpr)
    if op == "thread-join" then
      let [tid] := args | throw "thread-join expects 1 arg"
      let fresh ← parseOptNomQuant "fresh" true
      expect "->"; let outVals ← parseParenList bindVal; expect "#"
      let handle ← useCap; expect "->"; let outCaps ← parseParenList bindCap
      return .threadJoin tid handle outVals outCaps fresh (← parseExpr)
    if op == "exit" then
      let [code] := args | throw "exit expects 1 arg"
      expect "#"; return .exit code (← useCap)
    -- Branches!
    if op == "br-switch" then
      let [scrut] := args | throw "br-switch expects 1 arg"
      expect "["; let n ← parseNat; expect "]"
      let arms ← parseBranchArms parseExpr (fun _ => pure ())
      return .branch (.brSwitch scrut n) arms
    if op == "br-nz" then
      let [src] := args | throw "br-nz expects 1 arg"
      let mut dst : VReg := 0
      let mut arms : Array Expr := #[]
      let mut i := 0
      while ← eat "case" do
        let idx ← parseNat; unless idx == i do throw s!"expected case {i}"
        if i == 0 then do expect "("; dst ← bindVal; expect ")"
        expect "=>"; arms := arms.push (← parseExpr); i := i + 1
      expect "end-branch"
      return .branch (.brNz src dst) arms.toList
    if op == "br-lt" || op == "br-le" then
      let [v, l] := args | throw s!"{op} expects 2 args"
      let mut dst : VReg := 0
      let mut arms : Array Expr := #[]
      let mut i := 0
      while ← eat "case" do
        let idx ← parseNat; unless idx == i do throw s!"expected case {i}"
        if i == 0 then do expect "("; dst ← bindVal; expect ")"
        expect "=>"; arms := arms.push (← parseExpr); i := i + 1
      expect "end-branch"
      return .branch (if op == "br-lt" then .brLt v l dst else .brLe v l dst) arms.toList
    if op == "br-uncons-len" then
      let [l] := args | throw "br-uncons-len expects 1 arg"
      let mut mid : PosVar := 0; let mut dEq : VReg := 0; let mut dOne : VReg := 0; let mut dTail : VReg := 0
      let mut arms : Array Expr := #[]
      let mut i := 0
      while ← eat "case" do
        let idx ← parseNat; unless idx == i do throw s!"expected case {i}"
        if i == 0 then do expect "("; dEq ← bindVal; expect ")"
        else if i == 1 then do expect "("; mid ← bindPos; dOne ← bindVal; dTail ← bindVal; expect ")"
        expect "=>"; arms := arms.push (← parseExpr); i := i + 1
      expect "end-branch"
      return .branch (.brUnconsLen l mid dEq dOne dTail) arms.toList
    if op == "br-take-bytes" then
      let [l] := args | throw "br-take-bytes expects 1 arg"
      expect "["; let k ← parseNat; expect "]"
      let mut mid : PosVar := 0; let mut dOne : VReg := 0; let mut dTail : VReg := 0
      let mut arms : Array Expr := #[]
      let mut i := 0
      while ← eat "case" do
        let idx ← parseNat; unless idx == i do throw s!"expected case {i}"
        if i == 0 then do expect "("; mid ← bindPos; dOne ← bindVal; dTail ← bindVal; expect ")"
        expect "=>"; arms := arms.push (← parseExpr); i := i + 1
      expect "end-branch"
      return .branch (.brTakeBytes l k mid dOne dTail) arms.toList
    if op == "br-lt-idx" then
      let [v1, v2, l] := args | throw "br-lt-idx expects 3 args"
      let mut p0 : PosVar := 0; let mut p1 : PosVar := 0
      let mut r1 : VReg := 0; let mut r2 : VReg := 0; let mut r3 : VReg := 0; let mut r4 : VReg := 0
      let mut arms : Array Expr := #[]
      let mut i := 0
      while ← eat "case" do
        let idx ← parseNat; unless idx == i do throw s!"expected case {i}"
        if i == 0 then
          expect "("; p0 ← bindPos; p1 ← bindPos
          r1 ← bindVal; r2 ← bindVal; r3 ← bindVal; r4 ← bindVal; expect ")"
        expect "=>"; arms := arms.push (← parseExpr); i := i + 1
      expect "end-branch"
      return .branch (.brLtIdx v1 v2 l p0 p1 r1 r2 r3 r4) arms.toList
    if op == "br-adj" then
      let [p1, l1, p2] := args | throw "br-adj expects 3 args"
      let mut dEq : VReg := 0
      let mut arms : Array Expr := #[]
      let mut i := 0
      while ← eat "case" do
        let idx ← parseNat; unless idx == i do throw s!"expected case {i}"
        if i == 0 then do expect "("; dEq ← bindVal; expect ")"
        expect "=>"; arms := arms.push (← parseExpr); i := i + 1
      expect "end-branch"
      return .branch (.brAdj p1 l1 p2 dEq) arms.toList
    if op == "br-aligned" then
      let [p] := args | throw "br-aligned expects 1 arg"
      expect "["; let a ← parseNat; expect "]"
      let mut d : VReg := 0
      let mut arms : Array Expr := #[]
      let mut i := 0
      while ← eat "case" do
        let idx ← parseNat; unless idx == i do throw s!"expected case {i}"
        if i == 0 then do expect "("; d ← bindVal; expect ")"
        expect "=>"; arms := arms.push (← parseExpr); i := i + 1
      expect "end-branch"
      return .branch (.brAligned p a d) arms.toList
    if op == "br-div-len" then
      let [l] := args | throw "br-div-len expects 1 arg"
      expect "["; let st ← parseNat; expect "]"
      let mut d : VReg := 0
      let mut arms : Array Expr := #[]
      let mut i := 0
      while ← eat "case" do
        let idx ← parseNat; unless idx == i do throw s!"expected case {i}"
        if i == 0 then do expect "("; d ← bindVal; expect ")"
        expect "=>"; arms := arms.push (← parseExpr); i := i + 1
      expect "end-branch"
      return .branch (.brDivLen l st d) arms.toList
    if op == "br-pool-cast-pod" then
      let [p, l] := args | throw "br-pool-cast-pod expects 2 args"
      expect "["; let ty ← parseElemTy parsePoolRef; expect "]"
      let mut dP : VReg := 0; let mut dL : VReg := 0
      let mut arms : Array Expr := #[]
      let mut i := 0
      while ← eat "case" do
        let idx ← parseNat; unless idx == i do throw s!"expected case {i}"
        if i == 0 then do expect "("; dP ← bindVal; dL ← bindVal; expect ")"
        expect "=>"; arms := arms.push (← parseExpr); i := i + 1
      expect "end-branch"
      return .branch (.brPoolCastPod ty p l dP dL) arms.toList
    if op == "br-alloc-cell" then
      let [b, al] := args | throw "br-alloc-cell expects 2 args"
      expect "["; let minA ← parseNat; expect "]"
      let mut cell : CellVar := 0; let mut lo : PosVar := 0; let mut hi : PosVar := 0
      let mut dL : VReg := 0; let mut dP : VReg := 0; let mut dA : VReg := 0
      let mut mC : CapVar := 0; let mut bC : CapVar := 0
      let mut arms : Array Expr := #[]
      let mut i := 0
      while ← eat "case" do
        let idx ← parseNat; unless idx == i do throw s!"expected case {i}"
        if i == 0 then
          expect "("; cell ← bindCell; lo ← bindPos; hi ← bindPos
          dL ← bindVal; dP ← bindVal; dA ← bindVal
          expect "|"; mC ← bindCap; bC ← bindCap; expect ")"
        expect "=>"; arms := arms.push (← parseExpr); i := i + 1
      expect "end-branch"
      return .branch (.brAllocCell b al minA cell lo hi dL dP dA mC bC) arms.toList
    if op == "br-match.cell" then
      let [p, one] := args | throw "br-match.cell expects 2 args"
      expect "["; let tid ← useType; expect "]"; expect "#"; let cap ← useCap
      let mut specs : Array MatchArmSpec := #[]
      let mut arms : Array Expr := #[]
      let mut i := 0
      while ← eat "case" do
        let idx ← parseNat; unless idx == i do throw s!"expected case {i}"
        expect "("; expect "|"; let tC ← bindCap
        let fs ← parseParenList bindCap; let ps ← parseParenList bindCap; expect ")"
        specs := specs.push ⟨tC, fs, ps⟩
        expect "=>"; arms := arms.push (← parseExpr); i := i + 1
      expect "end-branch"
      return .branch (.brMatch tid p one cap (.cell specs.toList)) arms.toList
    if op == "br-match.pool" then
      let [p, one] := args | throw "br-match.pool expects 2 args"
      expect "["; let tid ← useType; expect "]"; expect "#"; let cap ← useCap
      let mut specs : Array (List (VReg × VReg)) := #[]
      let mut arms : Array Expr := #[]
      let mut i := 0
      while ← eat "case" do
        let idx ← parseNat; unless idx == i do throw s!"expected case {i}"
        let pairs ← parseParenList (do let dp ← bindVal; expect ":"; let d1 ← bindVal; pure (dp, d1))
        specs := specs.push pairs
        expect "=>"; arms := arms.push (← parseExpr); i := i + 1
      expect "end-branch"
      return .branch (.brMatch tid p one cap (.pool specs.toList)) arms.toList
    throw s!"unexpected instruction/operator '{op}'"

where
  parseBrOpenPack (tagR : Option VReg) : PM Expr := do
    let slots ← parseParenList useVal
    parseBrOpenPackAfterSlots tagR slots

  parseBrOpenPackAfterSlots (tagR : Option VReg) (slots : List VReg) : PM Expr := do
    expect "br-open-pack"; expect "["
    let pid ← usePackDecl
    let pools ← if (← peek) == "[" then parseBrackList parsePoolRef else pure []
    expect "]"
    let pv ← usePackVar
    let capSrc ← if ← eatSameLine "#" then pure (some (← useCap)) else pure none
    let mut specs : Array OpenPackArmSpec := #[]
    let mut arms : Array Expr := #[]
    let mut i := 0
    while ← eat "case" do
      let idx ← parseNat; unless idx == i do throw s!"expected case {i}"
      expect "("
      let binders ← parseNomQuant true
      let vs ← parseParenList bindVal
      let zs ← parseParenList bindVal
      expect "|"
      let cs ← parseParenList bindCap
      expect ")"
      specs := specs.push ⟨binders, vs, zs, cs⟩
      expect "=>"
      arms := arms.push (← parseExpr)
      i := i + 1
    expect "end-branch"
    return .branch (.brOpenPack pid pools pv tagR slots capSrc specs.toList) arms.toList

private def parseSchemaEntry (bindTop : Bool) : PM (TypeId × ContainerLayout) := do
  expect "type"
  let tid ← if bindTop then bindTopType else do
    let t ← pop
    let (num?, name) ← match stripSigil "T." t with | .ok r => pure r | .error e => throw e
    let ex? ← if ← eat "=" then pure (some (← parseNat)) else pure none
    match ex?, num? with
    | some n, _ => pure n | none, some n => pure n
    | none, none =>
      let some n := (← get).top.types.lookup name | throw s!"unknown iface type '{t}'"
      pure n
  expect "size"; let bs ← parseNat
  expect "align"; let al ← parseNat
  expect "disc"; let disc ← parseDiscSpec
  expect "pools"; let pa ← parseNat
  let mut arms : Array ArmLayout := #[]
  while ← eat "arm" do
    expect "fields"
    let fs ← parseParenList (do let off ← parseNat; expect ":"; let ty ← parseElemTy parseDeclPool; pure ⟨off, ty⟩)
    expect "pads"
    let ps ← parseParenList (do let o ← parseNat; expect "+"; let l ← parseNat; pure (o, l))
    arms := arms.push ⟨fs, ps⟩
  expect "end-type"
  return (tid, ⟨bs, al, disc, arms.toList, pa⟩)

private def parsePackEntry (bindTop : Bool) : PM (PackId × PackDecl) := do
  expect "pack"
  let pid ← if bindTop then bindTopPack else do
    let t ← pop
    let (num?, name) ← match stripSigil "P." t with | .ok r => pure r | .error e => throw e
    let ex? ← if ← eat "=" then pure (some (← parseNat)) else pure none
    match ex?, num? with
    | some n, _ => pure n | none, some n => pure n
    | none, none =>
      let some n := (← get).top.packs.lookup name | throw s!"unknown iface pack '{t}'"
      pure n
  expect "pools"; let pa ← parseNat
  expect "slots"; let sc ← parseNat
  expect "disc"; let disc ← parsePackDisc
  let isSend ← match ← pop with | "send" => pure true | "nosend" => pure false | t => throw s!"expected send/nosend, got '{t}'"
  let isSync ← match ← pop with | "sync" => pure true | "nosync" => pure false | t => throw s!"expected sync/nosync, got '{t}'"
  let mut arms : Array PackArm := #[]
  while ← eat "arm" do
    let saved ← get
    set { saved with loc := {} }
    let ex ← parseOptNomQuant "exists" false
    let vs ← parseParenList (parseValTy parsePackPool)
    let zs ← if ← eat "zero" then parseParenList (parseValTy parsePackPool) else pure []
    let cs ← if ← eatSameLine "#" then parseParenList (parseCapTy parsePackPool) else pure []
    modify fun s => { s with loc := saved.loc }
    arms := arms.push ⟨ex, vs, zs, cs⟩
  expect "end-pack"
  return (pid, ⟨pa, disc, sc, arms.toList, isSend, isSync⟩)

private def parseStatic : PM StaticDecl := do
  expect "static"
  let id ← bindTopStatic
  expect "align"; let al ← parseNat
  expect "ty"; let ty ← parseElemTy parseDeclPool
  expect "bytes"; let bs ← parseHexBytes
  let relocs ← if ← eat "relocs" then
    parseParenList (do
      match ← pop with
      | "fn-ptr" => expect "("; let off ← parseNat; let fid ← useFunc; expect ")"; pure (.fnPtr off fid)
      | "static-ptr" => expect "("; let off ← parseNat; let sid ← useStatic; let bo ← parseNat; expect ")"; pure (.staticPtr off sid bo)
      | t => throw s!"unexpected reloc '{t}'")
  else pure []
  return ⟨id, al, ty, bs, relocs⟩

private def parseExtern : PM ExternDecl := do
  expect "extern"
  let id ← bindTopExtern
  let cc ← parseCallConv
  let name ← parseHexString
  expect "stack"; let sb ← parseNat
  let sig ← parseFuncSig
  return ⟨id, cc, name, sig, sb⟩

private def parseFunc : PM Func := do
  expect "fn"
  let cc ← parseCallConv
  let id ← bindTopFunc
  modify fun s => { s with loc := {} }
  let q ← parseFuncQuant true
  let pv ← parseParenList parseValPort
  expect "->"
  let rv ← parseParenList (parseValTy parsePoolRef)
  let counts? ← if ← eat "counts" then do
    expect "("; let nv ← parseNat; let nc ← parseNat; let np ← parseNat; expect ")"
    pure (some (nv, nc, np))
  else pure none
  let (pc, rc) ← if ← eatSameLine "#" then do
    let a ← parseParenList parseCapPort
    expect "->"
    let b ← parseParenList (parseCapTy parsePoolRef)
    pure (a, b)
  else pure ([], [])
  -- Reserve implicit `stackTop 0 0` slot right after `paramCaps`.
  modify fun s => { s with loc := { s.loc with caps := { s.loc.caps with next := max s.loc.caps.next (pc.length + 1) } } }
  let body ← parseExpr
  expect "end-fn"
  let s ← get
  let (nv, nc, np) := counts?.getD (s.loc.vals.next, s.loc.caps.next, s.loc.packs.next)
  return ⟨id, cc, q, pv, pc, rv, rc, body, nv, nc, np⟩

private def parseIface : PM ModuleIface := do
  expect "iface"
  let mut exports : Array (String × FuncId × CallConv × FuncSig) := #[]
  let mut imports : Array (String × Nat × CallConv × FuncSig) := #[]
  let mut schema : Array (TypeId × ContainerLayout) := #[]
  let mut packs : Array (PackId × PackDecl) := #[]
  let mut sigs : Array (SigId × FuncSig) := #[]
  let mut nextT := 0; let mut nextP := 0; let mut nextS := 0
  while (← peek) != "end-iface" do
    match ← peek with
    | "export" =>
      let _ ← pop; let nm ← parseHexString; let fid ← useFunc; let cc ← parseCallConv; let sg ← parseFuncSig
      exports := exports.push (nm, fid, cc, sg)
    | "import" =>
      let _ ← pop; let nm ← parseHexString; let eid ← parseNat; let cc ← parseCallConv; let sg ← parseFuncSig
      imports := imports.push (nm, eid, cc, sg)
    | "type" =>
      let (tid, cl) ← parseSchemaEntry false
      nextT := max nextT (tid + 1)
      schema := schema.push (tid, cl)
    | "pack" =>
      let (pid, pd) ← parsePackEntry false
      nextP := max nextP (pid + 1)
      packs := packs.push (pid, pd)
    | "sig" =>
      let _ ← pop
      let t ← pop
      let (num?, name) ← match stripSigil "S." t with | .ok r => pure r | .error e => throw e
      let ex? ← if ← eat "=" then pure (some (← parseNat)) else pure none
      let sid ← match ex?, num? with
        | some n, _ => pure n | none, some n => pure n
        | none, none =>
          match (← get).top.sigs.lookup name with
          | some n => pure n | none => pure nextS
      nextS := max nextS (sid + 1)
      let sg ← parseFuncSig
      sigs := sigs.push (sid, sg)
    | t => throw s!"unexpected token '{t}' in iface"
  expect "end-iface"
  return ⟨exports.toList, imports.toList, schema.toList, packs.toList, sigs.toList⟩

/-- Pre-scan top-level declarations so forward references (`main &entry`, mutual recursion,
type/pack cross-references) resolve before parsing bodies. -/
private def prescanTop (toks : Array Tok) : Except String TopState := do
  let mut top : TopState := {}
  let mut i := 0
  let mut depth : Nat := 0
  let n := toks.size
  let register (ns : NsState) (sigil : String) (pos : Nat) : Except String (NsState × Nat) := do
    if pos >= n then throw "unexpected EOF in top-level decl"
    let tok := toks[pos]!.text
    let (num?, name) ← stripSigil sigil tok
    let (explicit?, nextPos) ←
      if pos + 2 < n && toks[pos + 1]!.text == "=" then
        let some k := toks[pos + 2]!.text.toNat? | throw s!"expected id after '=', got '{toks[pos + 2]!.text}'"
        pure (some k, pos + 3)
      else pure (none, pos + 1)
    let id := match explicit?, num? with
      | some k, _ => k | none, some k => k | none, none => ns.next
    let ns' := match num? with
      | some _ => { ns with next := max ns.next (id + 1) }
      | none => ns.bind name id
    return (ns', nextPos)
  while i < n do
    let t := toks[i]!.text
    -- Declaration keywords also occur in flags (extern) and pool references (static).
    if t == "[" || t == "(" then
      depth := depth + 1; i := i + 1
    else if t == "]" || t == ")" || t == "end-type" || t == "end-pack" ||
        t == "end-fn" || t == "end-iface" then
      depth := depth - 1; i := i + 1
    else if depth > 0 then
      i := i + 1
    else if t == "type" then
      let (ns', j) ← register top.types "T." (i + 1)
      top := { top with types := ns' }; depth := depth + 1; i := j
    else if t == "pack" then
      let (ns', j) ← register top.packs "P." (i + 1)
      top := { top with packs := ns' }; depth := depth + 1; i := j
    else if t == "sig" then
      let (ns', j) ← register top.sigs "S." (i + 1)
      top := { top with sigs := ns' }; i := j
    else if t == "static" then
      let (ns', j) ← register top.statics "D." (i + 1)
      top := { top with statics := ns' }; i := j
    else if t == "extern" then
      let (ns', j) ← register top.externs "E." (i + 1)
      top := { top with externs := ns' }; i := j
    else if t == "fn" then
      let (ns', j) ← register top.funcs "&" (i + 2) -- skip cc
      top := { top with funcs := ns' }; depth := depth + 1; i := j
    else if t == "iface" then
      depth := depth + 1; i := i + 1
    else i := i + 1
  return {
    funcs := { top.funcs with next := 0 }
    types := { top.types with next := 0 }
    packs := { top.packs with next := 0 }
    sigs := { top.sigs with next := 0 }
    statics := { top.statics with next := 0 }
    externs := { top.externs with next := 0 }
  }

private def parseProgM : PM Prog := do
  expect "lirt"; expect "v1"
  let ww : WordWidth := if ← eat "w32" then .w32 else .w64
  expect "main"
  let main ← useFunc
  expect "flags"
  let fl ← parseBrackList pop
  let mut hasTau := false; let mut hasRec := false; let mut hasExtern := false
  for f in fl do
    match f with
    | "tau" => hasTau := true | "rec" => hasRec := true | "extern" => hasExtern := true
    | _ => throw s!"unknown program flag '{f}'"
  let mut schema : Array (TypeId × ContainerLayout) := #[]
  let mut packs : Array (PackId × PackDecl) := #[]
  let mut sigs : Array (SigId × FuncSig) := #[]
  let mut statics : Array StaticDecl := #[]
  let mut externs : Array ExternDecl := #[]
  let mut funcs : Array Func := #[]
  let mut iface : Option ModuleIface := none
  while (← peek) != "" do
    match ← peek with
    | "type" => schema := schema.push (← parseSchemaEntry true)
    | "pack" => packs := packs.push (← parsePackEntry true)
    | "sig" =>
      let _ ← pop; let sid ← bindTopSig; let sg ← parseFuncSig
      sigs := sigs.push (sid, sg)
    | "static" => statics := statics.push (← parseStatic)
    | "extern" => externs := externs.push (← parseExtern)
    | "fn" => funcs := funcs.push (← parseFunc)
    | "iface" => iface := some (← parseIface)
    | t => throw s!"unexpected top-level token '{t}'"
  return ⟨schema.toList, packs.toList, sigs.toList, statics.toList, externs.toList, funcs.toList,
    main, hasTau, hasRec, hasExtern, iface, ww⟩

def parseLirt (src : String) : Except String Prog := do
  let toks ← tokenize src
  let top ← prescanTop toks
  match parseProgM.run { toks, top } with
  | .ok p _ => .ok p
  | .error e _ => .error e

end LambekText
