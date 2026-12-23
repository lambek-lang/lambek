import LambekKernel.EnvCheck
import LambekKernel.NdjsonParse
import LambekStd.Io

namespace LambekKernel.Cli
open LambekStd Kexp OleanParse

-- Literal byte tables become .rodata. No String or Array reaches the entry ABI.
def policyArg : ByteArray := "--policy".toUTF8
def threadsArg : ByteArray := "--threads".toUTF8
def benchArg : ByteArray := "--bench".toUTF8
def pathArg : ByteArray := "--olean-path".toUTF8
def kexpArg : ByteArray := "--kexp".toUTF8
def ndjsonArg : ByteArray := "--ndjson".toUTF8
def dumpArg : ByteArray := "--dump-kexp".toUTF8
def certArg : ByteArray := "--cert-decl".toUTF8
def expectArg : ByteArray := "--cert-expect".toUTF8
def hashArg : ByteArray := "--spec-hash".toUTF8
def rootArg : ByteArray := "--spec-root".toUTF8
def printArg : ByteArray := "--print-spec-hash".toUTF8
def envKey : ByteArray := "LEAN_PATH".toUTF8
def stdKey : ByteArray := "std".toUTF8
def strictKey : ByteArray := "propext".toUTF8
def noneKey : ByteArray := "none".toUTF8
def allowKey : ByteArray := "allow-all".toUTF8
def allKey : ByteArray := "all".toUTF8
def constructiveKey : ByteArray := "constructive".toUTF8
def auditKey : ByteArray := "LambekCheck".toUTF8
def specKey : ByteArray := "LambekSpec".toUTF8
def backendKey : ByteArray := "LambekBackend".toUTF8
def proofKey : ByteArray := "LambekProof".toUTF8
def oleanExt : ByteArray := ".olean".toUTF8
def serverExt : ByteArray := ".server".toUTF8
def privateExt : ByteArray := ".private".toUTF8
def localDir : ByteArray := ".lake/build/lib/lean".toUTF8

def same (a b : RoBytes) (n : UInt64) : Bool :=
  if n = 0 then true else a.getByte (n-1) == b.getByte (n-1) && same a b (n-1)
termination_by n.toNat
decreasing_by exact pred64_lt (by assumption)

def eqBytes (a b : RoBytes) : Bool := a.len == b.len && same a b a.len

def under (name target : RoBytes) : Bool :=
  name.len >= target.len && (name.len == target.len || name.getByte target.len == 46) &&
    same name target target.len

def isRoot (name target : RoBytes) : Bool :=
  if eqBytes target (RoBytes.ofByteArray auditKey) then
    under name (RoBytes.ofByteArray specKey) ||
    under name (RoBytes.ofByteArray backendKey) ||
    under name (RoBytes.ofByteArray proofKey)
  else under name target

def policy (v : RoBytes) : UInt32 :=
  if eqBytes v (RoBytes.ofByteArray stdKey) then policyStdAxioms else
  if eqBytes v (RoBytes.ofByteArray strictKey) then policyStrictPropext else
  if eqBytes v (RoBytes.ofByteArray noneKey) then policyNoAxioms else
  if eqBytes v (RoBytes.ofByteArray allowKey) || eqBytes v (RoBytes.ofByteArray allKey) then policyAllowAll else
  if eqBytes v (RoBytes.ofByteArray constructiveKey) then policyConstructive else NONE_ID

def threads (v : RoBytes) : UInt32 :=
  if v.len != 1 then NONE_ID else
  let c := v.getByte 0
  if c == 49 then 0 else if c == 50 then 1 else if c == 52 then 2 else if c == 56 then 3 else NONE_ID

structure Options where
  policy : UInt32
  threads : UInt32
  bench : Bool
  explicitPath : Bool
  explicitPolicy : Bool := false
  kexp : Bool := false
  ndjson : Bool := false
  dump : Bool := false
  -- Keep argv indices so no borrowed command-line buffer escapes the parser.
  cert : UInt64 := 0
  expect : UInt64 := 0
  specRoot : UInt64 := 0
  spec : Option Sha256.Digest := none
  printSpec : Bool := false

def Options.valid (o : Options) : Bool :=
  !(o.kexp && o.ndjson) && !((o.kexp || o.ndjson) && o.explicitPath) &&
  !(o.expect != 0 && o.cert == 0) &&
  !(o.dump && (o.bench || o.kexp || o.cert != 0 || o.spec.isSome || o.printSpec))

def argument (i : UInt64) : BaseIO (Option LinBuf) := do
  let some b := LinBuf.alloc 131072 | return none
  let (b,n) ← Io.argv i b 131072
  if n == Io.errorCode then return b.freeThen none
  return some b

-- Reproduce the wrapper's search order without invoking elan or Lean.
-- The executable normally lives in .lake/build/bin next to lib/lean.
def relativeLib : ByteArray := "../lib/lean".toUTF8
def homeKey : ByteArray := "HOME".toUTF8
def elanHomeKey : ByteArray := "ELAN_HOME".toUTF8
def toolchainKey : ByteArray := "ELAN_TOOLCHAIN".toUTF8
def elanDir : ByteArray := "/.elan".toUTF8
def toolchainsDir : ByteArray := "/toolchains/".toUTF8
def pinnedToolchain : ByteArray := "leanprover--lean4---v4.38.0-rc2".toUTF8
def leanLib : ByteArray := "/lib/lean".toUTF8

def appendBytes (b : LinBuf) (v : RoBytes) : LinBuf := b.copyFromRo v 0 v.len

def parentLength (path : RoBytes) (n : UInt64) : UInt64 :=
  if n = 0 then 0 else if path.getByte (n-1) == 47 then n else parentLength path (n-1)
termination_by n.toNat
decreasing_by exact pred64_lt (by assumption)

def appendToolchain (b : LinBuf) (v : RoBytes) (i n : UInt64) : LinBuf :=
  if n = 0 then b else
  let c := v.getByte i
  let b := if c == 47 then (b.push 45).push 45 else
    if c == 58 then ((b.push 45).push 45).push 45 else b.push c
  appendToolchain b v (i+1) (n-1)
termination_by n.toNat
decreasing_by exact pred64_lt (by assumption)

def environment (key : RoBytes) : BaseIO (Option LinBuf) := do
  let some b := LinBuf.alloc 131072 | return none
  let (b,n) ← Io.getenv key b 131072
  if n == Io.errorCode || n == 0 then return b.freeThen none
  return some b

def elanRoot (b : LinBuf) : BaseIO (LinBuf × Bool) := do
  if let some home ← environment (RoBytes.ofByteArray elanHomeKey) then
    return (appendBytes (b.push 58) home.toRoBytes,true)
  let some home ← environment (RoBytes.ofByteArray homeKey) | return (b,false)
  let b := appendBytes (b.push 58) home.toRoBytes
  return (appendBytes b (RoBytes.ofByteArray elanDir),true)

def defaultPath (dst : LinBuf) : BaseIO (Option LinBuf) := do
  let some b := dst.reserve 1048576 | return none
  let b := appendBytes b (RoBytes.ofByteArray localDir)
  let some exe ← argument 0 | return b.freeThen none
  let exe := exe.toRoBytes
  let n := parentLength exe exe.len
  let b := if n == 0 then b else
    appendBytes ((b.push 58).copyFromRo exe 0 n) (RoBytes.ofByteArray relativeLib)
  let b ← match ← environment (RoBytes.ofByteArray envKey) with
    | none => pure b
    | some dirs => pure (appendBytes (b.push 58) dirs.toRoBytes)
  let (b,found) ← elanRoot b
  if !found then return some b
  let b := appendBytes b (RoBytes.ofByteArray toolchainsDir)
  let b ← match ← environment (RoBytes.ofByteArray toolchainKey) with
    | none => pure (appendBytes b (RoBytes.ofByteArray pinnedToolchain))
    | some name =>
      let v := name.toRoBytes
      pure (appendToolchain b v 0 v.len)
  return some (appendBytes b (RoBytes.ofByteArray leanLib))

def optionKind (a : RoBytes) : UInt32 :=
  if eqBytes a (RoBytes.ofByteArray policyArg) then 1 else
  if eqBytes a (RoBytes.ofByteArray threadsArg) then 2 else
  if eqBytes a (RoBytes.ofByteArray pathArg) then 3 else
  if eqBytes a (RoBytes.ofByteArray benchArg) then 4 else
  if eqBytes a (RoBytes.ofByteArray kexpArg) then 5 else
  if eqBytes a (RoBytes.ofByteArray dumpArg) then 6 else
  if eqBytes a (RoBytes.ofByteArray certArg) then 7 else
  if eqBytes a (RoBytes.ofByteArray expectArg) then 8 else
  if eqBytes a (RoBytes.ofByteArray hashArg) then 9 else
  if eqBytes a (RoBytes.ofByteArray printArg) then 10 else
  if eqBytes a (RoBytes.ofByteArray rootArg) then 11 else
  if eqBytes a (RoBytes.ofByteArray ndjsonArg) then 12 else
  NONE_ID

def parseValue (o : Options) (kind : UInt32) (idx : UInt64) (v : RoBytes) : Option Options :=
  if kind == 1 then
    let p := policy v
    if p == NONE_ID then none else some {o with policy := p, explicitPolicy := true}
  else if kind == 2 then
    let t := threads v
    if t == NONE_ID then none else some {o with threads := t}
  else if kind == 7 && o.cert == 0 then some {o with cert := idx}
  else if kind == 8 && o.expect == 0 then some {o with expect := idx}
  else if kind == 11 && o.specRoot == 0 then some {o with specRoot := idx}
  else if kind == 9 && o.spec.isNone then
    match Sha256.Digest.parseHex v with
    | none => none
    | some digest => some {o with spec := some digest}
  else none

@[noinline] def setFlag (o : Options) (kind : UInt32) : Options :=
  if kind == 4 then {o with bench := true}
  else if kind == 6 then {o with dump := true}
  else {o with printSpec := true}

def parseArgs (i n : UInt64) (o : Options) (dirs target : LinBuf) :
    BaseIO (Option (Options × LinBuf × LinBuf)) := do
  if n = 0 then
    if target.len == 0 || !o.valid then return dirs.freeThen (target.freeThen none)
    if o.kexp || o.ndjson || o.explicitPath then return some (o,dirs,target)
    let some dirs ← defaultPath dirs | return target.freeThen none
    return some (o,dirs,target)
  let some a ← argument i | return dirs.freeThen (target.freeThen none)
  if a.len != 0 && a.getByte 0 != 45 then
    if target.len != 0 then return a.freeThen (dirs.freeThen (target.freeThen none))
    return ← parseArgs (i+1) (n-1) o dirs (target.freeThen a)
  let kind := optionKind a.toRoBytes
  if kind == NONE_ID then return dirs.freeThen (target.freeThen none)
  if kind == 4 || kind == 6 || kind == 10 then
    return ← parseArgs (i+1) (n-1) (setFlag o kind) dirs target
  if n = 1 then return dirs.freeThen (target.freeThen none)
  let some v ← argument (i+1) | return dirs.freeThen (target.freeThen none)
  if kind == 3 then
    return ← parseArgs (i+2) ((n-1)-1) {o with explicitPath := true} (dirs.freeThen v) target
  if v.len == 0 || (v.len >= 2 && v.readU16LE 0 == 0x2d2d) then
    return v.freeThen (dirs.freeThen (target.freeThen none))
  if kind == 5 then
    if target.len != 0 then return v.freeThen (dirs.freeThen (target.freeThen none))
    return ← parseArgs (i+2) ((n-1)-1) {o with kexp := true} dirs (target.freeThen v)
  if kind == 12 then
    if target.len != 0 then return v.freeThen (dirs.freeThen (target.freeThen none))
    let pol := if o.explicitPolicy then o.policy else policyAllowAll
    return ← parseArgs (i+2) ((n-1)-1) {o with ndjson := true, policy := pol} dirs (target.freeThen v)
  let some o := parseValue o kind (i+1) v.toRoBytes | return dirs.freeThen (target.freeThen none)
  parseArgs (i+2) ((n-1)-1) o dirs target
termination_by n.toNat
decreasing_by
  all_goals first
    | exact pred64_lt (by assumption)
    | exact Nat.lt_trans (pred64_lt (by
        intro h
        apply (by assumption : n ≠ 1)
        exact (UInt64.sub_left_inj 1).mp (by simpa using h))) (pred64_lt (by assumption))

def validName (r : RoBytes) (i n : UInt64) (dot : Bool) : Bool :=
  if n = 0 then !dot else
  let c := r.getByte i
  if c == 0 || c == 47 || (dot && c == 46) then false else
  validName r (i+1) (n-1) (c == 46)
termination_by n.toNat
decreasing_by exact pred64_lt (by assumption)

-- Nodes store a hash, offset and length in names, and a DFS colour.
-- An exit task carries the offset of the resolved path in files.
structure Graph where
  names : LinBuf
  nodes : LinU32Vec
  todo : LinU32Vec
  files : LinBuf
  order : LinU32Vec
  hasRoot : Bool

def Graph.freeThen {α : Type} (g : Graph) (x : α) : α :=
  g.names.freeThen (g.nodes.freeThen (g.todo.freeThen (g.files.freeThen (g.order.freeThen x))))

def newGraph : Option Graph := do
  let some names := LinBuf.allocTag 720 4096 | return ← none
  let some nodes := LinU32Vec.allocTag 721 1024 | return ← names.freeThen none
  let some todo := LinU32Vec.allocTag 722 1024 | return ← names.freeThen (nodes.freeThen none)
  let some files := LinBuf.allocTag 723 4096 | return ← names.freeThen (nodes.freeThen (todo.freeThen none))
  let some order := LinU32Vec.allocTag 724 1024 |
    return ← names.freeThen (nodes.freeThen (todo.freeThen (files.freeThen none)))
  return ⟨names,nodes,todo,files,order,false⟩

def findName (name : RoBytes) (h : UInt32) (names : LinBuf) (nodes : LinU32Vec) (n : UInt64) :
    LinBuf × LinU32Vec × UInt32 :=
  if n = 0 then (names,nodes,NONE_ID) else
  let i := 4*(n-1)
  let (names,ok) := if nodes.get i == h && (nodes.get (i+2)).toUInt64 == name.len then
    equalComponent (single name) names (nodes.get (i+1)).toUInt64 0 name.len else (names,false)
  if ok then (names,nodes,i.toUInt32) else findName name h names nodes (n-1)
termination_by n.toNat
decreasing_by exact pred64_lt (by assumption)

def enqueue (g : Graph) (name : RoBytes) : Option Graph :=
  if name.len == 0 || name.len > 4095 || !validName name 0 name.len true ||
      !KexpParse.utf8 name 0 name.len 0 0 0 then g.freeThen none else
  let ⟨names,nodes,todo,files,order,root⟩ := g
  let h := (KexpParse.hashBytes name 0 name.len).toUInt32
  let (names,nodes,id) := findName name h names nodes (nodes.len/4)
  match todo.reserve 1 with
  | none => names.freeThen (nodes.freeThen (files.freeThen (order.freeThen none)))
  | some todo =>
    if id != NONE_ID then some ⟨names,nodes,todo.push id,files,order,root⟩ else
    let i := nodes.len
    let p := names.len
    if i >= 0x80000000 || p+name.len > 0xffffffff then
      names.freeThen (nodes.freeThen (todo.freeThen (files.freeThen (order.freeThen none)))) else
    match nodes.reserve 4 with
    | none => names.freeThen (todo.freeThen (files.freeThen (order.freeThen none)))
    | some nodes =>
      match names.reserve name.len with
      | none => nodes.freeThen (todo.freeThen (files.freeThen (order.freeThen none)))
      | some names =>
        some ⟨names.copyFromRo name 0 name.len,four nodes h p.toUInt32 name.len.toUInt32 0,
              todo.push i.toUInt32,files,order,root⟩

def componentOK (r : RoBytes) (p n : UInt64) : Bool :=
  if n = 0 then true else
  let c := r.getByte p
  c != 0 && c != 46 && c != 47 && componentOK r (p+1) (n-1)
termination_by n.toNat
decreasing_by exact pred64_lt (by assumption)

def importName (r : RoBytes) (m : Module) (p : UInt64) (b : LinBuf) (fuel : UInt64) : Option LinBuf :=
  if p == 1 then some b else
  if fuel = 0 then b.freeThen none else
  let src := single r
  if !shape src m p 1 2 32 then b.freeThen none else
  let text := field src m p 1
  let n := stringSize src m text
  if n < 2 || n > 4096 || !componentOK r (text+32) (n-1) then b.freeThen none else
  match importName r m (field src m p 0) b (fuel-1) with
  | none => none
  | some b =>
    let b := if b.len == 0 then b else b.push 46
    if n-1 > b.spare then b.freeThen none else some (b.copyFromRo r (text+32) (n-1))
termination_by fuel.toNat
decreasing_by exact pred64_lt (by assumption)

@[noinline] def addImport (r : RoBytes) (m : Module) (p : UInt64) (g : Graph) : Option Graph :=
  match LinBuf.allocTag 725 4096 with
  | none => g.freeThen none
  | some b =>
    match importName r m p b 2048 with
    | none => g.freeThen none
    | some b => enqueue g b.toRoBytes

def importsLoop (r : RoBytes) (m : Module) (g : Graph) (p n : UInt64) : Option Graph :=
  if n = 0 then some g else
  let a := relocate m (r.readU64LE (p+16+8*n))
  if !shape (single r) m a 0 1 24 then g.freeThen none else
  match addImport r m (field (single r) m a 0) g with
  | none => none
  | some g => importsLoop r m g p (n-1)
termination_by n.toNat
decreasing_by exact pred64_lt (by assumption)

def imports (r : RoBytes) (g : Graph) : Option Graph :=
  let empty := r.slice 0 0
  let src := mapped r empty empty NONE_ID
  if r.len < 104 then g.freeThen none else
  match mappedModule src with
  | none => g.freeThen none
  | some m =>
    let root := relocate m (r.readU64LE 96)
    let a := field src m root 0
    if !shape src m root 0 7 72 || !arrayOK src m a then g.freeThen none else
    importsLoop r m g a (r.readU64LE (a+8))

def copyName (src dst : LinBuf) (i n : UInt64) : LinBuf × LinBuf :=
  if n = 0 then (src,dst) else copyName src (dst.push (src.getByte i)) (i+1) (n-1)
termination_by n.toNat
decreasing_by exact pred64_lt (by assumption)

def slashName (b : LinBuf) (name : RoBytes) (i n : UInt64) : LinBuf :=
  if n = 0 then b else
  let c := name.getByte i
  slashName (b.push (if c == 46 then 47 else c)) name (i+1) (n-1)
termination_by n.toNat
decreasing_by exact pred64_lt (by assumption)

def dirLen (dirs : RoBytes) (i n : UInt64) : UInt64 :=
  if n = 0 then i else if dirs.getByte i == 58 then i else dirLen dirs (i+1) (n-1)
termination_by n.toNat
decreasing_by exact pred64_lt (by assumption)

def recordPath (g : Graph) (path : RoBytes) (root : Bool) (id : UInt32) : Option Graph :=
  let ⟨names,nodes,todo,files,order,hasRoot⟩ := g
  let off := files.len
  match files.reserve (8+path.len) with
  | none => names.freeThen (nodes.freeThen (todo.freeThen (order.freeThen none)))
  | some files =>
    match todo.reserve 2 with
    | none => names.freeThen (nodes.freeThen (files.freeThen (order.freeThen none)))
    | some todo =>
      if off > 0xffffffff then names.freeThen (nodes.freeThen (todo.freeThen (files.freeThen (order.freeThen none)))) else
      let files := (files.writeU32LE path.len.toUInt32).writeU32LE (if root then 1 else 0)
      some ⟨names,nodes.set (id.toUInt64+3) 1,(todo.push off.toUInt32).push (id ||| LOCAL_BIT),
            files.copyFromRo path 0 path.len,order,root || hasRoot⟩

@[noinline] def keepGraph (g : Graph) : Option Graph := some g

def closeGraph (g : Option Graph) (rc : UInt64) : Option Graph :=
  match g with
  | none => none
  | some g => if rc == 0 then keepGraph g else g.freeThen none

-- Only the public root is needed. Lean 4.36 mkModuleData copies the
-- same env.header.imports into all parts, sharing the public array.
def resolve (dirs name : RoBytes) (root : Bool) (g : Graph) (id : UInt32) (i fuel : UInt64) :
    BaseIO (Option Graph) := do
  if fuel = 0 then return g.freeThen none
  if i > dirs.len then return g.freeThen none
  let j := dirLen dirs i (dirs.len-i)
  if j-i+name.len+6+(if j == i then 0 else 1) >= 4096 then
    return ← resolve dirs name root g id (j+1) (fuel-1)
  let some b := LinBuf.allocTag 726 4096 | return g.freeThen none
  let b := if j == i then b else (b.copyFromRo dirs i (j-i)).push 47
  let path := ((slashName b name 0 name.len).copyFromRo (RoBytes.ofByteArray oleanExt) 0 6).toRoBytes
  let some m ← Io.mmapRo path | return ← resolve dirs name root g id (j+1) (fuel-1)
  let next := match recordPath g path root id with
    | none => none
    | some g => imports m.asRoBytes g
  let rc ← m.close
  return closeGraph next rc
termination_by fuel.toNat
decreasing_by all_goals exact pred64_lt (by assumption)

@[noinline] def enterModule (dirs target : RoBytes) (g : Graph) (id : UInt32) :
    BaseIO (Option Graph) := do
  let some b := LinBuf.allocTag 727 4096 | return g.freeThen none
  let ⟨names,nodes,todo,files,order,root⟩ := g
  let i := id.toUInt64
  let (names,b) := copyName names b (nodes.get (i+1)).toUInt64 (nodes.get (i+2)).toUInt64
  let name := b.toRoBytes
  resolve dirs name (isRoot name target) ⟨names,nodes,todo,files,order,root⟩ id 0 (dirs.len+1)

def discover (dirs target : RoBytes) (g : Graph) (fuel : UInt64) :
    BaseIO (Option (LinBuf × LinU32Vec)) := do
  if fuel = 0 then return g.freeThen none
  let ⟨names,nodes,todo,files,order,root⟩ := g
  if todo.len == 0 then
    let out := if root then some (files,order) else files.freeThen (order.freeThen none)
    return names.freeThen (nodes.freeThen (todo.freeThen out))
  let top := todo.len-1
  let v := todo.get top
  if v >= LOCAL_BIT then
    let i := (v-LOCAL_BIT).toUInt64
    let off := todo.get (top-1)
    let some order := order.reserve 1 |
      return names.freeThen (nodes.freeThen (todo.freeThen (files.freeThen none)))
    let g : Graph := ⟨names,nodes.set (i+3) 2,todo.truncate (top-1),files,order.push off,root⟩
    return ← discover dirs target g (fuel-1)
  let state := nodes.get (v.toUInt64+3)
  let g : Graph := ⟨names,nodes,todo.truncate top,files,order,root⟩
  if state == 1 then return g.freeThen none
  if state == 2 then return ← discover dirs target g (fuel-1)
  let some g ← enterModule dirs target g v | return none
  discover dirs target g (fuel-1)
termination_by fuel.toNat
decreasing_by all_goals exact pred64_lt (by assumption)

def graph (dirs target : RoBytes) : BaseIO (Option (LinBuf × LinU32Vec)) := do
  let some g := newGraph | return none
  let some g := enqueue g target | return none
  discover dirs target g 0xffffffff

@[noinline] def sibling (path ext : RoBytes) : BaseIO (Option RoMap) := do
  let some b := LinBuf.allocTag 728 (path.len+ext.len) | return none
  Io.mmapRo ((b.copyFromRo path 0 path.len).copyFromRo ext 0 ext.len).toRoBytes

@[noinline] def keepStream (s : Stream) : Option Stream := some s

def closeStream (s : Option Stream) (rc : UInt64) : Option Stream :=
  match s with
  | none => none
  | some s => if rc == 0 then keepStream s else s.freeThen none

@[noinline] def withPrivate (path pub srv : RoBytes) (st : Stream) (frame : UInt32)
    (decode root : Bool) : BaseIO (Option Stream) := do
  match ← sibling path (RoBytes.ofByteArray privateExt) with
  | none => return streamModule (mapped pub srv RoBytes.empty frame) st decode root
  | some m =>
    let prv := m.asRoBytes
    let out := if prv.len == 0 then st.freeThen none else
      streamModule (mapped pub srv prv frame) st decode root
    let rc ← m.close
    return closeStream out rc

@[noinline] def withServer (path pub : RoBytes) (st : Stream) (frame : UInt32)
    (decode root : Bool) : BaseIO (Option Stream) := do
  match ← sibling path (RoBytes.ofByteArray serverExt) with
  | none => withPrivate path pub RoBytes.empty st frame decode root
  | some m =>
    let srv := m.asRoBytes
    let out ← if srv.len == 0 then pure (st.freeThen none) else
      withPrivate path pub srv st frame decode root
    let rc ← m.close
    return closeStream out rc

@[noinline] def load (files : RoBytes) (off : UInt64) (st : Stream) (frame : UInt32)
    (decode : Bool) : BaseIO (Option Stream) := do
  let path := files.slice (off+8) (files.readU32LE off).toUInt64
  let some pub ← Io.mmapRo path | return st.freeThen none
  let out ← withServer path pub.asRoBytes st frame decode (files.readU32LE (off+4) == 1)
  let rc ← pub.close
  return closeStream out rc

def sweep (files : RoBytes) (order : LinU32Vec) (st : Stream) (decode : Bool) (n : UInt64) :
    BaseIO (Option (LinU32Vec × Stream)) := do
  if n = 0 then return some (order,st)
  let i := if decode then n-1 else order.len-n
  let some st ← load files (order.get i).toUInt64 st (order.len-1-i).toUInt32 decode |
    return order.freeThen none
  sweep files order st decode (n-1)
termination_by n.toNat
decreasing_by exact pred64_lt (by assumption)

-- The module's proofs need not use every lemma used by QuoteProg. Request
-- the same roots as specHash before the reverse sweep, including for dumps
-- that will be checked later. Only the indexed declaration is requested,
-- never its entire defining module.
def requestRoots (idx : Index) (roots : LinU32Vec) (names : RoBytes)
    (parent : UInt32) (start n : UInt64) : Option (Index × LinU32Vec) :=
  if n = 0 then some (idx,roots) else
  -- The argv root has no trailing newline. Treat EOF as a delimiter too.
  if start == names.len then some (idx,roots) else
  let i := names.len-(n-1)
  let ch := if n == 1 then 10 else names.getByte i
  if ch != 46 && ch != 10 then requestRoots idx roots names parent start (n-1) else
  let ⟨⟨rows,bytes⟩,memo,slots,ns,w,c⟩ := idx
  let h := KexpParse.hashBytes names start (i-start)
  let slot := KexpParse.mix parent.toUInt64 h % slots.len
  let (bytes,ns,id) := probe (single names) bytes ns NameTag.str parent start.toUInt32
    (i-start).toUInt32 (slots.get slot) (ns.len/8)
  let idx := joinIndex ⟨rows,bytes⟩ memo slots ns w c
  -- Unrelated modules can lack the bundle entirely. A requested hash
  -- still fails closed in EnvCheck.specHash if any seed is missing.
  if id == 0 || id == NONE_ID then some (idx,roots) else
  if ch == 46 then requestRoots idx roots names id (i+1) (n-1) else
  let ⟨rows,memo,slots,ns,w,c⟩ := idx
  let p := 8*id.toUInt64
  if ns.get (p+6) == 0 then some (joinIndex rows memo slots ns w c,roots) else
  let flags := ns.get (p+7)
  let idx := joinIndex rows memo slots (ns.set (p+7) (flags ||| 2)) w c
  match roots.reserve 1 with
  | none => idx.freeThen none
  | some roots => requestRoots idx (roots.push id) names 0 (i+1) (n-1)
termination_by n.toNat
decreasing_by all_goals exact pred64_lt (by assumption)

def requestNames (st : Stream) (names : RoBytes) : Option Stream :=
  let ⟨⟨idx,k,l,e,a,b⟩,ds,roots⟩ := st
  match requestRoots idx roots names 0 0 (names.len+1) with
  | none => k.freeThen (l.freeThen (e.freeThen (a.freeThen (b.freeThen (ds.freeThen none)))))
  | some (idx,roots) => some ⟨joinDag idx k l e a b,ds,roots⟩

def requestSpec (st : Stream) (root : RoBytes) : Option Stream := do
  let st ← if root.len == 0 then requestNames st (RoBytes.ofByteArray EnvCheck.defaultSpecRoot)
           else requestNames st root
  requestNames st (RoBytes.ofByteArray EnvCheck.quoteSpecRootNames)

def translateFiles (files : RoBytes) (order : LinU32Vec) (o : Options) (root : RoBytes) :
    BaseIO (Option LinBuf) := do
  let count := order.len
  let some st := beginStream count | return order.freeThen none
  let some (order,st) ← sweep files order st false count | return none
  let some st := if o.dump || o.printSpec || o.spec.isSome || o.expect != 0 then requestSpec st root
                 else some st | return order.freeThen none
  let some (order,st) ← sweep files order st true count | return none
  return order.freeThen (finishStream st o.policy)

def writeOutput (b : LinBuf) : BaseIO UInt64 := do
  let (b,ok) ← Io.writeAllStdout b
  return b.freeThen (if ok then 0 else 3)

def hexWord (b : LinBuf) (w : UInt32) (n : UInt64) : LinBuf :=
  if n = 0 then b else
  let digit := (w >>> 28).toUInt8
  hexWord (b.push (if digit < 10 then 48+digit else 87+digit)) (w <<< 4) (n-1)
termination_by n.toNat
decreasing_by exact pred64_lt (by assumption)

def printHash (h : Sha256.Digest) : BaseIO UInt64 := do
  let some b := LinBuf.allocTag 733 65 | return 3
  let b := hexWord (hexWord b h.h0 8) h.h1 8
  let b := hexWord (hexWord b h.h2 8) h.h3 8
  let b := hexWord (hexWord b h.h4 8) h.h5 8
  let b := hexWord (hexWord b h.h6 8) h.h7 8
  writeOutput (b.push 10)

-- toRoBytes consumes the owner. Assemble the patched output in a fresh
-- linear buffer, copying each unchanged range directly from the frozen DAG.
def dumpKexp (ro : RoBytes) : BaseIO UInt64 := do
  if ro.len < 64 then return 1
  let hash := KexpParse.digest ro fnvOffsetBasis 64 (ro.len-64)
  let some b := LinBuf.allocTag 734 ro.len | return 3
  let b := (b.copyFromRo ro 0 40).writeU64LE hash
  writeOutput (b.copyFromRo ro 48 (ro.len-48))

def ioError : EnvCheck.Verdict := ⟨3,0,none⟩

@[noinline] def verifyFile (o : Options) (path : RoBytes) (checks : EnvCheck.Checks) :
    BaseIO EnvCheck.Verdict := do
  let some m ← Io.mmapRo path | return ioError
  let src := m.asRoBytes
  -- parseKexp checks sections, including the payload digest, exactly once.
  let result := if src.len < 64 || src.readU32LE 8 != o.policy then EnvCheck.rejected
    else EnvCheck.checkKexp src o.threads checks
  let rc ← m.close
  return if rc == 0 then result else ioError

@[noinline] def parseNdjsonBuf (b : LinBuf) (policy : UInt32) : NdjsonParse.ParseRes :=
  NdjsonParse.parseNdjson b.toRoBytes policy

@[noinline] def verifyNdjson (o : Options) (path : RoBytes) (checks : EnvCheck.Checks) :
    BaseIO EnvCheck.Verdict := do
  let parsed ←
    if path.len == 1 && path.getByte 0 == 45 then
      match ← Io.readAllStdin 4294967312 with
      | none => pure (NdjsonParse.ParseRes.err 3)
      | some b => pure (parseNdjsonBuf b o.policy)
    else
      match ← Io.mmapRo path with
      | none => pure (NdjsonParse.ParseRes.err 3)
      | some m =>
        let res := NdjsonParse.parseNdjson m.asRoBytes o.policy
        let rc ← m.close
        if rc == 0 then pure res
        else match res with
          | .ok buf => pure (buf.freeThen (NdjsonParse.ParseRes.err 3))
          | .err _ => pure (NdjsonParse.ParseRes.err 3)
  match parsed with
  | .err code => return ⟨code, 0, none⟩
  | .ok buf =>
    if o.dump then
      let rc ← dumpKexp buf.toRoBytes
      return ⟨rc, 0, none⟩
    return EnvCheck.checkTranslatedNdjson buf o.threads checks

def verifyInput (o : Options) (dirs target : RoBytes) (checks : EnvCheck.Checks) :
    BaseIO EnvCheck.Verdict := do
  if o.kexp then return ← verifyFile o target checks
  if o.ndjson then return ← verifyNdjson o target checks
  let some (files,order) ← graph dirs target | return ioError
  let some buf ← translateFiles files.toRoBytes order o checks.specRoot | return EnvCheck.rejected
  if o.dump then
    let rc ← dumpKexp buf.toRoBytes
    return ⟨rc,0,none⟩
  return EnvCheck.checkTranslated buf o.threads checks

@[noinline] def withExpectation (o : Options) (dirs target cert root : RoBytes) :
    BaseIO EnvCheck.Verdict := do
  let checks : EnvCheck.Checks := ⟨cert,RoBytes.empty,root,o.spec,o.printSpec⟩
  if o.expect == 0 then return ← verifyInput o dirs target checks
  let some path ← argument o.expect | return ioError
  let some m ← Io.mmapRo path.toRoBytes | return ioError
  let src := m.asRoBytes
  let result ← if src.len == 0 then pure EnvCheck.rejected else
    verifyInput o dirs target {checks with expect := src}
  let rc ← m.close
  return if rc == 0 then result else ioError

def withRoot (o : Options) (dirs target cert : RoBytes) : BaseIO EnvCheck.Verdict := do
  if o.specRoot == 0 then return ← withExpectation o dirs target cert RoBytes.empty
  let some root ← argument o.specRoot | return ioError
  withExpectation o dirs target cert root.toRoBytes

def run (argc : UInt64) : BaseIO UInt64 := do
  let some dirs := LinBuf.allocTag 729 1 | return 3
  let some target := LinBuf.allocTag 730 1 | return dirs.freeThen 3
  let initial : Options := {policy := policyStdAxioms, threads := 0, bench := false, explicitPath := false}
  let some (o,dirs,target) ← parseArgs 1 (argc-1) initial dirs target | return 3
  let t0 ← Io.monoNanos
  let dirs := dirs.toRoBytes
  let target := target.toRoBytes
  let result ← if o.cert == 0 then withRoot o dirs target RoBytes.empty else do
    let some cert ← argument o.cert | pure ioError
    withRoot o dirs target cert.toRoBytes
  if result.rc != 0 then return result.rc
  if o.printSpec then
    let some digest := result.digest | return 1
    let rc ← printHash digest
    if rc != 0 then return rc
  if o.bench then
    let t1 ← Io.monoNanos
    Io.emitU64 (t1-t0)
    Io.emitU64 result.count
  return 0

end LambekKernel.Cli
