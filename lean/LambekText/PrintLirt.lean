import LambekText.DebugNames

/-! Human-readable Forthish `.lirt` printer with `#`-rail capability separation
and optional `DebugNames` (falling back to numeric IDs `%0`, `@0`, `&0`).
Preserves exact IDs via `=id` at binder sites only when non-sequential, so
`parseLirt (printLirt p names) = .ok p` holds universally. -/

namespace LambekText
open LambekSpec

private structure NameTable where
  entries : Array (Nat × String) := #[]
  used : Array String := #[]
deriving Inhabited

private def NameTable.ofAssoc (raw : Array (Nat × String)) : NameTable := Id.run do
  let mut entries : Array (Nat × String) := #[]
  let mut used : Array String := #[]
  for (id, nm) in raw do
    if entries.any (fun p => p.1 == id) then continue
    let base := sanitizeIdent nm
    let chosen := if used.contains base then s!"{base}_{id}" else base
    entries := entries.push (id, chosen)
    used := used.push chosen
  return { entries, used }

private def NameTable.label (t : NameTable) (sigil : String) (id : Nat) : String :=
  match lookupAssoc t.entries id with
  | some nm => sigil ++ nm
  | none =>
    let pfx := if sigil.endsWith "." then (sigil.dropEnd 1).toString else sigil
    pfx ++ toString id

private def NameTable.isNamed (t : NameTable) (id : Nat) : Bool :=
  (lookupAssoc t.entries id).isSome

private structure TopTables where
  funcs : NameTable
  types : NameTable
  packs : NameTable
  sigs : NameTable
  statics : NameTable
  externs : NameTable

private def TopTables.ofDebug (dn : DebugNames) : TopTables :=
  { funcs := NameTable.ofAssoc (dn.funcs.filterMap fun (id, fn) =>
      if fn.name.isEmpty then none else some (id, fn.name))
    types := NameTable.ofAssoc dn.types
    packs := NameTable.ofAssoc dn.packs
    sigs := NameTable.ofAssoc dn.sigs
    statics := NameTable.ofAssoc dn.statics
    externs := NameTable.ofAssoc dn.externs }

private structure LocalTables where
  vals : NameTable
  caps : NameTable
  cells : NameTable
  pools : NameTable
  brands : NameTable
  packs : NameTable
  handles : NameTable
  stacks : NameTable
  pos : NameTable
  shares : NameTable
  joins : NameTable

private def LocalTables.ofFunc (fn : FuncNames) : LocalTables :=
  { vals := NameTable.ofAssoc fn.vals
    caps := NameTable.ofAssoc fn.caps
    cells := NameTable.ofAssoc fn.cells
    pools := NameTable.ofAssoc fn.pools
    brands := NameTable.ofAssoc fn.brands
    packs := NameTable.ofAssoc fn.packs
    handles := NameTable.ofAssoc fn.handles
    stacks := NameTable.ofAssoc fn.stacks
    pos := NameTable.ofAssoc fn.pos
    shares := NameTable.ofAssoc fn.shares
    joins := NameTable.ofAssoc fn.joins }

private structure Counters where
  nextVal : Nat := 0
  nextCap : Nat := 0
  nextCell : Nat := 0
  nextPool : Nat := 0
  nextBrand : Nat := 0
  nextPack : Nat := 0
  nextHandle : Nat := 0
  nextStack : Nat := 0
  nextPos : Nat := 0
  nextShare : Nat := 0
  nextJoin : Nat := 0
deriving Inhabited

private structure PrintCtx where
  top : TopTables
  loc : LocalTables

private abbrev PM := ReaderT PrintCtx (StateM Counters)

private def indentStr (d : Nat) : String := String.ofList (List.replicate (d * 2) ' ')

private def joinSep (sep : String) (xs : List String) : String := String.intercalate sep xs
private def space (xs : List String) : String := joinSep " " (xs.filter (!·.isEmpty))
private def paren (xs : List String) : String := "(" ++ joinSep " " xs ++ ")"
private def brack (xs : List String) : String := "[" ++ joinSep " " xs ++ "]"

private def bindLabel (t : NameTable) (sigil : String) (id : Nat) (next : Nat) : String × Nat :=
  let lbl := t.label sigil id
  let next' := max next (id + 1)
  if !t.isNamed id then (lbl, next')
  else if id == next then (lbl, next')
  else (s!"{lbl}={id}", next')

private def bindTop (t : NameTable) (sigil : String) (id : Nat) (next : Nat) : String × Nat :=
  bindLabel t sigil id next

private def bindVal (id : Nat) : PM String := do
  let c ← read
  modifyGet fun s =>
    let (lbl, n') := bindLabel c.loc.vals "%" id s.nextVal
    (lbl, { s with nextVal := n' })

private def bindCap (id : Nat) : PM String := do
  let c ← read
  modifyGet fun s =>
    let (lbl, n') := bindLabel c.loc.caps "@" id s.nextCap
    (lbl, { s with nextCap := n' })

private def bindCell (id : Nat) : PM String := do
  let c ← read
  modifyGet fun s =>
    let (lbl, n') := bindLabel c.loc.cells "c." id s.nextCell
    (lbl, { s with nextCell := n' })

private def bindPool (id : Nat) : PM String := do
  let c ← read
  modifyGet fun s =>
    let (lbl, n') := bindLabel c.loc.pools "$" id s.nextPool
    (lbl, { s with nextPool := n' })

private def bindBrand (id : Nat) : PM String := do
  let c ← read
  modifyGet fun s =>
    let (lbl, n') := bindLabel c.loc.brands "~" id s.nextBrand
    (lbl, { s with nextBrand := n' })

private def bindPack (id : Nat) : PM String := do
  let c ← read
  modifyGet fun s =>
    let (lbl, n') := bindLabel c.loc.packs "!" id s.nextPack
    (lbl, { s with nextPack := n' })

private def bindHandle (id : Nat) : PM String := do
  let c ← read
  modifyGet fun s =>
    let (lbl, n') := bindLabel c.loc.handles "^" id s.nextHandle
    (lbl, { s with nextHandle := n' })

private def bindStack (id : Nat) : PM String := do
  let c ← read
  modifyGet fun s =>
    let (lbl, n') := bindLabel c.loc.stacks "s." id s.nextStack
    (lbl, { s with nextStack := n' })

private def bindPos (id : Nat) : PM String := do
  let c ← read
  modifyGet fun s =>
    let (lbl, n') := bindLabel c.loc.pos "'" id s.nextPos
    (lbl, { s with nextPos := n' })

private def bindShare (id : Nat) : PM String := do
  let c ← read
  modifyGet fun s =>
    let (lbl, n') := bindLabel c.loc.shares "?" id s.nextShare
    (lbl, { s with nextShare := n' })

private def bindJoin (id : Nat) : PM String := do
  let c ← read
  modifyGet fun s =>
    let (lbl, n') := bindLabel c.loc.joins "j." id s.nextJoin
    (lbl, { s with nextJoin := n' })

private def useVal (id : Nat) : PM String := return (← read).loc.vals.label "%" id
private def useCap (id : Nat) : PM String := return (← read).loc.caps.label "@" id
private def useCell (id : Nat) : PM String := return (← read).loc.cells.label "c." id
private def usePool (id : Nat) : PM String := return (← read).loc.pools.label "$" id
private def useBrand (id : Nat) : PM String := return (← read).loc.brands.label "~" id
private def usePack (id : Nat) : PM String := return (← read).loc.packs.label "!" id
private def useHandle (id : Nat) : PM String := return (← read).loc.handles.label "^" id
private def useStack (id : Nat) : PM String := return (← read).loc.stacks.label "s." id
private def usePos (id : Nat) : PM String := return (← read).loc.pos.label "'" id
private def useShare (id : Nat) : PM String := return (← read).loc.shares.label "?" id
private def useJoin (id : Nat) : PM String := return (← read).loc.joins.label "j." id

private def refFunc (t : TopTables) (id : FuncId) : String := t.funcs.label "&" id
private def refType (t : TopTables) (id : TypeId) : String := t.types.label "T." id
private def refPack (t : TopTables) (id : PackId) : String := t.packs.label "P." id
private def refSig (t : TopTables) (id : SigId) : String := t.sigs.label "S." id
private def refStatic (t : TopTables) (id : Nat) : String := t.statics.label "D." id
private def refExtern (t : TopTables) (id : Nat) : String := t.externs.label "E." id

private def fmtIntWidth : IntWidth → String
  | .u8 => "u8" | .u16 => "u16" | .u32 => "u32" | .u64 => "u64"

private def fmtFloatWidth : FloatWidth → String
  | .f32 => "f32" | .f64 => "f64"

private def fmtSimdWidth : SimdWidth → String
  | .v128 => "v128" | .v256 => "v256" | .v512 => "v512"

private def fmtSimdShape (sh : SimdShape) : String :=
  s!"{fmtSimdWidth sh.width}x{sh.lane.bitWidth}"

private def fmtBitsRep : BitsRep → String
  | .int w => fmtIntWidth w
  | .vec sh => fmtSimdShape sh
  | .float w => fmtFloatWidth w

private def fmtCallConv : CallConv → String
  | .fast => "fast" | .sysv => "sysv" | .bare => "bare"

private def fmtEffectKind : EffectKind → String
  | .io => "io" | .exit => "exit" | .mmio => "mmio" | .tau => "tau" | .sync => "sync"

private def fmtIsaFeat : IsaFeat → String
  | .cx16 => "cx16" | .avx2 => "avx2" | .fma3 => "fma3" | .avx512 => "avx512" | .neon => "neon"
  | .ssse3 => "ssse3" | .pclmul => "pclmul" | .vpclmul => "vpclmul" | .vnni => "vnni"
  | .popcnt => "popcnt"

private def fmtSyncOrder : SyncOrder → String
  | .relaxed => "relaxed" | .acquire => "acquire" | .release => "release"
  | .acqRel => "acqRel" | .seqCst => "seqCst"

private def fmtSyncScope : SyncScope → String
  | .system => "system" | .dma => "dma"

private def fmtFenceKind : FenceKind → String
  | .compiler => "compiler"
  | .globalExpedited => "globalExpedited"
  | .mem k sc =>
    let ks := match k with
      | .acquire => "acquire" | .release => "release" | .acqRel => "acqRel"
      | .seqCst => "seqCst" | .storeStore => "storeStore"
    s!"mem.{ks}.{fmtSyncScope sc}"

private def fmtAtomicRmw : AtomicRmwOp → String
  | .xchg => "xchg" | .add => "add" | .sub => "sub"
  | .and => "and" | .or => "or" | .xor => "xor"

private def fmtSlotRep : SlotRep → String
  | .word false => "word" | .word true => "nz" | .ptr => "ptr" | .optPtr => "optPtr"

private def fmtDiscSpec : DiscSpec → String
  | .unit => "unit"
  | .tag off w => s!"tag[{off} {fmtIntWidth w}]"
  | .nicheZero off => s!"niche-zero[{off}]"

private def fmtPackDisc : PackDisc → String
  | .unit => "unit" | .tag => "tag"
  | .nicheNull i => s!"niche-null[{i}]"
  | .nicheZero i => s!"niche-zero[{i}]"

private def fmtPoolMode : PoolMode → String
  | .rw => "rw" | .ro true => "ro" | .ro false => "ro-nosync"

private def fmtDeclPool : DeclPool → String
  | .static => "static" | .param i => s!"$p{i}"

private def fmtPackPool : PackPool → String
  | .static => "static" | .param i => s!"$p{i}" | .local r => s!"$l{r}"

private def fmtPoolRef (loc : LocalTables) : PoolRef → String
  | .static => "static" | .var r => loc.pools.label "$" r

private def fmtPosExpr (loc : LocalTables) : PosExpr → String
  | .var p => loc.pos.label "'" p
  | .offset p k => s!"{loc.pos.label "'" p}+{k}"

private def fmtPosDyadic (d : PosDyadic) : String :=
  if d.num == 1 && d.exp == 0 then "1"
  else if d.exp ≤ 10 then s!"{d.num}/{2 ^ d.exp}"
  else s!"{d.num}/2^{d.exp}"

private def fmtCoeff (c : PosDyadicCoeff) : String :=
  if c.num == 1 && c.exp == 0 then ""
  else if c.exp ≥ 0 then
    let e := c.exp.toNat
    if e ≤ 10 then s!"{c.num}/{2 ^ e}*" else s!"{c.num}/2^{e}*"
  else
    s!"{c.num}*2^{(-c.exp).toNat}*"

private def fmtShareExpr (loc : LocalTables) (s : ShareExpr) : String :=
  let c := match s.const with | none => [] | some d => [fmtPosDyadic d]
  let ts := s.terms.map fun (v, coeff) => s!"{fmtCoeff coeff}{loc.shares.label "?" v}"
  joinSep "+" (c ++ ts)

private def fmtReadPerm (loc : LocalTables) : ReadPerm → String
  | .imm => "imm" | .share s => fmtShareExpr loc s

private def fmtMemPerm (loc : LocalTables) : MemPerm → String
  | .uninit => "uninit" | .read p => fmtReadPerm loc p

private def fmtOwner {P : Type} (loc : LocalTables) (fp : P → String) : Owner P → String
  | .cell c => loc.cells.label "c." c
  | .pool r false => fp r
  | .pool r true => s!"dep({fp r})"

private def fmtElemTy {P : Type} (top : TopTables) (fp : P → String) : ElemTy P → String
  | .bits rep false => fmtBitsRep rep
  | .bits rep true => s!"{fmtBitsRep rep}@1"
  | .data tid [] => refType top tid
  | .data tid ps => s!"{refType top tid}[{joinSep " " (ps.map fp)}]"
  | .pack pid [] reps => s!"{refPack top pid}[; {joinSep " " (reps.map fmtSlotRep)}]"
  | .pack pid ps reps =>
    s!"{refPack top pid}[{joinSep " " (ps.map fp)}; {joinSep " " (reps.map fmtSlotRep)}]"

private def fmtAtomicTy {P : Type} (top : TopTables) (fp : P → String) : AtomicTy P → String
  | .scalar w => fmtIntWidth w
  | .pair128 tid => s!"pair128[{refType top tid}]"
  | .ptr pid [] => s!"aptr[{refPack top pid}]"
  | .ptr pid ps => s!"aptr[{refPack top pid} {joinSep " " (ps.map fp)}]"

private def fmtPackOwner {P : Type} (fp : P → String) : PackOwner P → String
  | .own => "" | .ro r => s!"ro({fp r})"

private def fmtValTy {P : Type} (top : TopTables) (loc : LocalTables) (fp : P → String) :
    ValTy P → String
  | .bits rep => fmtBitsRep rep
  | .nz => "nz"
  | .fnPtr sid => s!"fn-ptr[{refSig top sid}]"
  | .closure r sid env extra =>
    let ex := if extra.isEmpty then "" else " " ++ joinSep " " (extra.map fun (p, i) => s!"{fp p}:{i}")
    s!"closure[{fp r} {refSig top sid} {env}{ex}]"
  | .mmioPtr w => s!"mmio-ptr[{fmtIntWidth w}]"
  | .ptr ty o lo hi =>
    s!"ptr[{fmtElemTy top fp ty} {fmtOwner loc fp o} {fmtPosExpr loc lo} {fmtPosExpr loc hi}]"
  | .len st lo hi => s!"len[{st} {fmtPosExpr loc lo} {fmtPosExpr loc hi}]"
  | .idx st lo hi => s!"idx[{st} {fmtPosExpr loc lo} {fmtPosExpr loc hi}]"
  | .cut st lo hi => s!"cut[{st} {fmtPosExpr loc lo} {fmtPosExpr loc hi}]"
  | .isOne st lo hi => s!"is-one[{st} {fmtPosExpr loc lo} {fmtPosExpr loc hi}]"
  | .eqPos p1 p2 => s!"eq-pos[{fmtPosExpr loc p1} {fmtPosExpr loc p2}]"
  | .ltPos lo hi => s!"lt-pos[{fmtPosExpr loc lo} {fmtPosExpr loc hi}]"
  | .align c p a => s!"align[{loc.cells.label "c." c} {fmtPosExpr loc p} {a}]"
  | .packTag pid ps pv pown =>
    let psS := if ps.isEmpty then "" else " " ++ paren (ps.map fp)
    let oS := match pown with | .own => "" | .ro r => s!" ro({fp r})"
    s!"pack-tag[{refPack top pid}{psS} {loc.packs.label "!" pv}{oS}]"
  | .packSlot pid ps pv idx dep pown =>
    let psS := if ps.isEmpty then "" else " " ++ paren (ps.map fp)
    let dS := if dep then " dep" else ""
    let oS := match pown with | .own => "" | .ro r => s!" ro({fp r})"
    s!"pack-slot[{refPack top pid}{psS} {loc.packs.label "!" pv} {idx}{dS}{oS}]"
  | .threadId h => s!"thread-id[{loc.handles.label "^" h}]"

private def fmtCallSubst (loc : LocalTables) (σ : CallSubst) : String :=
  let parts :=
    (σ.cells.map fun (a, b) => s!"c{a}:={loc.cells.label "c." b}") ++
    (σ.pools.map fun (a, b) => s!"${a}:={fmtPoolRef loc b}") ++
    (σ.brands.map fun (a, b) => s!"~{a}:={loc.brands.label "~" b}") ++
    (σ.packs.map fun (a, b) => s!"!{a}:={loc.packs.label "!" b}") ++
    (σ.handles.map fun (a, b) => s!"^{a}:={loc.handles.label "^" b}") ++
    (σ.pos.map fun (a, b) => s!"'{a}:={fmtPosExpr loc b}") ++
    (σ.shares.map fun (a, b) => s!"?{a}:={fmtShareExpr loc b}")
  if parts.isEmpty then "" else "subst" ++ brack parts

private def fmtExistsWits (loc : LocalTables) (w : ExistsWits) : String :=
  let parts :=
    (w.cells.map fun (a, b) => s!"c{a}:={loc.cells.label "c." b}") ++
    (w.pools.map fun (a, b) => s!"${a}:={fmtPoolRef loc b}") ++
    (w.packs.map fun (a, b) => s!"!{a}:={loc.packs.label "!" b}") ++
    (w.handles.map fun (a, b) => s!"^{a}:={loc.handles.label "^" b}") ++
    (w.pos.map fun (a, b) => s!"'{a}:={fmtPosExpr loc b}")
  if parts.isEmpty then "" else "wits" ++ brack parts

private def fmtCapTy {P : Type} (top : TopTables) (loc : LocalTables) (fp : P → String) :
    CapTy P → String
  | .mem ty c lo hi m =>
    s!"mem[{fmtElemTy top fp ty} {loc.cells.label "c." c} {fmtPosExpr loc lo} {fmtPosExpr loc hi} {fmtMemPerm loc m}]"
  | .pad c lo hi m =>
    s!"pad[{loc.cells.label "c." c} {fmtPosExpr loc lo} {fmtPosExpr loc hi} {fmtMemPerm loc m}]"
  | .tagTok tid arm c lo hi off len m =>
    s!"tag-tok[{refType top tid} {arm} {loc.cells.label "c." c} {fmtPosExpr loc lo} {fmtPosExpr loc hi} {off} {len} {fmtMemPerm loc m}]"
  | .base c lo hi => s!"base[{loc.cells.label "c." c} {fmtPosExpr loc lo} {fmtPosExpr loc hi}]"
  | .poolCap r p mode => s!"pool-cap[{fp r} {fmtReadPerm loc p} {fmtPoolMode mode}]"
  | .poolDead r => s!"pool-dead[{fp r}]"
  | .reclaim r ty c lo hi m =>
    s!"reclaim[{fp r} {fmtElemTy top fp ty} {loc.cells.label "c." c} {fmtPosExpr loc lo} {fmtPosExpr loc hi} {fmtMemPerm loc m}]"
  | .brand r => s!"brand[{loc.brands.label "~" r}]"
  | .packCap pid ps pv =>
    let psS := if ps.isEmpty then "" else " " ++ paren (ps.map fp)
    s!"pack-cap[{refPack top pid}{psS} {loc.packs.label "!" pv}]"
  | .stackTop d s => s!"stack-top[{d} {loc.stacks.label "s." s}]"
  | .stackFrame c lo hi prevD padB al sp sn =>
    s!"stack-frame[{loc.cells.label "c." c} {fmtPosExpr loc lo} {fmtPosExpr loc hi} {prevD} {padB} {al} {loc.stacks.label "s." sp} {loc.stacks.label "s." sn}]"
  | .effect e => s!"effect[{fmtEffectKind e}]"
  | .feat f => s!"feat[{fmtIsaFeat f}]"
  | .opaque oid tag s send =>
    s!"opaque[{oid} {tag} {fmtShareExpr loc s} {if send then "send" else "nosend"}]"
  | .atomic ty c lo hi s =>
    s!"atomic[{fmtAtomicTy top fp ty} {loc.cells.label "c." c} {fmtPosExpr loc lo} {fmtPosExpr loc hi} {fmtShareExpr loc s}]"
  | .threadHandle h fn σ =>
    let ss := fmtCallSubst loc σ
    s!"thread-handle[{loc.handles.label "^" h} {refFunc top fn}{if ss.isEmpty then "" else " " ++ ss}]"

private def fmtNomQuantRaw (q : NomQuant) : String :=
  let parts :=
    (q.cells.map fun c => s!"c{c}") ++
    (q.pools.map fun p => s!"${p}") ++
    (q.packs.map fun p => s!"!{p}") ++
    (q.handles.map fun h => s!"^{h}") ++
    (q.pos.map fun p => s!"'{p}")
  if parts.isEmpty then "" else brack parts

private def bindNomQuant (q : NomQuant) : PM String := do
  let cs ← q.cells.mapM bindCell
  let ps ← q.pools.mapM bindPool
  let ks ← q.packs.mapM bindPack
  let hs ← q.handles.mapM bindHandle
  let os ← q.pos.mapM bindPos
  let all := cs ++ ps ++ ks ++ hs ++ os
  return if all.isEmpty then "" else brack all

private def fmtFuncQuantRaw (q : FuncQuant) : String :=
  let fParts :=
    (q.forallNoms.cell.map fun x => s!"c{x}") ++
    (q.forallNoms.pool.map fun x => s!"${x}") ++
    (q.forallNoms.brand.map fun x => s!"~{x}") ++
    (q.forallNoms.pack.map fun x => s!"!{x}") ++
    (q.forallNoms.handle.map fun x => s!"^{x}") ++
    (q.forallNoms.stack.map fun x => s!"s{x}") ++
    (q.forallPos.map fun x => s!"'{x}") ++
    (q.forallShares.map fun x => s!"?{x}")
  let fS := if fParts.isEmpty then "" else "forall" ++ brack fParts
  let eS := let e := fmtNomQuantRaw q.existsQuant; if e.isEmpty then "" else "exists" ++ e
  space [fS, eS]

private def bindFuncQuant (q : FuncQuant) : PM String := do
  let fParts :=
    (← q.forallNoms.cell.mapM bindCell) ++
    (← q.forallNoms.pool.mapM bindPool) ++
    (← q.forallNoms.brand.mapM bindBrand) ++
    (← q.forallNoms.pack.mapM bindPack) ++
    (← q.forallNoms.handle.mapM bindHandle) ++
    (← q.forallNoms.stack.mapM bindStack) ++
    (← q.forallPos.mapM bindPos) ++
    (← q.forallShares.mapM bindShare)
  let fS := if fParts.isEmpty then "" else "forall" ++ brack fParts
  -- Return existentials are target indices (witnessed by `ret`), never local binders.
  let eS := let e := fmtNomQuantRaw q.existsQuant; if e.isEmpty then "" else "exists" ++ e
  return space [fS, eS]

private def fmtHexByte (b : UInt8) : String :=
  let d (n : Nat) : Char := if n < 10 then Char.ofNat (48 + n) else Char.ofNat (87 + n)
  String.ofList [d (b.toNat / 16), d (b.toNat % 16)]

private def fmtHexBytes (bs : List UInt8) : String :=
  "\"" ++ String.intercalate "" (bs.map fmtHexByte) ++ "\""

private def fmtHexString (s : String) : String :=
  fmtHexBytes s.toUTF8.data.toList

private def fmtUnOp : UnOp → String
  | .bnot w => s!"bnot.{fmtIntWidth w}" | .trunc w => s!"trunc.{fmtIntWidth w}"
  | .sext w => s!"sext.{fmtIntWidth w}" | .clz w => s!"clz.{fmtIntWidth w}"
  | .ctz w => s!"ctz.{fmtIntWidth w}" | .bswap w => s!"bswap.{fmtIntWidth w}"
  | .popcnt w => s!"popcnt.{fmtIntWidth w}"

private def fmtAluOp : AluOp → String
  | .add => "add" | .sub => "sub" | .mul => "mul" | .umulhi => "umulhi" | .smulhi => "smulhi"
  | .and => "and" | .or => "or" | .xor => "xor" | .shl => "shl" | .shr => "shr"
  | .sar => "sar" | .rol => "rol" | .ror => "ror" | .eq => "eq"
  | .lt => "lt" | .le => "le" | .slt => "slt" | .sle => "sle"

private def fmtSimdBinOp : SimdBinOp → String
  | .add => "add" | .sub => "sub" | .and => "and" | .or => "or" | .xor => "xor"
  | .umin => "umin" | .umax => "umax" | .smin => "smin" | .smax => "smax"
  | .eq => "eq" | .lt => "lt" | .slt => "slt" | .hadd => "hadd" | .mul => "mul"
  | .andnot => "andnot" | .uaddSat => "uaddSat" | .usubSat => "usubSat"
  | .saddSat => "saddSat" | .ssubSat => "ssubSat" | .umulhi => "umulhi" | .smulhi => "smulhi"

private def fmtSimdShiftOp : SimdShiftOp → String
  | .shl => "shl" | .shr => "shr" | .sar => "sar"

private def fmtSimdOp : SimdOp → String
  | .bin op sh => s!"simd.bin.{fmtSimdBinOp op}.{fmtSimdShape sh}"
  | .shift op sh => s!"simd.shift.{fmtSimdShiftOp op}.{fmtSimdShape sh}"
  | .splat sh => s!"simd.splat.{fmtSimdShape sh}"
  | .extract sh idx => s!"simd.extract.{fmtSimdShape sh}.{idx}"
  | .insert sh idx => s!"simd.insert.{fmtSimdShape sh}.{idx}"
  | .hsum sh => s!"simd.hsum.{fmtSimdShape sh}"
  | .bitcast a b => s!"simd.bitcast.{fmtSimdShape a}.{fmtSimdShape b}"
  | .permute w => s!"simd.permute.{fmtSimdWidth w}"
  | .alignr w imm => s!"simd.alignr.{fmtSimdWidth w}.{imm}"
  | .clmul w imm => s!"simd.clmul.{fmtSimdWidth w}.{imm}"
  | .bitmask sh => s!"simd.bitmask.{fmtSimdShape sh}"
  | .widen w lane s hi =>
    s!"simd.widen.{fmtSimdWidth w}.{fmtIntWidth lane}.{if s then "s" else "u"}.{if hi then "hi" else "lo"}"
  | .narrow w lane sat =>
    let s := match sat with | none => "wrap" | some true => "sat-s" | some false => "sat-u"
    s!"simd.narrow.{fmtSimdWidth w}.{fmtIntWidth lane}.{s}"
  | .dot4 w sb => s!"simd.dot4.{fmtSimdWidth w}.{if sb then "s" else "u"}"
  | .select w => s!"simd.select.{fmtSimdWidth w}"

private def fmtRail (left rail : String) : String :=
  if rail.isEmpty then left
  else if left.isEmpty then "# " ++ rail
  else left ++ "  # " ++ rail

private def fmtPure (op : PureOp) (args : List VReg) (dst : VReg) : PM String := do
  let as ← args.mapM useVal
  let d ← bindVal dst
  let aStr := joinSep " " as
  match op with
  | .const w v =>
    let lhs := if as.isEmpty then s!"const.{fmtIntWidth w} {v.toNat}" else s!"({aStr}) const.{fmtIntWidth w} {v.toNat}"
    return s!"{lhs} -> {d}"
  | .toWord => return s!"{aStr} to-word -> {d}"
  | .unop u => return s!"{aStr} {fmtUnOp u} -> {d}"
  | .alu a => return s!"{aStr} {fmtAluOp a} -> {d}"
  | .divNz isRem isSigned =>
    let nm := match isRem, isSigned with
      | false, false => "udiv-nz" | true, false => "urem-nz"
      | false, true => "sdiv-nz" | true, true => "srem-nz"
    return s!"{aStr} {nm} -> {d}"
  | .ptrAddr => return s!"{aStr} ptr-addr -> {d}"
  | .ptrEq => return s!"{aStr} ptr-eq -> {d}"
  | .select w => return s!"{aStr} select.{fmtIntWidth w} -> {d}"
  | .simd sop fcs =>
    let fcS ← fcs.mapM useCap
    let rail := if fcS.isEmpty then "" else joinSep " " fcS
    return fmtRail s!"{aStr} {fmtSimdOp sop} -> {d}" rail

private def fmtGhost (op : GhostOp) : PM String := do
  let c ← read
  let fp := fmtPoolRef c.loc
  match op with
  | .castPosVal dst eqR src sym =>
    let eqS ← useVal eqR; let srcS ← useVal src; let d ← bindVal dst
    return s!"{eqS} {srcS} {if sym then "cast-pos-val-sym" else "cast-pos-val"} -> {d}"
  | .castPosCap eqR sym inC outC =>
    let eqS ← useVal eqR; let iS ← useCap inC; let oS ← bindCap outC
    return fmtRail "" s!"{eqS} {iS} {if sym then "cast-pos-cap-sym" else "cast-pos-cap"} -> {oS}"
  | .alignWeaken dst src a =>
    let sS ← useVal src; let d ← bindVal dst
    return s!"{sS} align-weaken[{a}] -> {d}"
  | .alignStep dst alR lenR =>
    let aS ← useVal alR; let lS ← useVal lenR; let d ← bindVal dst
    return s!"{aS} {lS} align-step -> {d}"
  | .memSplit inC outLo outHi lenLo lenHi =>
    let iS ← useCap inC; let l1 ← useVal lenLo; let l2 ← useVal lenHi
    let o1 ← bindCap outLo; let o2 ← bindCap outHi
    return fmtRail "" s!"{iS} {l1} {l2} mem-split -> ({o1} {o2})"
  | .joinMem c1 c2 outC =>
    let s1 ← useCap c1; let s2 ← useCap c2; let o ← bindCap outC
    return fmtRail "" s!"{s1} {s2} join-mem -> {o}"
  | .splitCap inC o1 o2 s1 s2 =>
    let iS ← useCap inC; let d1 ← bindCap o1; let d2 ← bindCap o2
    return fmtRail "" s!"{iS} split-cap[{fmtShareExpr c.loc s1} {fmtShareExpr c.loc s2}] -> ({d1} {d2})"
  | .joinCap c1 c2 outC =>
    let s1 ← useCap c1; let s2 ← useCap c2; let o ← bindCap outC
    return fmtRail "" s!"{s1} {s2} join-cap -> {o}"
  | .dupImm inC o1 o2 =>
    let iS ← useCap inC; let d1 ← bindCap o1; let d2 ← bindCap o2
    return fmtRail "" s!"{iS} dup-imm -> ({d1} {d2})"
  | .dropImm inC => return fmtRail "" s!"{← useCap inC} drop-imm"
  | .splitFields inC one outF outP =>
    let iS ← useCap inC; let oneS ← useVal one
    let fs ← outF.mapM bindCap; let ps ← outP.mapM bindCap
    return fmtRail "" s!"{iS} {oneS} split-fields -> {paren fs} {paren ps}"
  | .joinFields tid cell m inF inP one outC pools =>
    let fs ← inF.mapM useCap; let ps ← inP.mapM useCap; let oneS ← useVal one
    let o ← bindCap outC
    let plS := if pools.isEmpty then "" else " " ++ brack (pools.map fp)
    return fmtRail "" s!"{paren fs} {paren ps} {oneS} join-fields[{refType c.top tid} {← useCell cell} {fmtMemPerm c.loc m}{plS}] -> {o}"
  | .splitUninitVariant tid arm inC one outTag outF outP =>
    let iS ← useCap inC; let oneS ← useVal one
    let tS ← bindCap outTag; let fs ← outF.mapM bindCap; let ps ← outP.mapM bindCap
    return fmtRail "" s!"{iS} {oneS} split-uninit-variant[{refType c.top tid} {arm}] -> {tS} {paren fs} {paren ps}"
  | .dropTag inT outT =>
    let iS ← useCap inT; let oS ← bindCap outT
    return fmtRail "" s!"{iS} drop-tag -> {oS}"
  | .joinVariant tid arm cell m inT inF inP one outC pools =>
    let tS ← useCap inT; let fs ← inF.mapM useCap; let ps ← inP.mapM useCap
    let oneS ← useVal one; let o ← bindCap outC
    let plS := if pools.isEmpty then "" else " " ++ brack (pools.map fp)
    return fmtRail "" s!"{tS} {paren fs} {paren ps} {oneS} join-variant[{refType c.top tid} {arm} {← useCell cell} {fmtMemPerm c.loc m}{plS}] -> {o}"
  | .padUninit inC outC =>
    let iS ← useCap inC; let oS ← bindCap outC
    return fmtRail "" s!"{iS} pad-uninit -> {oS}"
  | .uninitPad inC outC m =>
    let iS ← useCap inC; let oS ← bindCap outC
    return fmtRail "" s!"{iS} uninit-pad[{fmtMemPerm c.loc m}] -> {oS}"
  | .dropMem inC outC =>
    let iS ← useCap inC; let oS ← bindCap outC
    return fmtRail "" s!"{iS} drop-mem -> {oS}"
  | .emptyMem toShare inC outC =>
    let iS ← useCap inC; let oS ← bindCap outC
    return fmtRail "" s!"{iS} {if toShare then "empty-mem-share" else "empty-mem-uninit"} -> {oS}"
  | .castMem ty dstPtr ptr alR lenR inC outC =>
    let pS ← useVal ptr; let aS ← useVal alR; let lS ← useVal lenR
    let d ← bindVal dstPtr
    let iS ← useCap inC; let oS ← bindCap outC
    return fmtRail s!"{pS} {aS} {lS} cast-mem[{fmtElemTy c.top fp ty}] -> {d}" s!"{iS} -> {oS}"
  | .uncastMem dstPtr ptr caps =>
    let pS ← useVal ptr; let d ← bindVal dstPtr
    match caps with
    | none => return s!"{pS} uncast-mem -> {d}"
    | some (i, o) =>
      let iS ← useCap i; let oS ← bindCap o
      return fmtRail s!"{pS} uncast-mem -> {d}" s!"{iS} -> {oS}"
  | .brandNew r outC =>
    let bS ← bindBrand r; let oS ← bindCap outC
    return fmtRail "" s!"brand-new {bS} -> {oS}"
  | .dropBrand cv => return fmtRail "" s!"{← useCap cv} drop-brand"
  | .poolNew r outC mode =>
    let rS ← bindPool r; let oS ← bindCap outC
    return fmtRail "" s!"pool-new {rS} {fmtPoolMode mode} -> {oS}"
  | .staticCap outC => return fmtRail "" s!"static-cap -> {← bindCap outC}"
  | .deposit dstPtr poolC ptr memC outRec =>
    let pS ← useVal ptr; let d ← bindVal dstPtr
    let plS ← useCap poolC; let mS ← useCap memC; let rS ← bindCap outRec
    return fmtRail s!"{pS} deposit -> {d}" s!"{plS} {mS} -> {rS}"
  | .reclaimUninit poolC memC outRec =>
    let plS ← useCap poolC; let mS ← useCap memC; let rS ← bindCap outRec
    return fmtRail "" s!"{plS} {mS} reclaim-uninit -> {rS}"
  | .joinReclaim c1 c2 outC =>
    let s1 ← useCap c1; let s2 ← useCap c2; let o ← bindCap outC
    return fmtRail "" s!"{s1} {s2} join-reclaim -> {o}"
  | .reclaimSplit inC o1 o2 l1 l2 =>
    let iS ← useCap inC; let v1 ← useVal l1; let v2 ← useVal l2
    let d1 ← bindCap o1; let d2 ← bindCap o2
    return fmtRail "" s!"{iS} {v1} {v2} reclaim-split -> ({d1} {d2})"
  | .poolDestroy poolC outD =>
    let pS ← useCap poolC; let dS ← bindCap outD
    return fmtRail "" s!"{pS} pool-destroy -> {dS}"
  | .redeem deadC recC outM =>
    let dS ← useCap deadC; let rS ← useCap recC; let oS ← bindCap outM
    return fmtRail "" s!"{dS} {rS} redeem -> {oS}"
  | .promoteAtomic ptr one src tgt dst =>
    let pS ← useVal ptr; let oS ← useVal one
    let sS ← useCap src
    let tS ← match tgt with | none => pure "" | some t => pure s!"pool({← useCap t})"
    let dS ← bindCap dst
    return fmtRail "" (space [pS, oS, sS, tS, "promote-atomic", "->", dS])
  | .demoteAtomic ptr one src tgt dst =>
    let pS ← useVal ptr; let oS ← useVal one
    let sS ← useCap src
    let tS ← match tgt with | none => pure "" | some t => pure s!"pool({← useCap t})"
    let dS ← bindCap dst
    return fmtRail "" (space [pS, oS, sS, tS, "demote-atomic", "->", dS])

private def fmtOptPackBind (op : Option (PackVar × Option CapVar)) : PM String := do
  match op with
  | none => return ""
  | some (pv, none) => return s!"pack({← bindPack pv})"
  | some (pv, some cv) => return s!"pack({← bindPack pv} {← bindCap cv})"

private def fmtMem (op : MemOp) : PM String := do
  let c ← read
  let fp := fmtPoolRef c.loc
  match op with
  | .load ptr one cap tgtPools featCap dsts outPack =>
    let pS ← useVal ptr; let oS ← useVal one
    let ds ← dsts.mapM bindVal
    let cS ← useCap cap
    let tS ← if tgtPools.isEmpty then pure "" else pure ("pools" ++ paren (← tgtPools.mapM useCap))
    let fS ← match featCap with | none => pure "" | some f => pure s!"feat({← useCap f})"
    let pkS ← fmtOptPackBind outPack
    return fmtRail s!"{pS} {oS} load -> {paren ds}" (space [cS, tS, fS, pkS])
  | .store ptr one cap tgtPools featCap vals =>
    let pS ← useVal ptr; let oS ← useVal one; let vs ← vals.mapM useVal
    let cS ← useCap cap
    let tS ← if tgtPools.isEmpty then pure "" else pure ("pools" ++ paren (← tgtPools.mapM useCap))
    let fS ← match featCap with | none => pure "" | some f => pure s!"feat({← useCap f})"
    return fmtRail s!"{pS} {oS} {paren vs} store" (space [cS, tS, fS])
  | .put ptr one inC outC tgtPools featCap vals inPack =>
    let pS ← useVal ptr; let oS ← useVal one; let vs ← vals.mapM useVal
    let iS ← useCap inC; let ocS ← bindCap outC
    let tS ← if tgtPools.isEmpty then pure "" else pure ("pools" ++ paren (← tgtPools.mapM useCap))
    let fS ← match featCap with | none => pure "" | some f => pure s!"feat({← useCap f})"
    let pkS ← match inPack with | none => pure "" | some k => pure s!"pack({← useCap k})"
    return fmtRail s!"{pS} {oS} {paren vs} put" (space [iS, "->", ocS, tS, fS, pkS])
  | .take ptr one inC outC tgtPools featCap dsts outPack =>
    let pS ← useVal ptr; let oS ← useVal one
    let ds ← dsts.mapM bindVal
    let iS ← useCap inC; let ocS ← bindCap outC
    let tS ← if tgtPools.isEmpty then pure "" else pure ("pools" ++ paren (← tgtPools.mapM useCap))
    let fS ← match featCap with | none => pure "" | some f => pure s!"feat({← useCap f})"
    let pkS ← fmtOptPackBind outPack
    return fmtRail s!"{pS} {oS} take -> {paren ds}" (space [iS, "->", ocS, tS, fS, pkS])
  | .putTag tid arm ptr one inT outT =>
    let pS ← useVal ptr; let oS ← useVal one
    let iS ← useCap inT; let ocS ← bindCap outT
    return fmtRail s!"{pS} {oS} put-tag[{refType c.top tid} {arm}]" s!"{iS} -> {ocS}"
  | .mkPack pid pools arm pv wits tagDst slotDsts capDst valArgs zeroWits capArgs =>
    let vAs ← valArgs.mapM useVal; let zAs ← zeroWits.mapM useVal
    let pvS ← bindPack pv
    let tDst ← match tagDst with | none => pure "" | some t => pure s!"tag({← bindVal t})"
    let sDsts ← slotDsts.mapM bindVal
    let cAs ← capArgs.mapM useCap
    let cDst ← match capDst with | none => pure "" | some k => pure s!"-> {← bindCap k}"
    let plS := if pools.isEmpty then "" else " " ++ brack (pools.map fp)
    let wS := fmtExistsWits c.loc wits
    let left := space [paren vAs, if zAs.isEmpty then "" else "zero" ++ paren zAs,
      s!"mk-pack[{refPack c.top pid} {arm}{plS}]", pvS, wS, "->", tDst, paren sDsts]
    let rail := if cAs.isEmpty && cDst.isEmpty then "" else space [paren cAs, cDst]
    return fmtRail left rail
  | .openPack pid pools pv binders slotSrcs capSrc valDsts zeroWits capDsts =>
    let sSs ← slotSrcs.mapM useVal
    let pvS ← usePack pv
    let bS ← bindNomQuant binders
    let vDs ← valDsts.mapM bindVal; let zDs ← zeroWits.mapM bindVal
    let cS ← match capSrc with | none => pure "" | some k => useCap k
    let cDs ← capDsts.mapM bindCap
    let plS := if pools.isEmpty then "" else " " ++ brack (pools.map fp)
    let left := space [paren sSs, s!"open-pack[{refPack c.top pid}{plS}]", pvS,
      if bS.isEmpty then "" else "exists" ++ bS, "->", paren vDs,
      if zDs.isEmpty then "" else "zero" ++ paren zDs]
    let rail := if cS.isEmpty && cDs.isEmpty then "" else space [cS, "->", paren cDs]
    return fmtRail left rail
  | .splitCut d1 d2 mid cutR lenR =>
    let cS ← useVal cutR; let lS ← useVal lenR
    let mS ← bindPos mid; let o1 ← bindVal d1; let o2 ← bindVal d2
    return s!"{cS} {lS} split-cut -> ({mS} {o1} {o2})"
  | .splitIdxPos dPre dOne dPost i0 i1 idxR lenR =>
    let iS ← useVal idxR; let lS ← useVal lenR
    let p0 ← bindPos i0; let p1 ← bindPos i1
    let o1 ← bindVal dPre; let o2 ← bindVal dOne; let o3 ← bindVal dPost
    return s!"{iS} {lS} split-idx-pos -> ({p0} {p1} {o1} {o2} {o3})"
  | .lenJoin dst l1 l2 =>
    let s1 ← useVal l1; let s2 ← useVal l2; let d ← bindVal dst
    return s!"{s1} {s2} len-join -> {d}"
  | .lenBytes dst st lenR =>
    let lS ← useVal lenR; let d ← bindVal dst
    return s!"{lS} len-bytes[{st}] -> {d}"
  | .oneLen dst oneR =>
    let oS ← useVal oneR; let d ← bindVal dst
    return s!"{oS} one-len -> {d}"
  | .zeroLen dst st anchorR useHi =>
    let aS ← useVal anchorR; let d ← bindVal dst
    return s!"{aS} zero-len[{st} {if useHi then "hi" else "lo"}] -> {d}"
  | .ptrSplit dLo dHi st ptr l1 l2 =>
    let pS ← useVal ptr; let s1 ← useVal l1; let s2 ← useVal l2
    let o1 ← bindVal dLo; let o2 ← bindVal dHi
    return s!"{pS} {s1} {s2} ptr-split[{st}] -> ({o1} {o2})"
  | .ptrJoin dst p1 p2 =>
    let s1 ← useVal p1; let s2 ← useVal p2; let d ← bindVal dst
    return s!"{s1} {s2} ptr-join -> {d}"
  | .ptrField dP dO tid arm fld ptr one =>
    let pS ← useVal ptr; let oS ← useVal one
    let o1 ← bindVal dP; let o2 ← bindVal dO
    return s!"{pS} {oS} ptr-field[{refType c.top tid} {arm} {fld}] -> ({o1} {o2})"
  | .pushStack bytes al cell lo hi sNext dLen dPtr dAl inT outT outF outM =>
    let cS ← bindCell cell; let loS ← bindPos lo; let hiS ← bindPos hi; let sS ← bindStack sNext
    let lS ← bindVal dLen; let pS ← bindVal dPtr; let aS ← bindVal dAl
    let itS ← useCap inT; let otS ← bindCap outT; let ofS ← bindCap outF; let omS ← bindCap outM
    return fmtRail s!"push-stack[{bytes} {al}] -> ({cS} {loS} {hiS} {sS} {lS} {pS} {aS})"
      s!"{itS} -> ({otS} {ofS} {omS})"
  | .popStack ptr inT inF inM outT =>
    let pS ← useVal ptr
    let itS ← useCap inT; let ifS ← useCap inF; let imS ← useCap inM; let otS ← bindCap outT
    return fmtRail s!"{pS} pop-stack" s!"{itS} {ifS} {imS} -> {otS}"
  | .freeCell ptr baseC memC =>
    let pS ← useVal ptr; let bS ← useCap baseC; let mS ← useCap memC
    return fmtRail s!"{pS} free-cell" s!"{bS} {mS}"
  | .staticPtr dP dL lo hi sid =>
    let loS ← bindPos lo; let hiS ← bindPos hi; let pS ← bindVal dP; let lS ← bindVal dL
    return s!"static-ptr[{refStatic c.top sid}] -> ({loS} {hiS} {pS} {lS})"
  | .mkFnPtr dst fid sid =>
    let d ← bindVal dst
    return s!"mk-fn-ptr[{refFunc c.top fid} {refSig c.top sid}] -> {d}"
  | .mkClosure dst sid env p one poolC extra =>
    let pS ← useVal p; let oS ← useVal one; let d ← bindVal dst; let plS ← useCap poolC
    let ex := if extra.isEmpty then "" else " " ++ joinSep " " (extra.map fun (r, i) => s!"{fp r}:{i}")
    return fmtRail s!"{pS} {oS} mk-closure[{refSig c.top sid} {env}{ex}] -> {d}" plS

private def fmtEffect (op : EffectOp) : PM String := do
  let c ← read
  let fp := fmtPoolRef c.loc
  match op with
  | .ioEmit v ioC => return fmtRail s!"{← useVal v} io-emit" (← useCap ioC)
  | .mmioLoad dst w addr mmioC =>
    let aS ← useVal addr; let d ← bindVal dst; let mS ← useCap mmioC
    return fmtRail s!"{aS} mmio-load.{fmtIntWidth w} -> {d}" mS
  | .mmioStore w addr v mmioC =>
    let aS ← useVal addr; let vS ← useVal v; let mS ← useCap mmioC
    return fmtRail s!"{aS} {vS} mmio-store.{fmtIntWidth w}" mS
  | .atomicLoad ty ord sc ptr one cap syncC tgt feat dsts outPack =>
    let pS ← useVal ptr; let oS ← useVal one; let ds ← dsts.mapM bindVal
    let cS ← useCap cap; let sS ← useCap syncC
    let tS ← match tgt with | none => pure "" | some k => pure s!"pool({← useCap k})"
    let fS ← match feat with | none => pure "" | some k => pure s!"feat({← useCap k})"
    let pkS ← match outPack with | none => pure "" | some pv => pure s!"pack({← bindPack pv})"
    return fmtRail s!"{pS} {oS} atomic-load[{fmtAtomicTy c.top fp ty} {fmtSyncOrder ord} {fmtSyncScope sc}] -> {paren ds}"
      (space [cS, sS, tS, fS, pkS])
  | .atomicStore ty ord sc ptr one vals cap syncC tgt feat =>
    let pS ← useVal ptr; let oS ← useVal one; let vs ← vals.mapM useVal
    let cS ← useCap cap; let sS ← useCap syncC
    let tS ← match tgt with | none => pure "" | some k => pure s!"pool({← useCap k})"
    let fS ← match feat with | none => pure "" | some k => pure s!"feat({← useCap k})"
    return fmtRail s!"{pS} {oS} {paren vs} atomic-store[{fmtAtomicTy c.top fp ty} {fmtSyncOrder ord} {fmtSyncScope sc}]"
      (space [cS, sS, tS, fS])
  | .atomicRmw rmw w ord sc ptr one v dstOld cap syncC =>
    let pS ← useVal ptr; let oS ← useVal one; let vS ← useVal v
    let dS ← match dstOld with | none => pure "" | some d => pure s!"-> {← bindVal d}"
    let cS ← useCap cap; let sS ← useCap syncC
    return fmtRail (space [pS, oS, vS, s!"atomic-rmw[{fmtAtomicRmw rmw} {fmtIntWidth w} {fmtSyncOrder ord} {fmtSyncScope sc}]", dS])
      s!"{cS} {sS}"
  | .atomicCas ty weak succ fail sc ptr one exp des dstOld dstOk cap syncC tgt feat outPack =>
    let pS ← useVal ptr; let oS ← useVal one
    let eS ← exp.mapM useVal; let dS ← des.mapM useVal
    let oldS ← dstOld.mapM bindVal; let okS ← bindVal dstOk
    let cS ← useCap cap; let sS ← useCap syncC
    let tS ← match tgt with | none => pure "" | some k => pure s!"pool({← useCap k})"
    let fS ← match feat with | none => pure "" | some k => pure s!"feat({← useCap k})"
    let pkS ← match outPack with | none => pure "" | some pv => pure s!"pack({← bindPack pv})"
    let wk := if weak then "weak" else "strong"
    return fmtRail s!"{pS} {oS} {paren eS} {paren dS} atomic-cas[{fmtAtomicTy c.top fp ty} {wk} {fmtSyncOrder succ} {fmtSyncOrder fail} {fmtSyncScope sc}] -> {paren oldS} {okS}"
      (space [cS, sS, tS, fS, pkS])
  | .fence k syncC srcs dsts =>
    let sS ← useCap syncC
    if srcs.isEmpty && dsts.isEmpty then
      return fmtRail s!"fence[{fmtFenceKind k}]" sS
    else
      let us ← srcs.mapM useVal; let ds ← dsts.mapM bindVal
      return fmtRail s!"{paren us} fence[{fmtFenceKind k}] -> {paren ds}" sS
  | .atomicWaitEq w ptr one exp cap syncC =>
    let pS ← useVal ptr; let oS ← useVal one; let eS ← useVal exp
    let cS ← useCap cap; let sS ← useCap syncC
    return fmtRail s!"{pS} {oS} {eS} atomic-wait-eq[{fmtIntWidth w}]" s!"{cS} {sS}"
  | .cpuRelax syncC => return fmtRail "cpu-relax" (← useCap syncC)

private def fmtInstr : Instr → PM String
  | .pure op args dst => fmtPure op args dst
  | .ghost op => fmtGhost op
  | .mem op => fmtMem op
  | .effect op => fmtEffect op

private def fmtTarget : CallTarget → PM String
  | .direct fn => return refFunc (← read).top fn
  | .indirect r => return s!"indirect({← useVal r})"
  | .closure r => return s!"closure({← useVal r})"
  | .extern id => return refExtern (← read).top id

private def fmtValPort (p : VReg × ValTy PoolRef) : PM String := do
  let c ← read
  let v ← bindVal p.1
  return s!"{v}:{fmtValTy c.top c.loc (fmtPoolRef c.loc) p.2}"

private def fmtCapPort (p : CapVar × CapTy PoolRef) : PM String := do
  let c ← read
  let k ← bindCap p.1
  return s!"{k}:{fmtCapTy c.top c.loc (fmtPoolRef c.loc) p.2}"

private def fmtBranchHead (cond : NarrowCond) : PM String := do
  let c ← read
  match cond with
  | .brSwitch r n => return s!"{← useVal r} br-switch[{n}]"
  | .brNz r _ => return s!"{← useVal r} br-nz"
  | .brLt v l _ => return s!"{← useVal v} {← useVal l} br-lt"
  | .brLe v l _ => return s!"{← useVal v} {← useVal l} br-le"
  | .brUnconsLen l .. => return s!"{← useVal l} br-uncons-len"
  | .brTakeBytes l k .. => return s!"{← useVal l} br-take-bytes[{k}]"
  | .brLtIdx i j l .. => return s!"{← useVal i} {← useVal j} {← useVal l} br-lt-idx"
  | .brAdj p1 l1 p2 _ => return s!"{← useVal p1} {← useVal l1} {← useVal p2} br-adj"
  | .brAligned p a _ => return s!"{← useVal p} br-aligned[{a}]"
  | .brDivLen l st _ => return s!"{← useVal l} br-div-len[{st}]"
  | .brPoolCastPod ty p l .. =>
    return s!"{← useVal p} {← useVal l} br-pool-cast-pod[{fmtElemTy c.top (fmtPoolRef c.loc) ty}]"
  | .brAllocCell b al minA .. => return s!"{← useVal b} {← useVal al} br-alloc-cell[{minA}]"
  | .brMatch tid p one cap specs =>
    let tag := match specs with | .cell _ => "br-match.cell" | .pool _ => "br-match.pool"
    return fmtRail s!"{← useVal p} {← useVal one} {tag}[{refType c.top tid}]" (← useCap cap)
  | .brOpenPack pid pools pv tagSrc slotSrcs capSrc _ =>
    let tS ← match tagSrc with | none => pure "" | some r => pure s!"tag({← useVal r})"
    let sSs ← slotSrcs.mapM useVal
    let pvS ← usePack pv
    let cS ← match capSrc with | none => pure "" | some k => useCap k
    let plS := if pools.isEmpty then "" else " " ++ brack (pools.map (fmtPoolRef c.loc))
    return fmtRail (space [tS, paren sSs, s!"br-open-pack[{refPack c.top pid}{plS}]", pvS]) cS
  | .brSpawn fn argVs argCs syncC _ _ _ σ =>
    let vs ← argVs.mapM useVal
    let cs ← argCs.mapM useCap
    let sS ← useCap syncC
    let subS := fmtCallSubst c.loc σ
    return fmtRail (space [paren vs, s!"br-spawn[{refFunc c.top fn}]", subS]) (space [paren cs, sS])
  | .brHasFeat f _ => return s!"br-has-feat[{fmtIsaFeat f}]"

private def fmtBranchArmBind (cond : NarrowCond) (i : Nat) : PM String := do
  match cond, i with
  | .brNz _ d, 0 | .brLt _ _ d, 0 | .brLe _ _ d, 0 | .brAdj _ _ _ d, 0
  | .brAligned _ _ d, 0 | .brDivLen _ _ d, 0 =>
    return s!"({← bindVal d})"
  | .brUnconsLen _ _ dEq _ _, 0 => return s!"({← bindVal dEq})"
  | .brUnconsLen _ mid _ dOne dTail, 1 =>
    return s!"({← bindPos mid} {← bindVal dOne} {← bindVal dTail})"
  | .brTakeBytes _ _ mid dOne dTail, 0 =>
    return s!"({← bindPos mid} {← bindVal dOne} {← bindVal dTail})"
  | .brLtIdx _ _ _ p0 p1 dPre dOne dPost dRem, 0 =>
    return s!"({← bindPos p0} {← bindPos p1} {← bindVal dPre} {← bindVal dOne} {← bindVal dPost} {← bindVal dRem})"
  | .brPoolCastPod _ _ _ dP dL, 0 =>
    return s!"({← bindVal dP} {← bindVal dL})"
  | .brAllocCell _ _ _ cell lo hi dL dP dA mC bC, 0 =>
    return s!"({← bindCell cell} {← bindPos lo} {← bindPos hi} {← bindVal dL} {← bindVal dP} {← bindVal dA} | {← bindCap mC} {← bindCap bC})"
  | .brMatch _ _ _ _ (.cell arms), idx =>
    match arms[idx]? with
    | none => return ""
    | some a =>
      let tS ← bindCap a.outTag
      let fs ← a.outFields.mapM bindCap
      let ps ← a.outPads.mapM bindCap
      return s!"(| {tS} {paren fs} {paren ps})"
  | .brMatch _ _ _ _ (.pool arms), idx =>
    match arms[idx]? with
    | none => return ""
    | some a =>
      let ps ← a.mapM fun (dp, d1) => return s!"{← bindVal dp}:{← bindVal d1}"
      return paren ps
  | .brOpenPack _ _ _ _ _ _ specs, idx =>
    match specs[idx]? with
    | none => return ""
    | some sp =>
      let bS ← bindNomQuant sp.binders
      let vs ← sp.valDsts.mapM bindVal
      let zs ← sp.zeroWitDsts.mapM bindVal
      let cs ← sp.capDsts.mapM bindCap
      return paren [if bS.isEmpty then "[]" else bS, paren vs, paren zs, "|", paren cs]
  | .brSpawn _ _ _ _ hVar dstId handle _, 0 =>
    return s!"({← bindHandle hVar} {← bindVal dstId} | {← bindCap handle})"
  | .brHasFeat _ dstC, 0 =>
    return s!"(| {← bindCap dstC})"
  | _, _ => return ""

private partial def fmtExpr (d : Nat) (e : Expr) : PM (List String) := do
  let ind := indentStr d
  let c ← read
  match e with
  | .step i next =>
    let line ← fmtInstr i
    let rest ← fmtExpr d next
    return (ind ++ line) :: rest
  | .call target args caps outVals outCaps σ fresh next =>
    let aS ← args.mapM useVal
    let tS ← fmtTarget target
    let subS := fmtCallSubst c.loc σ
    let frS ← bindNomQuant fresh
    let ovS ← outVals.mapM bindVal
    let cS ← caps.mapM useCap
    let ocS ← outCaps.mapM bindCap
    let left := space [paren aS, "call", tS, subS,
      if frS.isEmpty then "" else "fresh" ++ frS, "->", paren ovS]
    let rail := if cS.isEmpty && ocS.isEmpty then "" else s!"{paren cS} -> {paren ocS}"
    let rest ← fmtExpr d next
    return (ind ++ fmtRail left rail) :: rest
  | .threadJoin tid handle outVals outCaps fresh next =>
    let tS ← useVal tid
    let frS ← bindNomQuant fresh
    let ovS ← outVals.mapM bindVal
    let hS ← useCap handle
    let ocS ← outCaps.mapM bindCap
    let left := space [tS, "thread-join",
      if frS.isEmpty then "" else "fresh" ++ frS, "->", paren ovS]
    let rail := s!"{hS} -> {paren ocS}"
    let rest ← fmtExpr d next
    return (ind ++ fmtRail left rail) :: rest
  | .jp j pVals pCaps ex joinBody cont =>
    let jS ← bindJoin j
    let exS ← bindNomQuant ex
    let pvS ← pVals.mapM fmtValPort
    let pcS ← pCaps.mapM fmtCapPort
    let hd := fmtRail (space ["jp", jS, if exS.isEmpty then "" else "exists" ++ exS, paren pvS])
      (if pcS.isEmpty then "" else paren pcS)
    let jb ← fmtExpr (d + 1) joinBody
    let ct ← fmtExpr (d + 1) cont
    return [ind ++ hd] ++ jb ++ [ind ++ "in"] ++ ct ++ [ind ++ "end-jp"]
  | .loop initVs initCs initWits pVals pCaps ex body =>
    let ivS ← initVs.mapM useVal
    let icS ← initCs.mapM useCap
    let wS := fmtExistsWits c.loc initWits
    let exS ← bindNomQuant ex
    let pvS ← pVals.mapM fmtValPort
    let pcS ← pCaps.mapM fmtCapPort
    let left := space [paren ivS, "loop", if exS.isEmpty then "" else "exists" ++ exS, wS, paren pvS]
    let rail := if icS.isEmpty && pcS.isEmpty then "" else s!"{paren icS} -> {paren pcS}"
    let bd ← fmtExpr (d + 1) body
    return [ind ++ fmtRail left rail] ++ bd ++ [ind ++ "end-loop"]
  | .branch cond arms =>
    let hd ← fmtBranchHead cond
    let mut lines := [ind ++ hd]
    for i in [:arms.length] do
      let b ← fmtBranchArmBind cond i
      let armHd := if b.isEmpty then s!"case {i} =>" else s!"case {i} {b} =>"
      lines := lines ++ [indentStr (d + 1) ++ armHd]
      if let some arm := arms[i]? then
        lines := lines ++ (← fmtExpr (d + 2) arm)
    return lines ++ [ind ++ "end-branch"]
  | .jmp j argVs argCs wits =>
    let jS ← useJoin j; let avS ← argVs.mapM useVal; let acS ← argCs.mapM useCap
    let wS := fmtExistsWits c.loc wits
    let left := space [paren avS, "jmp", jS, wS]
    let rail := if acS.isEmpty then "" else paren acS
    return [ind ++ fmtRail left rail]
  | .contLoop nextVs nextCs wits =>
    let nvS ← nextVs.mapM useVal; let ncS ← nextCs.mapM useCap
    let wS := fmtExistsWits c.loc wits
    let left := space [paren nvS, "cont-loop", wS]
    let rail := if ncS.isEmpty then "" else paren ncS
    return [ind ++ fmtRail left rail]
  | .tailCall target args caps σ wits =>
    let aS ← args.mapM useVal; let tS ← fmtTarget target; let cS ← caps.mapM useCap
    let subS := fmtCallSubst c.loc σ; let wS := fmtExistsWits c.loc wits
    let left := space [paren aS, "tail-call", tS, subS, wS]
    let rail := if cS.isEmpty then "" else paren cS
    return [ind ++ fmtRail left rail]
  | .ret vals caps wits =>
    let vS ← vals.mapM useVal; let cS ← caps.mapM useCap
    let wS := fmtExistsWits c.loc wits
    let left := space [paren vS, "ret", wS]
    let rail := if cS.isEmpty then "" else paren cS
    return [ind ++ fmtRail left rail]
  | .exit code exitC =>
    return [ind ++ fmtRail s!"{← useVal code} exit" (← useCap exitC)]
  | .trap tauC =>
    return [ind ++ fmtRail "trap" (← useCap tauC)]

private def fmtFuncSig (top : TopTables) (s : FuncSig) : String :=
  let loc : LocalTables := LocalTables.ofFunc {}
  let fp := fmtPoolRef loc
  let qS := fmtFuncQuantRaw s.quant
  let pv := paren (s.paramVals.map (fmtValTy top loc fp))
  let rv := paren (s.retVals.map (fmtValTy top loc fp))
  let pc := paren (s.paramCaps.map (fmtCapTy top loc fp))
  let rc := paren (s.retCaps.map (fmtCapTy top loc fp))
  let left := space [qS, pv, "->", rv]
  let rail := if s.paramCaps.isEmpty && s.retCaps.isEmpty then "" else s!"{pc} -> {rc}"
  fmtRail left rail

private def fmtSchemaEntry (top : TopTables) (tid : TypeId) (cl : ContainerLayout) (next : Nat) :
    List String × Nat :=
  let (lbl, next') := bindTop top.types "T." tid next
  let hd := s!"type {lbl} size {cl.byteSize} align {cl.align} disc {fmtDiscSpec cl.disc} pools {cl.poolArity}"
  let armLines := cl.arms.map fun arm =>
    let fs := arm.fields.map fun f => s!"{f.off}:{fmtElemTy top fmtDeclPool f.ty}"
    let ps := arm.pads.map fun (o, l) => s!"{o}+{l}"
    s!"  arm fields {paren fs} pads {paren ps}"
  ([hd] ++ armLines ++ ["end-type"], next')

private def fmtPackEntry (top : TopTables) (pid : PackId) (pd : PackDecl) (next : Nat) :
    List String × Nat :=
  let (lbl, next') := bindTop top.packs "P." pid next
  let loc : LocalTables := LocalTables.ofFunc {}
  let hd := s!"pack {lbl} pools {pd.poolArity} slots {pd.slotCount} disc {fmtPackDisc pd.disc} {if pd.isSend then "send" else "nosend"} {if pd.isSync then "sync" else "nosync"}"
  let armLines := pd.arms.map fun arm =>
    let exS := let e := fmtNomQuantRaw arm.existsQuant; if e.isEmpty then "" else "exists" ++ e
    let vs := paren (arm.valTypes.map (fmtValTy top loc fmtPackPool))
    let zs := if arm.zeroValWits.isEmpty then "" else "zero" ++ paren (arm.zeroValWits.map (fmtValTy top loc fmtPackPool))
    let cs := if arm.hiddenCaps.isEmpty then "" else paren (arm.hiddenCaps.map (fmtCapTy top loc fmtPackPool))
    "  " ++ fmtRail (space ["arm", exS, vs, zs]) cs
  ([hd] ++ armLines ++ ["end-pack"], next')

private def fmtFunc (top : TopTables) (dn : DebugNames) (f : Func) (next : Nat) :
    List String × Nat :=
  let (lbl, next') := bindTop top.funcs "&" f.id next
  let fnRaw := dn.funcNames f.id
  -- Implicit entry `stackTop 0 0` occupies CapVar `f.paramCaps.length` and has no explicit binder.
  let fnClean := { fnRaw with caps := fnRaw.caps.filter fun p => p.1 != f.paramCaps.length }
  let loc := LocalTables.ofFunc fnClean
  let ctx : PrintCtx := { top, loc }
  let action : PM (List String) := do
    let qS ← bindFuncQuant f.quant
    let pvS ← f.paramVals.mapM fmtValPort
    let pcS ← f.paramCaps.mapM fmtCapPort
    -- Account for implicit `stackTop 0 0` occupying the slot right after `paramCaps`.
    modify fun s => { s with nextCap := max s.nextCap (f.paramCaps.length + 1) }
    let fp := fmtPoolRef loc
    let rvS := f.retVals.map (fmtValTy top loc fp)
    let rcS := f.retCaps.map (fmtCapTy top loc fp)
    let bodyLines ← fmtExpr 1 f.body
    let st ← get
    let countsS :=
      if st.nextVal == f.numVals && st.nextCap == f.numCaps && st.nextPack == f.numPacks then ""
      else s!"counts({f.numVals} {f.numCaps} {f.numPacks})"
    let left := space ["fn", fmtCallConv f.cc, lbl, qS, paren pvS, "->", paren rvS, countsS]
    let rail := if f.paramCaps.isEmpty && f.retCaps.isEmpty then "" else s!"{paren pcS} -> {paren rcS}"
    return [fmtRail left rail] ++ bodyLines ++ ["end-fn"]
  let (lines, _) := (action.run ctx).run {}
  (lines, next')

private def fmtStaticReloc (top : TopTables) : StaticReloc → String
  | .fnPtr off fid => s!"fn-ptr({off} {refFunc top fid})"
  | .staticPtr off sid boff => s!"static-ptr({off} {refStatic top sid} {boff})"

private def fmtStatic (top : TopTables) (s : StaticDecl) (next : Nat) : String × Nat :=
  let (lbl, next') := bindTop top.statics "D." s.id next
  let relS := if s.relocs.isEmpty then "" else " relocs " ++ paren (s.relocs.map (fmtStaticReloc top))
  (s!"static {lbl} align {s.align} ty {fmtElemTy top fmtDeclPool s.elemTy} bytes {fmtHexBytes s.bytes}{relS}", next')

private def fmtExtern (top : TopTables) (e : ExternDecl) (next : Nat) : String × Nat :=
  let (lbl, next') := bindTop top.externs "E." e.id next
  (s!"extern {lbl} {fmtCallConv e.cc} {fmtHexString e.name} stack {e.stackBytes} {fmtFuncSig top e.sig}", next')

private def fmtIface (top : TopTables) (iface : ModuleIface) : List String := Id.run do
  let mut out : Array String := #["iface"]
  for (nm, fid, cc, sig) in iface.exports do
    out := out.push s!"  export {fmtHexString nm} {refFunc top fid} {fmtCallConv cc} {fmtFuncSig top sig}"
  for (nm, eid, cc, sig) in iface.imports do
    out := out.push s!"  import {fmtHexString nm} {eid} {fmtCallConv cc} {fmtFuncSig top sig}"
  let mut nt := 0
  for (tid, cl) in iface.schema do
    let (ls, nt') := fmtSchemaEntry top tid cl nt
    nt := nt'
    out := out ++ ls.map ("  " ++ ·)
  let mut np := 0
  for (pid, pd) in iface.packs do
    let (ls, np') := fmtPackEntry top pid pd np
    np := np'
    out := out ++ ls.map ("  " ++ ·)
  let mut ns := 0
  for (sid, sg) in iface.sigs do
    let (lbl, ns') := bindTop top.sigs "S." sid ns
    ns := ns'
    out := out.push s!"  sig {lbl} {fmtFuncSig top sg}"
  out := out.push "end-iface"
  return out.toList

def printLirt (p : Prog) (names : DebugNames := {}) : String := Id.run do
  let top := TopTables.ofDebug names
  let flags :=
    (if p.hasTau then ["tau"] else []) ++
    (if p.hasRec then ["rec"] else []) ++
    (if p.hasExtern then ["extern"] else [])
  let header := if p.wordWidth == .w32 then "lirt v1 w32" else "lirt v1"
  let mut out : Array String := #[s!"{header} main {refFunc top p.main} flags {brack flags}"]
  let mut nt := 0
  for (tid, cl) in p.schema do
    out := out.push ""
    let (ls, nt') := fmtSchemaEntry top tid cl nt
    nt := nt'
    out := out ++ ls
  let mut np := 0
  for (pid, pd) in p.packs do
    out := out.push ""
    let (ls, np') := fmtPackEntry top pid pd np
    np := np'
    out := out ++ ls
  let mut ns := 0
  for (sid, sg) in p.sigs do
    let (lbl, ns') := bindTop top.sigs "S." sid ns
    ns := ns'
    out := out.push s!"sig {lbl} {fmtFuncSig top sg}"
  let mut nd := 0
  for st in p.statics do
    let (line, nd') := fmtStatic top st nd
    nd := nd'
    out := out.push line
  let mut ne := 0
  for ex in p.externs do
    let (line, ne') := fmtExtern top ex ne
    ne := ne'
    out := out.push line
  let mut nf := 0
  for f in p.funcs do
    out := out.push ""
    let (ls, nf') := fmtFunc top names f nf
    nf := nf'
    out := out ++ ls
  if let some iface := p.iface then
    out := out.push ""
    out := out ++ fmtIface top iface
  return String.intercalate "\n" out.toList ++ "\n"

end LambekText
