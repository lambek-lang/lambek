import LambekBackend.EncodeX86
import LambekBackend.AArch64Spec
import LambekStd.LinBuf
import LambekOracles.CodecBinFast

/-! Shared ELF64 layout, static linking and section-table emission for both
freestanding x86-64 and AArch64 images. -/

namespace LambekOracles.Elf64Common
open LambekSpec LambekBackend

abbrev Result := Except String
abbrev le := encodeBytesNat
def textOff := 240  -- ELF header, room for three phdrs, 16-byte alignment

def alignUp (n a : Nat) := (n + a - 1) / a * a

def appendBytes (buf : ByteArray) (bs : List UInt8) : ByteArray :=
  buf ++ ByteArray.mk bs.toArray

def padTo (buf : ByteArray) (n : Nat) : ByteArray :=
  if n <= buf.size then buf else buf ++ ByteArray.mk (Array.replicate (n - buf.size) 0)

def patch (buf : ByteArray) (off : Nat) (bs : List UInt8) : ByteArray := Id.run do
  let mut out := buf
  let mut i := off
  for b in bs do
    out := out.set! i b
    i := i + 1
  return out

-- A function spans consecutive entries of the PC array. A static spans
-- bytes in the file. Bucket counts depend on declaration counts, not IDs.
structure Span where
  start : Nat
  size : Nat

abbrev Index := Array (List (Nat × Span))

def lookup (idx : Index) (id : Nat) : Option Span := Id.run do
  let some bucket := idx[id % idx.size]? | return none
  for (key, span) in bucket do
    if key == id then return some span
  return none

def bindId (idx : Index) (id : Nat) (span : Span) (kind : String) : Result Index := do
  if (lookup idx id).isSome then throw s!"duplicate {kind} {id}"
  let i := id % idx.size
  return idx.set! i ((id, span) :: idx[i]!)

structure Labels where
  funcs : Index
  pcs : Array Nat
  statics : Index

def pcOff (l : Labels) (p : PC) : Result Nat := do
  let some f := lookup l.funcs p.1 | throw s!"unknown function {p.1}"
  if p.2 >= f.size then throw s!"unknown PC ({p.1}, {p.2})"
  return l.pcs[f.start + p.2]!

def staticSpan (l : Labels) (id : Nat) : Result Span := do
  let some s := lookup l.statics id | throw s!"unknown static {id}"
  return s

structure Layout where
  base : Nat
  textEnd : Nat
  roOff : Nat
  roAddr : Nat
  roAlign : Nat

def Layout.dataAddr (l : Layout) (off : Nat) := l.roAddr + (off - l.roOff)

structure Symbol where
  name : String
  off : Nat
  size : Nat

def planStatics (textEnd page : Nat) (ss : List PhysStatic) : Result (Layout × Index) := do
  let mut base := 0
  let mut roAlign := 4
  for s in ss do
    if s.align == 0 || (s.align &&& (s.align - 1)) != 0 then
      throw s!"invalid alignment for static {s.id}"
    roAlign := max roAlign s.align
    if !s.relocs.isEmpty then base := 0x400000
  let roOff := alignUp textEnd page
  let roAddr := alignUp (base + roOff) (max page roAlign)
  let layout : Layout := ⟨base, textEnd, roOff, roAddr, roAlign⟩
  let mut statics : Index := Array.replicate ss.length []
  let mut pos := roOff
  for s in ss do
    pos := roOff + alignUp (pos - roOff) s.align
    let len := s.bytes.length
    if layout.dataAddr (pos + len) - base >= 0x80000000 then
      throw "ELF exceeds small code model"
    statics ← bindId statics s.id ⟨pos, len⟩ "static"
    pos := pos + len
  return (layout, statics)

def linkStatics (l : Layout) (labels : Labels) (text : ByteArray)
    (statics : List PhysStatic) : Result ByteArray := do
  let mut bytes := text
  for s in statics do
    let span ← staticSpan labels s.id
    bytes := appendBytes (padTo bytes span.start) s.bytes
    for reloc in s.relocs do
      let (off, addr) ← match reloc with
        | .fnPtr off fid => do
          let entry ← pcOff labels (fid, 0)
          pure (off, l.base + entry)
        | .staticPtr off sid delta => do
          let target ← staticSpan labels sid
          if delta > target.size then throw s!"static pointer beyond static {sid}"
          pure (off, l.dataAddr target.start + delta)
      if off + 8 > span.size then throw s!"StaticReloc out of bounds in static {s.id}"
      bytes := patch bytes (span.start + off) (encodeLE .u64 (UInt64.ofNat addr))
  return bytes

def segment (kind flags off addr size alignment : Nat) : List UInt8 :=
  le 4 kind ++ le 4 flags ++ le 8 off ++ le 8 addr ++ le 8 addr ++
  le 8 size ++ le 8 size ++ le 8 alignment

def sectionHeader (name kind flags addr off size alignment : Nat)
    (linkIdx info stride : Nat := 0) : List UInt8 :=
  le 4 name ++ le 4 kind ++ le 8 flags ++ le 8 addr ++ le 8 off ++
  le 8 size ++ le 4 linkIdx ++ le 4 info ++ le 8 alignment ++ le 8 stride

def seedHeader (machine page loadAlign : Nat) (l : Layout) (roSize shOff count : Nat) : List UInt8 :=
  let hasData := roSize != 0
  [0x7f, 69, 76, 70, 2, 1, 1] ++ le 9 0 ++
  le 2 (if l.base == 0 then 3 else 2) ++ le 2 machine ++ le 4 1 ++
  le 8 (l.base + textOff) ++ le 8 64 ++ le 8 shOff ++ le 4 0 ++
  le 2 64 ++ le 2 56 ++ le 2 (if hasData then 3 else 2) ++
  le 2 64 ++ le 2 count ++ le 2 (count - 1) ++
  segment 1 5 0 l.base l.textEnd loadAlign ++
  (if hasData then segment 1 4 l.roOff l.roAddr roSize page else []) ++
  segment 0x6474e551 6 0 0 0 16  -- PT_GNU_STACK, RW

def finishSeed (machine page loadAlign : Nat) (l : Layout) (buf : ByteArray)
    (symbols : Array Symbol) : ByteArray := Id.run do
  let roSize := buf.size - l.roOff
  let mut out := buf
  -- Section indices: null, .text, .rodata, [ .symtab, .strtab ], .shstrtab.
  let mut names := "\x00.text\x00.rodata\x00".toUTF8
  let mut headers := padTo .empty 64
  headers := appendBytes headers (sectionHeader 1 1 6 (l.base + textOff) textOff (l.textEnd - textOff) 16)
  let dataOff := if roSize == 0 then alignUp l.textEnd 4 else l.roOff
  headers := appendBytes headers (sectionHeader 7 1 2 l.roAddr dataOff roSize l.roAlign)
  if !symbols.isEmpty then
    let symOff := alignUp out.size 8
    out := padTo out (symOff + 24)  -- STN_UNDEF
    let mut strs := ByteArray.empty.push 0
    for sym in symbols do
      out := appendBytes out (le 4 strs.size ++ [0x12, 0] ++ le 2 1 ++
        le 8 (l.base + sym.off) ++ le 8 sym.size)
      strs := (strs ++ sym.name.toUTF8).push 0
    headers := appendBytes headers (sectionHeader names.size 2 0 0 symOff (out.size - symOff) 8 4 1 24)
    names := names ++ ".symtab\x00".toUTF8
    headers := appendBytes headers (sectionHeader names.size 3 0 0 out.size strs.size 1)
    names := names ++ ".strtab\x00".toUTF8
    out := out ++ strs
  let name := names.size
  names := names ++ ".shstrtab\x00".toUTF8
  headers := appendBytes headers (sectionHeader name 3 0 0 out.size names.size 1)
  out := out ++ names
  let shOff := alignUp out.size 8
  out := padTo out shOff
  return patch (out ++ headers) 0 (seedHeader machine page loadAlign l roSize shOff (headers.size / 64))

open LambekStd

-- reserve consumes the old cell even on failure. All other failures must
-- explicitly release the live owner before returning none.
private def pushBytes (b : LinBuf) : List UInt8 → LinBuf
  | [] => b
  | x :: xs => pushBytes (b.push x) xs

def bufAppendBytes (b : LinBuf) (bs : List UInt8) : Option LinBuf := do
  let out ← b.reserve (UInt64.ofNat bs.length)
  return pushBytes out bs

private def pushZero (b : LinBuf) : Nat → LinBuf
  | 0 => b
  | n+1 => pushZero (b.push 0) n

def bufAppendZero (b : LinBuf) (n : Nat) : Option LinBuf := do
  let len := UInt64.ofNat n
  if len.toNat != n then b.freeThen none else
    let out ← b.reserve len
    return pushZero out n

def bufPadTo (b : LinBuf) (target : Nat) : Option LinBuf :=
  let n := target - b.len.toNat
  bufAppendZero b n

def bufCopyFromRo (b : LinBuf) (r : RoBytes) (off len : UInt64) : Option LinBuf := do
  if off > r.len || len > r.len - off then b.freeThen none else
    let out ← b.reserve len
    return out.copyFromRo r off len

def bufPatch (b : LinBuf) (off : Nat) : List UInt8 → LinBuf
  | [] => b
  | x :: xs => bufPatch (b.setByte (UInt64.ofNat off) x) (off+1) xs

-- Expose the borrowing intrinsic directly to the linear checker.
@[macro_inline] def bufReadU32LE (b : LinBuf) (off : Nat) : Nat :=
  (b.readU32LE (UInt64.ofNat off)).toNat

private def pushStr (bs : ByteArray) (out : LinBuf) : Nat → Nat → LinBuf
  | 0, _ => out
  | k+1, i => pushStr bs (out.push bs[i]!) k (i+1)

def bufAppendStr (b : LinBuf) (s : String) : Option LinBuf := do
  let out ← b.reserve (UInt64.ofNat s.utf8ByteSize)
  return pushStr s.toUTF8 out s.utf8ByteSize 0

def bufAppendName (b : LinBuf) (s : String) : Option LinBuf := do
  let out ← bufAppendStr b s
  let out ← out.reserve 1
  return out.push 0

/-! SelfHost.putChunk stores dense PC deltas, masks and a length-prefixed
machine-code span. Only wrappers already have their bytes in a list. -/
namespace ChunkStream
open CodecBinFast.Cursor

inductive Payload where
  | span (off len : UInt64)
  | wrapper (bytes : List UInt8)

def Payload.size : Payload → Nat
  | .span _ len => len.toNat
  | .wrapper bs => bs.length

def Payload.append (out : LinBuf) (r : RoBytes) : Payload → Option LinBuf
  | .span off len => bufCopyFromRo out r off len
  | .wrapper bs => bufAppendBytes out bs

structure Header where
  id : FuncId
  offsets : List Nat
  masks : List Nat
  payload : Payload

def header (r : RoBytes) (p : UInt64) : Option (Header × UInt64) := do
  let (id,p) ← natural r p
  let (ds,p) ← ids r p
  let (ms,p) ← ids r p
  let (n,p) ← natural r p
  guard (n ≤ (r.len - p).toNat)
  let len := UInt64.ofNat n
  return (⟨id,ds,ms,.span p len⟩,p+len)

def target (r : RoBytes) (p : UInt64) : Option (RelocTarget × UInt64) := do
  let (tag,p) ← natural r p
  match tag with
  | 0 => let (id,q) ← natural r p; return (.func id,q)
  | 1 =>
    let (id,q) ← natural r p
    let (i,q) ← natural r q
    return (.pc (id,i),q)
  | 2 =>
    let (id,q) ← natural r p
    let (d,q) ← integer r q
    return (.static id d,q)
  | 3 => let (s,q) ← name r p; return (.runtime s,q)
  | 4 =>
    let (id,q) ← natural r p
    let (s,q) ← name r q
    return (.extern id s,q)
  | 5 => let (ps,q) ← pairs r p; return (.jmpTable ps,q)
  | _ => none

def xFixup (r : RoBytes) (p : UInt64) : Option (Fixup × UInt64) := do
  let (off,p) ← natural r p
  let (d,p) ← integer r p
  let (t,p) ← target r p
  return (⟨off,t,d⟩,p)

def aFixup (r : RoBytes) (p : UInt64) : Option (A64Fixup × UInt64) := do
  let (off,p) ← natural r p
  let (k,p) ← natural r p
  let kind ← match k with
    | 0 => some A64FixupKind.branch26 | 1 => some .cond19
    | 2 => some .adrp21 | 3 => some .addLo12 | _ => none
  if r.getByte p == 6 then
    let (id,q) ← natural r (p+1)
    return (⟨off,kind,.label id⟩,q)
  let (t,q) ← target r p
  let dst ← match t with
    | .func id => some (A64RelocTarget.func id)
    | .pc (id,i) => some (.pc id i)
    | .static id d => some (.static id d)
    | .runtime s => some (.runtime s)
    | .extern id s => some (.extern id s)
    | .jmpTable _ => none
  return (⟨off,kind,dst⟩,q)

private def table (r : RoBytes) (p : UInt64) : Option ((Nat × List PC) × UInt64) := do
  let (off,p) ← natural r p
  let (ps,p) ← pairs r p
  return ((off,ps),p)

abbrev Tables := List (Nat × List PC)

def aHeader (r : RoBytes) (p : UInt64) : Option (Header × Tables × UInt64) := do
  let (h,p) ← header r p
  let (ts,p) ← items table r p
  return (h,ts,p)

end ChunkStream

private def staticTarget (l : Layout) (labels : Labels) :
    StaticReloc → Option (Nat × Nat)
  | .fnPtr off fid => do
    let entry ← (pcOff labels (fid,0)).toOption
    return (off,l.base + entry)
  | .staticPtr off sid delta => do
    let t ← (staticSpan labels sid).toOption
    guard (delta ≤ t.size)
    return (off,l.dataAddr t.start + delta)

private def staticPatches (l : Layout) (labels : Labels) (span : Span) (out : LinBuf) :
    List StaticReloc → Option LinBuf
  | [] => some out
  | sr :: rest => do
    let some (off,addr) := staticTarget l labels sr | out.freeThen none
    if off + 8 > span.size then out.freeThen none else
      staticPatches l labels span (bufPatch out (span.start + off) (le 8 addr)) rest

def linkStaticsBuf (l : Layout) (labels : Labels) (out : LinBuf) :
    List PhysStatic → Option LinBuf
  | [] => some out
  | s :: ss => do
    let .ok span := staticSpan labels s.id | out.freeThen none
    let out ← bufPadTo out span.start
    let out ← bufAppendBytes out s.bytes
    let some out := withArenaMark out (fun b => staticPatches l labels span b s.relocs) | none
    linkStaticsBuf l labels out ss

end LambekOracles.Elf64Common

namespace LambekOracles.NativeELF
open LambekSpec LambekBackend LambekStd Elf64Common

def codeOff : Nat := 288  -- 64 + 4 * 56

structure Map where
  layout : Layout
  labels : Labels
  symbols : Array Symbol
  pageSize : Nat
  machine : Nat

def Map.base (m : Map) := m.layout.base
def Map.func (m : Map) (id : Nat) : Except String Nat := do
  return m.base + (← pcOff m.labels (id, 0))

def Map.data (m : Map) (id : Nat) (delta : Int) : Except String Nat := do
  let s ← staticSpan m.labels id
  let a := Int.ofNat (m.layout.dataAddr s.start) + delta
  if a < 0 then throw "negative static address"
  return a.toNat

def Map.maskAddr (m : Map) (size : Nat) :=
  alignUp (m.layout.dataAddr size) m.pageSize

def bssWords := ["rt_feat_mask", "rt_argc", "rt_argv", "rt_envp"]
def bssSize := 8 * bssWords.length

def nativeHeader (m : Map) (roSize mask shOff count : Nat) : List UInt8 :=
  let l := m.layout
  let g := m.pageSize
  let loadAlign := if m.base == 0 then max g l.roAlign else g
  [0x7f, 69, 76, 70, 2, 1, 1] ++ le 9 0 ++
  le 2 (if m.base == 0 then 3 else 2) ++ le 2 m.machine ++ le 4 1 ++
  le 8 (m.base + codeOff) ++ le 8 64 ++ le 8 shOff ++ le 4 0 ++
  le 2 64 ++ le 2 56 ++ le 2 (if roSize == 0 then 3 else 4) ++
  le 2 64 ++ le 2 count ++ le 2 (count - 1) ++
  segment 1 5 0 m.base l.textEnd loadAlign ++
  (if roSize == 0 then [] else segment 1 4 l.roOff l.roAddr roSize g) ++
  -- PT_LOAD RW, no file payload. The kernel zeroes the entire mapping.
  le 4 1 ++ le 4 6 ++ le 8 0 ++ le 8 mask ++ le 8 mask ++ le 8 0 ++ le 8 bssSize ++ le 8 g ++
  segment 0x6474e551 6 0 0 0 16

-- Nat.reprFast constructs its small-number table on every extracted call.
-- Decimal digits suffice for the synthetic symbol names.
def symbolId (id : Nat) := String.ofList (Nat.toDigits 10 id)

-- Keep the linear byte cell separate. Accumulate PC offsets in reverse so
-- the arena constructs the dense PC array just once at the layout boundary.
structure TextBuf where
  funcs : Index
  pcsRev : List Nat := []
  pcCount : Nat := 0
  symbolsRev : List Symbol := []
  symtab : Bool := false

def startBuf (out : LinBuf) (count : Nat) (runtime : List UInt8)
    (names : List (String × Nat)) (symtab : Bool) : Option (LinBuf × TextBuf) := do
  let out ← bufPadTo out codeOff
  let out ← bufAppendBytes out runtime
  let stop := out.len.toNat
  let syms := if symtab then runtimeSymbols stop names [] else []
  return (out,{funcs := Array.replicate count [], symbolsRev := syms, symtab})
where
  runtimeSymbols (stop : Nat) : List (String × Nat) → List Symbol → List Symbol
    | [], acc => acc
    | (name,off) :: rest, acc =>
      let endOff := match rest with
        | [] => stop
        | (_,next) :: _ => codeOff + next
      runtimeSymbols stop rest (⟨name,codeOff + off,endOff - (codeOff + off)⟩ :: acc)

def TextBuf.bind (t : TextBuf) (h : ChunkStream.Header) (start size : Nat) :
    Option TextBuf := do
  guard (size != 0)
  let n := h.offsets.length
  let funcs ← (bindId t.funcs h.id ⟨t.pcCount,n⟩ "function").toOption
  let pcsRev := h.offsets.foldl (fun acc d => (start + d) :: acc) t.pcsRev
  let syms := if t.symtab then ⟨"fn_" ++ symbolId h.id,start,size⟩ :: t.symbolsRev else []
  return ⟨funcs,pcsRev,t.pcCount+n,syms,t.symtab⟩

def TextBuf.labels (t : TextBuf) (statics : Index) : Labels :=
  ⟨t.funcs,t.pcsRev.reverse.toArray,statics⟩

def prepareBuf (out : LinBuf) (t : TextBuf) (main : Nat) (ss : List PhysStatic)
    (arch : ArchId) : Option (LinBuf × Map) := do
  let some (machine,granule) := (match arch with
    | .x86_64 => some (62,4096)
    | .aarch64 => some (183,65536)
    | _ => none)
    | out.freeThen none
  if (lookup t.funcs main).isNone then out.freeThen none else
    let .ok (l,statics) := planStatics out.len.toNat granule ss | out.freeThen none
    let labels := t.labels statics
    let out ← linkStaticsBuf l labels out ss
    return (out,⟨l,labels,t.symbolsRev.reverse.toArray,granule,machine⟩)

private def tableEntries (m : Map) (addr : Nat) (out : LinBuf) : List PC → Option LinBuf
  | [] => some out
  | p :: ps => do
    let .ok off := pcOff m.labels p | out.freeThen none
    let d := Int.ofNat (m.base + off) - Int.ofNat addr
    if !X86.fits32 d then out.freeThen none else
      let bits := if d < 0 then 0x100000000 - d.natAbs else d.natAbs
      tableEntries m addr (out.writeU32LE (UInt32.ofNat bits)) ps

def Map.appendTableBuf (m : Map) (out : LinBuf) (targets : List PC) :
    Option (LinBuf × Nat) := do
  if targets.isEmpty then out.freeThen none else
    let pos := alignUp (max m.layout.roOff out.len.toNat) 4
    let out ← bufPadTo out pos
    let out ← out.reserve (UInt64.ofNat (4 * targets.length))
    let addr := m.layout.dataAddr pos
    let out ← tableEntries m addr out targets
    return (out,addr)

-- Write the fixed-width symbol records in one reserved range, then visit
-- the same names in order. String offsets are relative to the leading NUL.
private def writeSymbols (base : Nat) (out : LinBuf) (strx : Nat) : List Symbol → LinBuf
  | [] => out
  | s :: ss =>
    let out := (out.writeU32LE (UInt32.ofNat strx)).writeU32LE 0x10012
    let out := (out.writeU64LE (UInt64.ofNat (base+s.off))).writeU64LE (UInt64.ofNat s.size)
    writeSymbols base out (strx + s.name.utf8ByteSize + 1) ss

private def writeNames (out : LinBuf) : List Symbol → Option LinBuf
  | [] => some out
  | s :: ss => do
    let out ← withArenaMark out fun b => bufAppendName b s.name
    writeNames out ss

private def symbolTables (m : Map) (mask symOff : Nat) (out : LinBuf) : Option LinBuf := do
  let out ← bufPadTo out (symOff + 24)
  let locals := bssWords.zipIdx.map fun (name,i) => Symbol.mk name (mask + i*8) 8
  let syms := m.symbols.toList
  let out ← out.reserve (UInt64.ofNat (24 * (locals.length + m.symbols.size) + 1))
  let (out,strx) := localSymbols out 1 locals
  let out := writeSymbols m.base out strx syms
  let out ← writeNames (out.push 0) locals
  writeNames out syms
where
  localSymbols (out : LinBuf) (strx : Nat) : List Symbol → LinBuf × Nat
    | [] => (out,strx)
    | s :: ss =>
      let out := (out.writeU32LE (UInt32.ofNat strx)).writeU32LE 0x30001
      let out := (out.writeU64LE (UInt64.ofNat s.off)).writeU64LE 8
      localSymbols out (strx + s.name.utf8ByteSize + 1) ss

def finishImageBuf (m : Map) (out : LinBuf) : Option LinBuf := do
  let l := m.layout
  let size := out.len.toNat
  let roSize := size - l.roOff
  let mask := m.maskAddr size
  let roOff := if roSize == 0 then alignUp l.textEnd 4 else l.roOff
  let symOff := alignUp size 8
  let headers := sectionHeader 1 1 6 (m.base + codeOff) codeOff (l.textEnd - codeOff) 16 ++
    sectionHeader 7 1 2 l.roAddr roOff roSize l.roAlign ++
    sectionHeader 15 8 3 mask symOff bssSize 8
  let names := "\x00.text\x00.rodata\x00.bss\x00"
  let out ← if m.symbols.isEmpty then some out else symbolTables m mask symOff out
  let nameOff := out.len.toNat
  let strOff := symOff + 24 * (1 + bssWords.length + m.symbols.size)
  let extra := if m.symbols.isEmpty then [] else
    sectionHeader names.utf8ByteSize 2 0 0 symOff (strOff - symOff) 8 5 (1 + bssWords.length) 24 ++
    sectionHeader (names.utf8ByteSize + 8) 3 0 0 strOff (nameOff - strOff) 1
  let names := if m.symbols.isEmpty then names else names ++ ".symtab\x00.strtab\x00"
  let last := sectionHeader names.utf8ByteSize 3 0 0 nameOff (names.utf8ByteSize + 10) 1
  let out ← bufAppendStr out (names ++ ".shstrtab\x00")
  let shOff := alignUp out.len.toNat 8
  let out ← bufPadTo out (shOff + 64)
  let out ← bufAppendBytes out (headers ++ extra ++ last)
  return bufPatch out 0 (nativeHeader m roSize mask shOff (if m.symbols.isEmpty then 5 else 7))

end LambekOracles.NativeELF
