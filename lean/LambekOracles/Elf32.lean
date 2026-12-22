import LambekOracles.Elf64Common
import LambekSpec.Verify

namespace LambekOracles
open LambekSpec LambekBackend Elf64Common

inductive IoMode where
  | semihosting | uartRp2350
deriving DecidableEq

structure BoardConfig where
  flashBase : Nat
  flashSize : Nat
  sramBase : Nat
  sramSize : Nat
  ioMode : IoMode
  emitPicobin : Bool

namespace BoardConfig
def mps2An505 : BoardConfig := ⟨0x10000000, 0x00400000, 0x38000000, 0x00200000, .semihosting, false⟩
def qemuVirtRv32 : BoardConfig := ⟨0x80000000, 0x00400000, 0x80400000, 0x00200000, .semihosting, false⟩
def rp2350 : BoardConfig := ⟨0x10000000, 0x00400000, 0x20000000, 0x00082000, .uartRp2350, true⟩
def stackTop (c : BoardConfig) := c.sramBase + c.sramSize
end BoardConfig

namespace Elf32

-- All offsets below are relative to the flash payload, independent of
-- container format. A block ID need not be its position in layout order.
structure Addresses where
  base : Nat
  runtime : List (String × Nat)
  funcs : Verify.Table Nat := .nil
  pcs : Verify.Table (Verify.Table Nat) := .nil
  statics : Index := #[]

def Addresses.func (a : Addresses) (id : Nat) : Result Nat := do
  let some off := a.funcs.get id | throw s!"unknown function {id}"
  return a.base + off

def Addresses.pc (a : Addresses) (id block : Nat) : Result Nat := do
  let some blocks := a.pcs.get id | throw s!"unknown function {id}"
  let some off := blocks.get block | throw s!"unknown block {block} in {id}"
  return a.base + off

def Addresses.stub (a : Addresses) (name : String) : Result Nat := do
  let some off := a.runtime.lookup name | throw s!"unknown bare-metal symbol {name}"
  return a.base + off

def Addresses.data (a : Addresses) (id : Nat) (delta : Int) : Result Nat := do
  let some span := lookup a.statics id | throw s!"unknown static {id}"
  let addr := Int.ofNat (a.base + span.start) + delta
  if addr < 0 || addr >= 2^32 then throw "static address overflow"
  return addr.toNat

structure Image where
  addr : Addresses
  bytes : ByteArray
  functions : Array Symbol
  mappings : Array (String × Nat × Nat) := #[]
  roOff : Nat := 0
  roAlign : Nat := 4

def start (cfg : BoardConfig) (header code : List UInt8) (positions : List (PC × Nat))
    (names : List (Nat × String)) : Result Image := do
  let bytes := appendBytes ⟨header.toArray⟩ code
  let mut symbols := #[]
  let mut runtime := []
  let mut stop := bytes.size
  for ((_,id),off) in positions.reverse do
    if let some name := names.lookup id then
      let pos := header.length + off
      symbols := symbols.push (Symbol.mk name pos (stop - pos))
      runtime := (name,pos) :: runtime
      stop := pos
  return { addr := { base := cfg.flashBase, runtime }, bytes, functions := symbols.reverse }

def Image.addFunc (t : Image) (id : Nat) (positions : List (PC × Nat))
    (code : List UInt8) : Result Image := do
  if code.isEmpty || (t.addr.funcs.get id).isSome then throw s!"empty or duplicate function {id}"
  let off := t.bytes.size
  let bytes := appendBytes t.bytes code
  let mut blocks := Verify.Table.nil
  for ((fid,k),delta) in positions do
    if fid != id || off + delta > bytes.size then throw "invalid block position"
    blocks := blocks.put k (off + delta)
  let addr := { t.addr with funcs := t.addr.funcs.put id off, pcs := t.addr.pcs.put id blocks }
  return { t with addr, bytes, functions := t.functions.push ⟨s!"fn_{id}",off,bytes.size-off⟩ }

/-- Bind every static before writing any pointers, including forward references. -/
def Image.placeStatics (t : Image) (cfg : BoardConfig) (ss : List PhysStatic)
    (thumbFuncBit : Bool) : Result Image := do
  let mut alignment := 4
  for s in ss do
    if s.align == 0 || s.align &&& (s.align - 1) != 0 then throw "invalid static alignment"
    alignment := max alignment s.align
  let roOff := alignUp (cfg.flashBase + t.bytes.size) alignment - cfg.flashBase
  let mut pos := roOff
  let mut idx : Index := Array.replicate ss.length []
  for s in ss do
    pos := alignUp (cfg.flashBase + pos) s.align - cfg.flashBase
    let size := s.bytes.length
    idx ← bindId idx s.id ⟨pos,size⟩ "static"
    pos := pos + size
  if pos > cfg.flashSize then throw "image exceeds flash"
  let addr := { t.addr with statics := idx }
  let mut bytes := padTo t.bytes roOff
  for s in ss do
    let some span := lookup idx s.id | throw "missing static"
    bytes := appendBytes (padTo bytes span.start) s.bytes
    for reloc in s.relocs do
      let (off,value) ← match reloc with
        | .fnPtr off id => do pure (off, (← addr.func id) ||| thumbFuncBit.toNat)
        | .staticPtr off id delta => do
          let some target := lookup idx id | throw s!"unknown static {id}"
          if delta > target.size then throw s!"pointer beyond static {id}"
          pure (off, cfg.flashBase + target.start + delta)
      if off + 4 > span.size then throw s!"relocation beyond static {s.id}"
      bytes := patch bytes (span.start + off) (le 4 value)
  return { t with addr, bytes, roOff, roAlign := alignment }

def wordAt (bytes : ByteArray) (i : Nat) :=
  decodeBytesNat [bytes[i]!, bytes[i+1]!, bytes[i+2]!, bytes[i+3]!]

private def payloadOff := 84 -- Ehdr + one RX PT_LOAD covering XIP flash

private def header (machine flags entry base size shOff count : Nat) : List UInt8 :=
  [0x7f,69,76,70,1,1,1] ++ le 9 0 ++ le 2 2 ++ le 2 machine ++ le 4 1 ++
  le 4 entry ++ le 4 52 ++ le 4 shOff ++ le 4 flags ++
  le 2 52 ++ le 2 32 ++ le 2 1 ++ le 2 40 ++ le 2 count ++ le 2 (count-1) ++
  [1,payloadOff,base,base,size,size,5,4].flatMap (le 4)

private def shdr (name kind flags addr off size alignment : Nat)
    (linkIdx info stride : Nat := 0) : List UInt8 :=
  [name,kind,flags,addr,off,size,linkIdx,info,alignment,stride].flatMap (le 4)

private def symbol (name value size info shndx : Nat) : List UInt8 :=
  le 4 name ++ le 4 value ++ le 4 size ++ le 1 info ++ [0] ++ le 2 shndx

def finish (t : Image) (machine flags entry textSize : Nat) (symtab : Bool)
    (picSize : Nat := 0) (thumbFuncBit : Bool := false) : ByteArray := Id.run do
  let base := t.addr.base
  let mut out := padTo .empty payloadOff ++ t.bytes
  let mut names := "\x00.text\x00.rodata\x00".toUTF8
  let mut headers := padTo .empty 40
  headers := appendBytes headers (shdr 1 1 6 (base+picSize) (payloadOff+picSize) (textSize-picSize) 4)
  headers := appendBytes headers (shdr 7 1 2 (base+t.roOff) (payloadOff+t.roOff)
    (t.bytes.size-t.roOff) t.roAlign)
  if symtab then
    let off := alignUp out.size 4
    out := padTo out (off+16)
    let mut strs := ByteArray.empty.push 0
    for (name,pos,idx) in t.mappings do
      out := appendBytes out (symbol strs.size (base+pos) 0 0 idx)
      strs := (strs ++ name.toUTF8).push 0
    for f in t.functions do
      let value := (base+f.off) ||| thumbFuncBit.toNat
      out := appendBytes out (symbol strs.size value f.size 0x12 1)
      strs := (strs ++ f.name.toUTF8).push 0
    headers := appendBytes headers (shdr names.size 2 0 0 off (out.size-off)
      4 4 (1+t.mappings.size) 16)
    names := names ++ ".symtab\x00".toUTF8
    headers := appendBytes headers (shdr names.size 3 0 0 out.size strs.size 1)
    names := names ++ ".strtab\x00".toUTF8
    out := out ++ strs
  if picSize != 0 then
    headers := appendBytes headers (shdr names.size 1 2 base payloadOff picSize 4)
    names := names ++ ".picobin\x00".toUTF8
  let name := names.size
  names := names ++ ".shstrtab\x00".toUTF8
  headers := appendBytes headers (shdr name 3 0 0 out.size names.size 1)
  out := out ++ names
  let shOff := alignUp out.size 4
  return patch (padTo out shOff ++ headers) 0
    (header machine flags entry base t.bytes.size shOff (headers.size / 40))

end Elf32
end LambekOracles
