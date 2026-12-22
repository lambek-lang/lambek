import RiscVRuntime
import LambekBackend.DecodeRV32
import LambekOracles.Rp2350

namespace LambekOracles.Elf32RiscV
open LambekSpec LambekBackend Elf64Common Elf32

abbrev NativeChunk := FuncId × List (PC × Nat) × List (Nat × List PC) × RV32Chunk

private def address (a : Addresses) : RV32RelocTarget → Result Nat
  | .func id => a.func id
  | .pc id k => a.pc id k
  | .static id delta => a.data id delta
  | .runtime name | .extern _ name => a.stub name
  | .label _ => .error "unresolved RISC-V label"

-- A low PC-relative fixup refers to the previous AUIPC, not its own PC.
-- Phys.rvHiLo adds 0x800 before splitting, carrying the signed low field.
private def relocate (kind : RV32FixupKind) (word s p : Nat) : Result (List UInt8) := do
  let some i := decodeRV32Word word | throw "bad RV32 fixup instruction"
  let n := match kind with
    | .pcrelHi20 => s + 2^32 - p
    | .pcrelLo12I => s + 2^32 + 4 - p
    | _ => s
  let (hi,lo) := Phys.rvHiLo n
  let d := Int.ofNat (s / 2) - Int.ofNat (p / 2)
  if (kind == .jal20 || kind == .branch12) && s % 4 != 0 then throw "unaligned RV32 branch"
  match kind, i with
  | .jal20, .jal r _ => encodeRV32Bytes (.jal r d)
  | .branch12, .bCond c x y _ => encodeRV32Bytes (.bCond c x y d)
  | .hi20, .lui r _ => encodeRV32Bytes (.lui r hi)
  | .pcrelHi20, .auipc r _ => encodeRV32Bytes (.auipc r hi)
  | .lo12I, .addi r x _ | .pcrelLo12I, .addi r x _ => encodeRV32Bytes (.addi r x lo)
  | .lo12I, .load .lw r x _ => encodeRV32Bytes (.load .lw r x lo)
  | .lo12I, .jalr r x _ => encodeRV32Bytes (.jalr r x lo)
  | _, _ => throw "mismatched RV32 fixup"

def emit (cfg : BoardConfig) (main : FuncId) (ss : List PhysStatic) (fs : List NativeChunk)
    (symtab : Bool := true) (uf2 : Bool := false) (mmio : Option Nat := none) : Result ByteArray := do
  let (pcs,rt) ← RiscVRuntime.assemble cfg main mmio
  let entry := cfg.flashBase + if cfg.emitPicobin then 32 else 0
  let pic := if cfg.emitPicobin then Rp2350.imageDefRiscV entry cfg.stackTop else []
  let mut t ← start cfg pic rt.bytes pcs RiscVRuntime.names
  let mut sites := (rt.fixups.map fun s => { s with off := pic.length + s.off }).toArray
  let mut tables := #[]
  for (id,positions,ts,c) in fs do
    if c.bytes.length % 4 != 0 then throw "unaligned RV32 function"
    let pos := t.bytes.size
    t ← t.addFunc id positions c.bytes
    for s in c.fixups do
      if s.off % 4 != 0 || pos + s.off + 4 > t.bytes.size then throw "invalid RV32 fixup"
      sites := sites.push { s with off := pos + s.off }
    for (off,targets) in ts do
      if off % 4 != 0 || pos + off + 24 > t.bytes.size || targets.isEmpty then
        throw "invalid RV32 jump table"
      tables := tables.push (pos + off,targets)
  let textSize := t.bytes.size
  t ← t.placeStatics cfg ss false
  let mut bytes := t.bytes
  for site in sites do
    let s ← address t.addr site.target
    let code ← relocate site.kind (wordAt bytes site.off) s (cfg.flashBase + site.off)
    bytes := patch bytes site.off code
  for (off,targets) in tables do
    bytes := padTo bytes (alignUp bytes.size 4)
    let tab := cfg.flashBase + bytes.size
    let p := cfg.flashBase + off
    let hi ← relocate .pcrelHi20 (wordAt bytes off) tab p
    let lo ← relocate .pcrelLo12I (wordAt bytes (off+4)) tab (p+4)
    bytes := patch bytes off (hi ++ lo)
    for (id,k) in targets do
      let dest ← t.addr.pc id k
      bytes := appendBytes bytes (le 4 ((dest + 2^32 - tab) % 2^32))
  if bytes.size > cfg.flashSize then throw "image exceeds flash"
  if uf2 then return Rp2350.toUf2 Rp2350.familyRp2350RiscV cfg.flashBase bytes
  return finish { t with bytes } 243 0 entry textSize symtab pic.length (thumbFuncBit := false)

end LambekOracles.Elf32RiscV
