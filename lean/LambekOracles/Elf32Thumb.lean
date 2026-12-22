import CortexMRuntime
import LambekBackend.DecodeThumb2
import LambekOracles.Rp2350

namespace LambekOracles.Elf32Thumb
open LambekSpec LambekBackend Elf64Common Elf32

abbrev NativeChunk := FuncId × List (PC × Nat) × List (Nat × Nat) × T2Chunk

private def address (a : Addresses) : T2RelocTarget → Result Nat
  | .func id => a.func id
  | .pc id k => a.pc id k
  | .static id delta => a.data id delta
  | .runtime name | .extern _ name => a.stub name
  | .label _ => .error "unresolved Thumb label"

-- Decode the placeholder to retain its register or condition. Only
-- materialized code pointers receive the interworking bit, never branches.
private def relocate (a : Addresses) (site : T2Fixup) (word : Nat) : Result (List UInt8) := do
  let s ← address a site.target
  let some i := decodeT2Halfwords (.wide (word % 65536) (word / 65536))
    | throw "bad Thumb fixup instruction"
  let value := s ||| site.target.isCode.toNat
  let d := Int.ofNat (s / 2) - Int.ofNat ((a.base + site.off + 4) / 2)
  if s % 2 != 0 && site.kind != .movw16 && site.kind != .movt16 then
    throw "unaligned Thumb branch"
  match site.kind, i with
  | .movw16, .movw r _ => encodeT2Bytes (.movw r (value % 65536))
  | .movt16, .movt r _ => encodeT2Bytes (.movt r (value / 65536))
  | .cond20, .bCondW c _ => encodeT2Bytes (.bCondW c d)
  | .branch24, .bW _ => encodeT2Bytes (.bW d)
  | .call24, .bl _ => encodeT2Bytes (.bl d)
  | _, _ => throw "mismatched Thumb fixup"

private def vectors (cfg : BoardConfig) (reset handler : Nat) : List UInt8 :=
  (cfg.stackTop :: (reset ||| 1) :: List.replicate 14 (handler ||| 1)).flatMap (le 4)

private def alignCode (t : Image) : Result Image := do
  if t.bytes.size % 4 == 0 then return t
  return { t with bytes := appendBytes t.bytes (← encodeT2Bytes .nop) }

def emit (cfg : BoardConfig) (main : FuncId) (ss : List PhysStatic) (fs : List NativeChunk)
    (symtab : Bool := true) (uf2 : Bool := false) (mmio : Option Nat := none) : Result ByteArray := do
  let (pcs,rt) ← CortexMRuntime.assemble cfg main mmio
  let pic := if cfg.emitPicobin then Rp2350.imageDefArm else []
  let off := 64 + pic.length
  let entry := cfg.flashBase + off
  let mut t ← start cfg (List.replicate 64 0 ++ pic) rt.bytes pcs CortexMRuntime.names
  let handler ← t.addr.stub "Default_Handler"
  t := { t with bytes := patch t.bytes 0 (vectors cfg entry handler),
                mappings := #[("$d",0,1), ("$t",off,1)] }
  let mut sites := (rt.fixups.map fun s => { s with off := off + s.off }).toArray
  for (id,positions,spans,c) in fs do
    if c.bytes.length % 2 != 0 then throw "odd Thumb code size"
    t ← alignCode t
    let pos := t.bytes.size
    t ← t.addFunc id positions c.bytes
    for (lo,hi) in spans do
      if lo >= hi || pos + hi >= t.bytes.size then throw "invalid TBH data span"
      t := { t with mappings := (t.mappings.push ("$d",pos+lo,1)).push ("$t",pos+hi,1) }
    for s in c.fixups do
      if s.off % 2 != 0 || pos + s.off + 4 > t.bytes.size then throw "invalid Thumb fixup"
      sites := sites.push { s with off := pos + s.off }
  let textSize := t.bytes.size
  t ← t.placeStatics cfg ss true
  if t.bytes.size > t.roOff then t := { t with mappings := t.mappings.push ("$d",t.roOff,2) }
  let mut bytes := t.bytes
  for s in sites do
    let code ← relocate t.addr s (wordAt bytes s.off)
    bytes := patch bytes s.off code
  if uf2 then return Rp2350.toUf2 Rp2350.familyRp2350ArmS cfg.flashBase bytes
  return finish { t with bytes } 40 0x05000000 (entry ||| 1) textSize symtab (thumbFuncBit := true)

end LambekOracles.Elf32Thumb
