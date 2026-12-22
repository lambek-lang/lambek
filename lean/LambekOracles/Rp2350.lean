import LambekOracles.Elf64Common

namespace LambekOracles.Rp2350
open Elf64Common

def familyRp2350ArmS := 0xe48bff59
def familyRp2350RiscV := 0xe48bff5a

def imageDefArm : List UInt8 :=
  [0xffffded3, 0x10210142, 0x000001ff, 0, 0xab123579].flatMap (le 4)

def imageDefRiscV (entryPC initialSP : Nat) : List UInt8 :=
  [0xffffded3, 0x11010142, 0x00000344, entryPC, initialSP, 0x000004ff, 0, 0xab123579].flatMap (le 4)

/-- The payload is the linked XIP load segment. Pad the final flash page
and the unused part of each UF2 data field separately from the end magic. -/
def toUf2 (familyId baseAddr : Nat) (payload : ByteArray) : ByteArray := Id.run do
  let count := (payload.size + 255) / 256
  let mut out := ByteArray.empty
  for i in [:count] do
    let off := i * 256
    out := appendBytes out ([0x0a324655, 0x9e5d5157, 0x2000, baseAddr + off, 256,
      i, count, familyId].flatMap (le 4))
    out := out ++ payload.extract off (min payload.size (off + 256))
    out := appendBytes (padTo out (512*i + 508)) (le 4 0x0ab16f30)
  return out

end LambekOracles.Rp2350
