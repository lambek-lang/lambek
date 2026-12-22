import LambekOracles.Elf32Thumb

namespace CortexMRuntime.Tests
open LambekBackend LambekOracles

private def decode (bs : List UInt8) : Option (List T2Instr) := do
  let mut rest := bs
  let mut out := []
  for _ in [:bs.length / 2] do
    if rest.isEmpty then break
    let (i,tail) ← decodeT2 rest
    out := i :: out
    rest := tail
  guard rest.isEmpty
  return out.reverse

private def check (cfg : BoardConfig) : Bool := Option.isSome do
  let (pcs,chunk) ← (assemble cfg 77).toOption
  let code ← decode chunk.bytes
  let [⟨off,.call24,.func 77⟩] := chunk.fixups | none
  guard ((decodeT2 (chunk.bytes.drop off)).map Prod.fst == some (.bl 0))
  guard (names.all fun (k,_) => (pcs.lookup (0,k)).isSome)
  guard (code.getLast? == some (.bx .lr))
  guard (code.count (.bkpt 0xab) == if cfg.emitPicobin then 0 else 2)
  guard (code.contains (.movt .r2 0x4007) == cfg.emitPicobin)
  guard (code.contains (.strImm12 .w32 .r2 (.val .r1) 0))

#guard check .mps2An505
#guard check .rp2350

-- Interworking applies to a MOVW/MOVT pair and a static function pointer
-- alike. PC-relative branches still target the even instruction address.
private def checkFixups : Bool := Option.isSome do
  let cfg := BoardConfig.mps2An505
  let (_,rt) ← (assemble cfg 7).toOption
  let pos := Elf64Common.alignUp (64+rt.bytes.length) 4
  let code := LowerThumb2.symbol .r0 (.func 7) ++
    [.t2 (.symCond .ne (.pc 7 11)), .t2 (.symBranch false (.func 7))]
  let f ← (Phys.t2func ⟨7,⟨0,8,[],false⟩,[⟨11,code⟩]⟩).toOption
  let ss : List PhysStatic := [⟨1,4,[0,0,0,0],[.fnPtr 0 7]⟩]
  let elf ← (Elf32Thumb.emit cfg 7 ss [f]).toOption
  let off := Elf32.wordAt elf 56 + pos
  guard (Elf32.wordAt elf (off+16) == cfg.flashBase+pos+1)
  let ins ← decode (elf.extract off (off+16)).data.toList
  guard (ins == [.movw .r0 (pos+1), .movt .r0 0x1000, .bCondW .ne (-6), .bW (-8)])

#guard checkFixups

end CortexMRuntime.Tests
