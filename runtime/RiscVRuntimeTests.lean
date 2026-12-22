import LambekOracles.Elf32RiscV

namespace RiscVRuntime.Tests
open LambekBackend LambekOracles

private def check (cfg : BoardConfig) : Bool := Option.isSome do
  let (pcs,chunk) ← (assemble cfg 77).toOption
  let code ← decodeRV32Stream chunk.bytes
  let [⟨off,.jal20,.func 77⟩] := chunk.fixups | none
  guard (code[off / 4]? == some (.jal .ra 0))
  guard (names.all fun (k,_) => (pcs.lookup (0,k)).isSome)
  guard (code.getLast? == some (.jalr .x0 .ra 0))
  guard (code.count .ebreak == if cfg.emitPicobin then 0 else 2)
  for i in [:code.length] do
    if code[i]? == some .ebreak then
      guard (code[i-1]? == some (.slli .x0 .x0 31) && code[i+1]? == some (.srai .x0 .x0 7))
  guard (code.contains (.lui .t2 0x40070) == cfg.emitPicobin)
  guard (code.contains (.store .sw .t0 .t1 0))

#guard check .qemuVirtRv32
#guard check .rp2350

-- Place the low field exactly at the signed carry boundary. Check the
-- AUIPC pair against the first word, even when the low word crosses it.
private def checkFixups : Bool := Option.isSome do
  let cfg := BoardConfig.qemuVirtRv32
  let (_,rt) ← (assemble cfg 7).toOption
  let start := rt.bytes.length
  let target := RV32RelocTarget.static 1 0
  let relative := RV32RelocTarget.static 2 (Int.ofNat start)
  let c ← (encodeRV32Items [
    .symHi20 .t0 target, .symLo12I .addi .t0 .t0 target,
    .symPcrelHi20 .t1 relative, .symPcrelLo12I .t1 .t1 relative,
    .symBranch .eq .a0 .x0 (.pc 7 11), .symJal .x0 (.func 7)]).toOption
  let ss : List PhysStatic := [⟨1,2048,[0,0,0,0],[.staticPtr 0 2 4]⟩,
                               ⟨2,8,List.replicate (start+4) 0,[]⟩]
  let elf ← (Elf32RiscV.emit cfg 7 ss [(7,[((7,11),0)],[],c)]).toOption
  let off := Elf32.wordAt elf 56
  guard (Elf32.wordAt elf (off+2048) == cfg.flashBase+2048+12)
  let code ← decodeRV32Stream (elf.extract (off+start) (off+start+24)).data.toList
  guard (code == [.lui .t0 0x80001, .addi .t0 .t0 (-2048), .auipc .t1 1,
    .addi .t1 .t1 (-2048), .bCond .eq .a0 .x0 (-8), .jal .x0 (-10)])

#guard checkFixups

end RiscVRuntime.Tests
