import LambekOracles.Elf64A64
import LambekBackend.DecodeAArch64

namespace LambekOracles.Elf64A64Tests
open LambekSpec LambekBackend

private def field (b : ByteArray) (i n : Nat) : Nat :=
  decodeBytesNat (b.extract i (i + n)).data.toList

private def first := 240 + LinuxSyscallsA64.rtBundle.bytes.length

-- Put the entry on the second architectural page. Its first ADRP goes
-- backwards across the page boundary and its second crosses into .rodata.
private def image (fixed symbols : Bool) : Option ByteArray := do
  let early ← (encodeItems [.raw (.ret .x30)]).toOption
  let entry ← (encodeItems [
    .symAdrp .x2 (.func 7), .symAddLo12 .x2 .x2 (.func 7),
    .symAdrp .x3 (.static 4 0x1234), .symAddLo12 .x3 .x3 (.static 4 0x1234),
    .symCond .ne (.func 7), .symBranch true (.extern 0 "rt_exit"),
    .symBranch false (.runtime "rt_exit")]).toOption
  let pad := List.replicate (4096 - first - 4) (0 : UInt8)
  let relocs := if fixed then [StaticReloc.fnPtr 0 7, .staticPtr 8 4 9] else []
  let prog : A64Prog := ⟨9, [⟨7,early⟩, ⟨8,⟨pad,[]⟩⟩, ⟨9,entry⟩],
    [⟨3,8,List.replicate 16 0,relocs⟩, ⟨4,64,List.replicate 0x1238 0,[]⟩]⟩
  (emitElf64A64 prog symbols).toOption

private def checkImage (fixed symbols : Bool) : Bool := Id.run do
  let some b := image fixed symbols | return false
  let base := if fixed then 0x400000 else 0
  let some exitOff := LinuxSyscallsA64.lookupSymbol "rt_exit" | return false
  let call := 240 + LinuxSyscallsA64.rtBundle.mainCallPatchOff
  let ro := 0x10000
  if field b 0 4 != 0x464c457f || field b 16 2 != (if fixed then 2 else 3) ||
     field b 18 2 != 183 || field b 24 8 != base + 240 || field b 56 2 != 3 ||
     field b 60 2 != (if symbols then 6 else 4) ||
     field b 112 8 != ro || field b 128 8 != ro || field b 136 8 != base + ro ||
     field b 168 8 != ro then return false
  if fixed && (field b ro 8 != base + first || field b (ro + 8) 8 != base + ro + 73) then
    return false
  let instr := fun i => decodeWord (field b i 4)
  let back := Int.ofNat (first / 4) - 1024
  let exit := Int.ofNat ((240 + exitOff) / 4) - 1024
  return instr call == some (.bl (Int.ofNat ((4096 - call) / 4))) &&
    instr 4096 == some (.adrp (.reg .x2) (-1)) &&
    instr 4100 == some (.addImm .w64 (.reg .x2) (.reg .x2) first false) &&
    instr 4104 == some (.adrp (.reg .x3) 16) &&
    instr 4108 == some (.addImm .w64 (.reg .x3) (.reg .x3) 0x274 false) &&
    instr 4112 == some (.bCond .ne (back - 4)) &&
    instr 4116 == some (.bl (exit - 5)) && instr 4120 == some (.b (exit - 6))

#guard checkImage false true
#guard checkImage true false

private def probe (item : A64Item) : Except String ByteArray := do
  let chunk ← encodeItems [item]
  emitElf64A64 ⟨0,[⟨0,chunk⟩],[⟨1,8,[0],[]⟩]⟩

private def rejects (item : A64Item) (msg : String) : Bool :=
  match probe item with
  | .error e => e == msg
  | .ok _ => false

private def target (d : Nat) := A64RelocTarget.static 1 (Int.ofNat (first + d - 65536))
private def rangeError := "AArch64 relocation out of range"

#guard rejects (.symBranch true (.label 7)) "unresolved local AArch64 target"
#guard rejects (.symCond .eq (.pc 1 0)) "unresolved local AArch64 target"
#guard rejects (.symBranch true (.runtime "bad")) "unknown runtime symbol bad"
#guard rejects (.symAdrp .x0 (.static 2 0)) "unknown static 2"
#guard rejects (.symBranch false (.static 1 2)) "unaligned AArch64 branch"
#guard rejects (.symCond .eq (.static 1 1)) "unaligned AArch64 branch"
#guard rejects (.symBranch true (target 0x8000000)) rangeError
#guard rejects (.symCond .eq (target 0x100000)) rangeError
#guard rejects (.symAdrp .x1 (target 0x100000000)) rangeError
#guard (probe (.symBranch false (target 0x7fffffc))).isOk
#guard (probe (.symCond .eq (target 0xffffc))).isOk
#guard (probe (.symAdrp .x1 (target 0xfffff000))).isOk

private def imm (r : A64Reg) (n : Nat) : A64Item := .raw (.movz .w64 (.reg r) n 0)
private def mov (d s : A64Reg) : A64Item := .raw (.orrReg .w64 (.reg d) .xzr (.reg s))
private def call (name : String) : A64Item := .symBranch true (.runtime name)

/-- Print NEON and the out-of-range feature bit, then echo three bytes
with the third incremented by the child. -/
def nativeSmoke : Except String A64Prog := do
  let entry ← encodeItems [
    .raw (.stpPre (.reg .x19) (.reg .x30) .sp (-2)),
    imm .x0 4, call "rt_has_feat", call "rt_io_emit",
    imm .x0 64, call "rt_has_feat", call "rt_io_emit",
    imm .x0 3, imm .x1 64, call "rt_alloc_aligned", mov .x19 .x0,
    imm .x0 0, mov .x1 .x19, imm .x2 3, call "rt_read_fd",
    .symAdrp .x0 (.func 1), .symAddLo12 .x0 .x0 (.func 1),
    mov .x1 .x19, imm .x2 3, call "rt_spawn",
    mov .x1 .x19, imm .x2 3, call "rt_join",
    imm .x0 1, mov .x1 .x19, imm .x2 3, call "rt_write_fd",
    mov .x0 .x19, imm .x1 3, call "rt_free_cell",
    .raw (.ldpPost (.reg .x19) (.reg .x30) .sp 2), imm .x0 0, .raw (.ret .x30)]
  let worker ← encodeWords [
    .ldrUoff .b8 (.reg .x1) (.reg .x0) 2,
    .addImm .w64 (.reg .x1) (.reg .x1) 1 false,
    .strUoff .b8 (.reg .x1) (.reg .x0) 2, .ret .x30]
  return ⟨0, [⟨0, entry⟩, ⟨1, ⟨worker, []⟩⟩], []⟩

private def checkNative (fixed : Bool) : Bool := Id.run do
  let .ok prog := nativeSmoke | return false
  let ss := if fixed then [A64Static.mk 4 8 (List.replicate 8 0) [.fnPtr 0 1]] else []
  let .ok b := emitNativeElf64A64 { prog with statics := ss } (!fixed) | return false
  let count := field b 56 2
  if count != (if fixed then 4 else 3) then return false
  for i in [:count-1] do
    if field b (64 + i * 56 + 48) 8 != 65536 then return false
  let ph := 64 + (count - 2) * 56
  let mask := field b (ph + 16) 8
  if field b ph 4 != 1 || field b (ph+4) 4 != 6 || field b (ph+32) 8 != 0 ||
     field b (ph+40) 8 != 32 || mask % 65536 != 0 then return false
  let sh := field b 40 8 + 3 * 64
  if field b (sh+4) 4 != 8 || field b (sh+16) 8 != mask || field b (sh+32) 8 != 32 then
    return false
  for (site, slot) in LinuxSyscallsA64.nativeBssSites do
    let pos := NativeELF.codeOff + site
    let pages := (mask + slot - field b 80 8) / 4096 - pos / 4096
    let reg := if slot == 0 then A64Reg.x1 else .x4
    if decodeWord (field b pos 4) != some (.adrp (.reg reg) (Int.ofNat pages)) then return false
    match decodeWord (field b (pos+4) 4) with
    | some (.ldrUoff .x64 _ (.reg r) lo) | some (.strUoff .x64 _ (.reg r) lo) =>
      if r != reg || lo * 8 != (mask + slot) % 4096 then return false
    | _ => return false
  return true

#guard checkNative true
#guard checkNative false

-- Force a far target without materializing a 128 MiB array. An island
-- immediately before this chunk preserves the original branch opcode.
private def viaVeneer (item : A64Item) (branch : A64Instr) : Bool := Id.run do
  let .ok chunk := encodeItems [item, .raw (.ret .x30)] | return false
  let .ok b := emitNativeElf64A64 ⟨0, [⟨0,chunk⟩], [⟨1,8,[0],[]⟩]⟩ | return false
  let v := NativeELF.codeOff + LinuxSyscallsA64.nativeBundle.bytes.length
  let instr := fun i => decodeWord (field b (v+i) 4)
  return instr 0 == some (.adrp (.reg .x16) (Int.ofNat (0x8010 - v / 4096))) &&
    instr 4 == some (.addImm .w64 (.reg .x16) (.reg .x16) 0x234 false) &&
    instr 8 == some (.br .x16) && instr 12 == some branch

private def farTarget := A64RelocTarget.static 1 0x8000234
#guard viaVeneer (.symBranch true farTarget) (.bl (-3))
#guard viaVeneer (.symBranch false farTarget) (.b (-3))
#guard viaVeneer (.symCond .ne farTarget) (.bCond .ne (-3))
#guard viaVeneer (.symCbz .w64 false (.reg .x1) farTarget) (.cbz .w64 (.reg .x1) (-3))
#guard (Elf64A64.branchVeneer 3 0).isOk == false

end LambekOracles.Elf64A64Tests
