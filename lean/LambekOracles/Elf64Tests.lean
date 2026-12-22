import LambekOracles.Elf64

/-! Run with `lake env lean --run lean/LambekOracles/Elf64Tests.lean /tmp/lambek_elf64_test_`.
Each image exits 42. Only the runtime test writes output (42 plus LF). -/
namespace LambekOracles.Elf64Tests
open LambekSpec LambekBackend

def exit42 : PhysProg :=
  { main := 7, funcs := [{ id := 7, instrs := [.movImm .rax 42, .ret] }] }

-- Forward data reference to the second slot of a 64-byte-aligned table.
-- The function pointer goes backwards in .text and main is not first.
def vtable : PhysProg :=
  { main := 9
    statics := [
      { id := 1, align := 8, bytes := List.replicate 8 0, relocs := [.staticPtr 0 3 8] },
      { id := 3, align := 64, bytes := List.replicate 16 0, relocs := [.fnPtr 8 7] }]
    funcs := exit42.funcs ++ [
      { id := 9, instrs := [
          .subRsp 8, .leaRipStatic .rdx 1 0, .loadMem .u64 .rdx .rdx 0,
          .loadMem .u64 .rax .rdx 0, .callIndirect .rax, .addRsp 8, .ret] }] }

def runtime : PhysProg :=
  { main := 0
    externs := [⟨1, "rt_alloc_aligned", .sysv⟩, ⟨2, "rt_free_cell", .sysv⟩]
    funcs := [{ id := 0, instrs := [
      .pushReg .rbx, .movImm .rdi 8, .movImm .rsi 64, .callExtern 1 "rt_alloc_aligned",
      .testReg .rax .rax, .jcc .eq (0, 15), .movReg .rbx .rax,
      .movImm .rcx 42, .storeMem .u64 .rbx 0 .rcx, .loadMem .u64 .rdx .rbx 0,
      .ioEmit .rdx, .movReg .rdi .rbx, .callExtern 2 "rt_free_cell",
      .popReg .rbx, .jmp (0, 16), .trap, .movImm .rax 42, .ret] }] }

-- Entry 1 has a negative displacement from the table base. Its PC and
-- the next PC share an offset. Exercise a nonzero RIP-relative addend too.
def dispatch : PhysProg :=
  { main := 5
    statics := [{ id := 8, align := 8192, bytes := [0, 42] }]
    funcs := [
      { id := 5, instrs := [
          .movImm .rdx 1, .jmpTable .rdx [(5, 2), (5, 3)], .trap,
          .compilerFence, .subRsp 8, .callDirect 6, .addRsp 8, .ret] },
      { id := 6, instrs := [
          .leaRipStatic .rdi 8 1, .loadMem .u8 .rax .rdi 0, .ret] }] }

private def rejects (prog : PhysProg) (message : String) : Bool :=
  match emitElf64 prog with
  | .error e => e == message
  | .ok _ => false

#guard rejects { exit42 with main := 8 } "unknown main 8"
#guard rejects { main := 0, funcs := [{ id := 0, instrs := [.callExtern 3 "no_such_rt"] }] }
  "unknown runtime symbol no_such_rt"
#guard rejects { exit42 with statics := [
  { id := 4, align := 8, bytes := List.replicate 8 0, relocs := [.fnPtr 1 7] }] }
  "StaticReloc out of bounds in static 4"
#guard rejects { main := 0, funcs := [{ id := 0, instrs := [.jmp (0, 1)] }] }
  "unknown PC (0, 1)"
#guard rejects { exit42 with funcs := exit42.funcs ++ exit42.funcs } "duplicate function 7"
#guard rejects { exit42 with statics := [{ id := 4, align := 3, bytes := [1] }] }
  "invalid alignment for static 4"
#guard rejects { main := 0, funcs := [{ id := 0, instrs := [.leaRipStatic .rax 4 2147483647] }],
                 statics := [{ id := 4, align := 1, bytes := [0] }] }
  "ELF signed 32-bit displacement out of range"

private def field (b : ByteArray) (i n : Nat) : Nat :=
  decodeBytesNat (b.extract i (i + n)).data.toList

private def checkImage (p : PhysProg) (symtab : Bool) (base : Nat) : Bool := Id.run do
  let .ok b := emitElf64 p symtab | return false
  let sh := field b 40 8
  let entry := field b 24 8
  let text := field b (sh + 64 + 24) 8
  let call := text + LinuxSyscalls.rtBundle.mainCallPatchOff
  let dest := call + 5 + field b (call + 1) 4
  if field b 0 4 != 0x464c457f || field b 16 2 != (if base == 0 then 3 else 2) ||
     field b 60 2 != (if symtab then 6 else 4) || entry != base + text ||
     b[call]? != some 0xe8 then return false
  let first := text + LinuxSyscalls.rtBundle.bytes.length
  if base == 0 then return dest == first
  let ro := field b (sh + 128 + 24) 8
  let addr := field b (sh + 128 + 16) 8
  return dest == first + 11 && addr % 64 == 0 &&
    field b ro 8 == addr + 72 && field b (ro + 72) 8 == base + first

#guard checkImage exit42 true 0
#guard checkImage runtime true 0
#guard checkImage dispatch false 0
#guard checkImage vtable true 0x400000

private def writeTest (path : String) (prog : PhysProg) (symbols := true) : IO Unit := do
  let .ok bytes := emitElf64 prog symbols | throw (IO.userError s!"could not emit {path}")
  IO.FS.writeBinFile path bytes
  IO.setAccessRights path { user := { read := true, write := true, execution := true } }

def writeTests (stem : String) : IO Unit := do
  writeTest (stem ++ "exit42") exit42
  writeTest (stem ++ "vtable") vtable
  writeTest (stem ++ "runtime") runtime
  writeTest (stem ++ "dispatch") dispatch false

end LambekOracles.Elf64Tests

def main (args : List String) : IO Unit := do
  let [stem] := args | throw (IO.userError "expected an output filename prefix")
  LambekOracles.Elf64Tests.writeTests stem

namespace LambekOracles.Elf64Tests
open LambekBackend

/-- Print CX16 and the out-of-range feature bit, then echo three bytes
with the third incremented by a worker. Input "abB" yields "abC". -/
def nativeSmoke : PhysProg :=
  { main := 0
    funcs := [
      { id := 0, instrs := [
        .pushReg .rbx, .movImm .rdi 0, .callExtern 0 "rt_has_feat", .ioEmit .rax,
        .movImm .rdi 64, .callExtern 0 "rt_has_feat", .ioEmit .rax,
        .movImm .rdi 3, .movImm .rsi 64, .callExtern 1 "rt_alloc_aligned", .movReg .rbx .rax,
        .movImm .rdi 0, .movReg .rsi .rbx, .movImm .rdx 3, .callExtern 2 "rt_read_fd",
        .leaRipFn .rdi 1, .movReg .rsi .rbx, .movImm .rdx 3, .callExtern 3 "rt_spawn",
        .movReg .rdi .rax, .movReg .rsi .rbx, .movImm .rdx 3, .callExtern 4 "rt_join",
        .movImm .rdi 1, .movReg .rsi .rbx, .movImm .rdx 3, .callExtern 5 "rt_write_fd",
        .movReg .rdi .rbx, .movImm .rsi 3, .callExtern 6 "rt_free_cell",
        .popReg .rbx, .movImm .rax 0, .ret] },
      { id := 1, instrs := [.loadMem .u8 .rax .rdi 2, .leaDisp .rax .rax 1,
                            .storeMem .u8 .rdi 2 .rax, .ret] }] }

private def checkNative (prog : PhysProg) (symbols : Bool) : Bool := Id.run do
  let .ok b := emitNativeElf64 prog symbols | return false
  let ph := 64 + (field b 56 2 - 2) * 56
  let mask := field b (ph + 16) 8
  let base := field b 80 8
  if field b ph 4 != 1 || field b (ph+4) 4 != 6 || field b (ph+32) 8 != 0 ||
     field b (ph+40) 8 != 32 || field b (ph+48) 8 != 4096 || mask % 4096 != 0 ||
     field b 60 2 != (if symbols then 7 else 5) then return false
  let sh := field b 40 8 + 3 * 64
  if field b (sh+4) 4 != 8 || field b (sh+16) 8 != mask || field b (sh+32) 8 != 32 then
    return false
  if symbols then
    let table := field b (sh+64+24) 8
    let strs := field b (sh+128+24) 8
    if field b (sh+64+44) 4 != 5 then return false
    for (name, i) in ["rt_feat_mask", "rt_argc", "rt_argv", "rt_envp"].zipIdx do
      let sym := table + (i+1) * 24
      let pos := strs + field b sym 4
      if field b (sym+4) 1 != 1 || field b (sym+6) 2 != 3 ||
         field b (sym+8) 8 != mask + i*8 || field b (sym+16) 8 != 8 ||
         b.extract pos (pos + name.toUTF8.size + 1) != name.toUTF8.push 0 then return false
  for (site, slot) in LinuxSyscalls.nativeBssSites do
    let pos := NativeELF.codeOff + site
    if base + pos + 4 + field b pos 4 != mask + slot then return false
  return true

#guard checkNative nativeSmoke true
#guard checkNative dispatch false
#guard checkNative vtable true

end LambekOracles.Elf64Tests
