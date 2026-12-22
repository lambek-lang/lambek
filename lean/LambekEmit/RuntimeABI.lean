import LambekSpec.Base

/-! Linux C ABI shared by the host LLVM emitter and the freestanding runtimes. -/

def LambekSpec.IsaFeat.bit : LambekSpec.IsaFeat → Nat
  | .cx16 => 0
  | .avx2 => 1
  | .fma3 => 2
  | .avx512 => 3
  | .neon => 4
  | .ssse3 => 5
  | .pclmul => 6
  | .vpclmul => 7
  | .vnni => 8
  | .popcnt => 9

namespace LambekEmit

inductive TargetArch where
  | x86_64
  | aarch64
  | aarch64Darwin
  deriving DecidableEq, Repr

def TargetArch.isAArch64 : TargetArch → Bool
  | .aarch64 | .aarch64Darwin => true
  | .x86_64 => false

def TargetArch.isDarwin : TargetArch → Bool
  | .aarch64Darwin => true
  | _ => false

def TargetArch.triple : TargetArch → String
  | .x86_64 => "x86_64-unknown-linux-gnu"
  | .aarch64 => "aarch64-unknown-linux-gnu"
  | .aarch64Darwin => "arm64-apple-darwin"

-- Clang 23, clang --target=<triple> -S -emit-llvm -x c /dev/null -o -
def TargetArch.dataLayout : TargetArch → String
  | .x86_64 => "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
  | .aarch64 => "e-m:e-p270:32:32-p271:32:32-p272:64:64-i8:8:32-i16:16:32-i64:64-i128:128-n32:64-S128-Fn32"
  | .aarch64Darwin => "e-m:o-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-n32:64-S128-Fn32"

def TargetArch.ldEmulation : TargetArch → String
  | .x86_64 => "elf_x86_64"
  | .aarch64 => "aarch64linux"
  | .aarch64Darwin => "arm64"

/-- The first 64 KiB hold a 32-byte handle and the in-place thunk packet.
Both input and output must fit. The thunk has C signature `void (ptr)`. -/
def maxSpawnPacketBytes : Nat := 65504

/-- The emitted module defines this function once. The runtime calls it from _start. -/
def entrySignature : String := "define i64 @lambek_entry() nounwind"

-- A successful allocation writes its header inside a fresh private mapping.
-- Free reads that header and unmaps only the corresponding cell.
def runtimeDecls : String := String.intercalate "\n" [
  "declare i64 @rt_has_feat(i64) nounwind willreturn memory(none)",
  "declare void @rt_exit(i64) noreturn nounwind cold",
  "declare noalias ptr @rt_alloc_aligned(i64, i64) nounwind cold memory(inaccessiblemem: readwrite)",
  "declare void @rt_free_cell(ptr, i64) nounwind cold memory(argmem: readwrite, inaccessiblemem: readwrite)",
  "declare void @rt_io_emit(i64) nounwind",
  "declare i64 @rt_read_fd(i64, ptr, i64) nounwind",
  "declare i64 @rt_write_fd(i64, ptr, i64) nounwind",
  "declare i64 @rt_mono_nanos() nounwind",
  "declare i64 @rt_futex_wait_eq(ptr, i32) nounwind",
  "declare void @rt_global_barrier() nounwind",
  "declare ptr @rt_spawn(ptr, ptr, i64) nounwind",
  "declare void @rt_join(ptr, ptr, i64) nounwind"
] ++ "\n"

end LambekEmit
