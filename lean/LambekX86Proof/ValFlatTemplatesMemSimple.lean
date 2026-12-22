import LambekX86Proof.ValFlatTemplatesMemRuntime

namespace LambekX86Proof.Flat.Mem
open LambekBackend RegAlloc
open LambekSpec hiding Instr
open _root_.X86 _root_.X86.User _root_.X86.User.Linux RuntimeWP


/- Bridge the instruction dispatcher to the individual template rules. -/
variable {c : NativeLower.Ctx} {r : X86Reg} {x k n al d z min off : Nat}
  {xs : NativeLower.Code} {w : IntWidth} {mode : AddrMode}

theorem simpleLoad {ro dep info} (rd : c.reg d true = .ok (.x86Gpr r)) :
    NativeLower.simple c (.load w mode d ro dep info) =
      NativeLower.access c false mode (.x86Gpr r) w := by
  change (c.reg d true >>= fun q => NativeLower.access c false mode q w) = _
  rw [rd]; rfl

theorem simpleStore {info} (rx : c.reg x = .ok (.x86Gpr r)) :
    NativeLower.simple c (.store w mode x info) =
      NativeLower.access c true mode (.x86Gpr r) w := by
  change (c.reg x >>= fun q => NativeLower.access c true mode q w) = _
  rw [rx]; rfl

theorem simpleStackAlloc (rd : c.reg d true = .ok (.x86Gpr r))
    (slot : c.fr.stack.lookup k = some off) :
    NativeLower.simple c (.stackAlloc k n al d) = .ok [.x (.leaDisp r .rsp off)] := by
  change (c.reg d true >>= fun q => c.stackOff k >>= NativeLower.stackAddr q) = _
  rw [rd,bindPure,NativeLower.Ctx.stackOff,slot]; rfl

theorem simpleStackFree : NativeLower.simple c (.stackFree k) = .ok [] := rfl

theorem simpleAlloc : NativeLower.simple c (.allocCell x z min d) = NativeLower.alloc c x z min d :=
  rfl

theorem simpleFree (arch : c.arch = .x86_64) (upper : NativeLower.upper c = [])
    (rx : c.reg x = .ok (.x86Gpr r))
    (lower : NativeLower.simple c (.freeCell x) = .ok xs) :
    ∃ pre, NativeLower.runtimeArgs c [.x86Gpr r] = .ok pre ∧
      xs = pre ++ [.x (.callExtern 0 "rt_free_cell")] := by
  change (c.reg x >>= fun q => NativeLower.runtimeArgs c [q] >>= fun pre =>
    pure (pre ++ NativeLower.runtime c "rt_free_cell")) = .ok xs at lower
  rw [rx,bindPure,NativeLower.runtime,upper,arch] at lower
  obtain ⟨pre,hit,done⟩ := bindOk lower
  cases done; exact ⟨pre,hit,rfl⟩

theorem simpleIo (arch : c.arch = .x86_64) (upper : NativeLower.upper c = [])
    (rx : c.reg x = .ok (.x86Gpr r))
    (lower : NativeLower.simple c (.ioEmit x) = .ok xs) :
    ∃ pre, NativeLower.runtimeArgs c [.x86Gpr r] = .ok pre ∧
      xs = pre ++ [.x (.callExtern 0 "rt_io_emit")] := by
  change (c.reg x >>= fun q => NativeLower.runtimeArgs c [q] >>= fun pre =>
    pure (pre ++ NativeLower.runtime c "rt_io_emit")) = .ok xs at lower
  rw [rx,bindPure,NativeLower.runtime,upper,arch] at lower
  obtain ⟨pre,hit,done⟩ := bindOk lower
  cases done; exact ⟨pre,hit,rfl⟩

end LambekX86Proof.Flat.Mem
