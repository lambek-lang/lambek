import LinuxSyscalls

namespace LinuxSyscalls.Tests

theorem nonempty : rtBundle.bytes ≠ [] := by decide

theorem exports : rtBundle.symbols.map Prod.fst = requiredSymbols := by decide
theorem uniqueNames : requiredSymbols.Nodup := by decide
theorem uniqueOffsets : (rtBundle.symbols.map Prod.snd).Nodup := by decide

-- Each nonempty stub begins exactly where its predecessor ends. The last
-- interval ends at the bundle length, bounding every start and end offset.
private def covers (off : Nat) : List RtStub → List (String × Nat) → Bool
  | [], [] => off == rtBundle.bytes.length
  | s :: more, (name, pos) :: rest =>
    decide (name = s.name) && pos == off && !s.bytes.isEmpty &&
    lookupSymbol name == some pos && covers (off + s.bytes.length) more rest
  | _, _ => false

theorem exactCoverage : covers 0 rtStubs rtBundle.symbols = true := by decide +kernel

theorem unknown :
    lookupSymbol "main" = none ∧ lookupSymbol "rt_read_fx" = none ∧
    lookupSymbol "rt_futex_wait_ex" = none := by decide

theorem entry : lookupSymbol "_start" = some 0 := by decide

theorem onlyStartCallsMain :
    rtStubs.filterMap (·.callMainRelocOff) = [rtBundle.mainCallPatchOff] := by decide

theorem patchInsideStart :
    rtBundle.mainCallPatchOff + 5 ≤ (lookupSymbol "rt_exit").getD 0 := by decide

theorem callPlaceholder :
    (rtBundle.bytes.drop rtBundle.mainCallPatchOff).take 5 = [0xe8, 0, 0, 0, 0] := by decide

theorem concatenated : rtBundle.bytes = rtStubs.flatMap RtStub.bytes := by decide +kernel

theorem registerBeforeMain :
    rtBundle.bytes.take rtBundle.mainCallPatchOff =
      [0x48, 0x83, 0xe4, 0xf0, 0xbf, 16, 0, 0, 0, 0x31, 0xf6,
       0xb8, 0x44, 1, 0, 0, 0x0f, 5] := by decide

theorem expeditedOrTrap :
    (rtBundle.bytes.drop ((lookupSymbol "rt_global_barrier").getD 0)).take 22 =
      [0xbf, 8, 0, 0, 0, 0x31, 0xf6, 0xb8, 0x44, 1, 0, 0, 0x0f, 5,
       0x48, 0x85, 0xc0, 0x79, 2, 0x0f, 0x0b, 0xc3] := by decide +kernel

end LinuxSyscalls.Tests

namespace LinuxSyscalls.Tests

#guard nativeBundle.symbols.map Prod.fst ==
  ["_start", "rt_init_feats", "rt_has_feat", "rt_exit", "rt_alloc_aligned", "rt_free_cell",
   "rt_io_emit", "rt_read_fd", "rt_write_fd", "rt_mono_nanos", "rt_futex_wait_eq",
   "rt_global_barrier", "rt_spawn", "rt_join", "memset", "memcpy", "memmove", "memcmp",
   "rt_argc", "rt_argv", "rt_getenv", "rt_mmap_ro", "rt_munmap"]
#guard nativeBundle.bytes == nativeStubs.flatMap RtStub.bytes
#guard nativeStubs.filterMap RtStub.callMainRelocOff == [nativeBundle.mainCallPatchOff]
#guard (nativeBundle.bytes.drop nativeBundle.mainCallPatchOff).take 5 == [0xe8, 0, 0, 0, 0]
#guard lookupNativeSymbol "rt_has_feat" != none && lookupSymbol "rt_has_feat" == none
#guard nativeBssSites.map Prod.snd == [8, 16, 24, 0, 0, 8, 8, 16, 24]
#guard nativeBssSites.map (fun (p, _) => (nativeBundle.bytes.drop (p - 3)).take 3) ==
  [[0x48, 0x89, 5], [0x48, 0x89, 13], [0x48, 0x89, 13], [0x4c, 0x89, 5],
   [0x48, 0x8b, 5], [0x48, 0x8b, 5], [0x48, 0x8b, 5], [0x48, 0x8b, 5], [0x4c, 0x8b, 13]]
#guard nativeBssSites.all fun (p, _) => (nativeBundle.bytes.drop p).take 4 == [0, 0, 0, 0]
#guard (nativeBundle.bytes.drop 35).take 4 == [0x48, 0x83, 0xe4, 0xf0]

private def nativeBytes (name : String) : List UInt8 :=
  ((nativeStubs.find? (·.name == name)).map RtStub.bytes).getD []

-- Native startup registers immediately before main and uses the same checked barrier.
#guard List.isSuffixOf [0xbf, 16, 0, 0, 0, 0x31, 0xf6, 0xb8, 0x44, 1, 0, 0, 0x0f, 5]
  ((nativeBytes "_start").take nativeBundle.mainCallPatchOff)
#guard nativeBytes "rt_global_barrier" ==
  rtBundle.bytes.drop ((lookupSymbol "rt_global_barrier").getD 0)

-- Initialize live = 1, include CLONE_CHILD_CLEARTID and pass child_tid in r10.
#guard ((nativeBytes "rt_spawn").drop 0x77).take 33 ==
  [0xc7, 3, 1, 0, 0, 0, 0xbf, 0, 0x0f, 0x25, 0,
   0x48, 0x8d, 0xb3, 0, 0, 0x82, 0, 0x31, 0xd2, 0x49, 0x89, 0xda, 0x45, 0x31, 0xc0,
   0xb8, 56, 0, 0, 0, 0x0f, 5]
-- The worker call goes straight to exit(0). Linux owns the clear and wake.
#guard (nativeBytes "rt_spawn").drop 0xbb ==
  [0xff, 0x53, 16, 0x31, 0xff, 0xb8, 60, 0, 0, 0, 0x0f, 5, 0x0f, 0x0b]
-- Only zero skips FUTEX_WAIT. Pass the observed eax in edx and retry the load.
#guard ((nativeBytes "rt_join").drop 0x0f).take 36 ==
  [0x41, 0x8b, 4, 0x24, 0x85, 0xc0, 0x74, 0x1c, 0x4c, 0x89, 0xe7, 0x89, 0xc2,
   0xbe, 0, 0, 0, 0, 0x45, 0x31, 0xd2, 0x45, 0x31, 0xc0, 0x45, 0x31, 0xc9,
   0xb8, 202, 0, 0, 0, 0x0f, 5, 0xeb, 0xdc]

end LinuxSyscalls.Tests
