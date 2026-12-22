import X86.Proofs.Proved
import X86User.Proofs.Proved
import LambekX86Proof.RuntimeWP
import LambekX86Proof.ValMachCoverage
import LambekX86Proof.ValFlatBodyBoundary
import LambekX86Proof.ValFlatBodyResult
import LambekX86Proof.ValFlatTemplatesMemSignatures
import LambekX86Proof.ValFlatTemplatesMemTransferSignatures
import LambekX86Proof.ValFlatTransferRegression
import LambekX86Proof.ValFlatUnalignedRegression
import LambekX86Proof.EndToEndTests
import LambekX86Proof.EndToEndBench

#check @LambekX86Proof.RuntimeWP.liveCorrect
#check @LambekX86Proof.RuntimeWP.liveCorrect_matches
#check @LambekX86Proof.checkMach_sound
#check @LambekX86Proof.checkMach_sound_plain
#check @LambekX86Proof.checkFlatX86_sound
#check @LambekX86Proof.verify_concrete_elf_raw_correct
#check @LambekX86Proof.verify_concrete_elf_correct
#check @LambekX86Proof.lambek_native_elf_correct
#check @LambekX86Proof.lambek_native_elf_plain_correct
#check @LambekX86Proof.EndToEndBench.fib_raw_elf_partial
#check @LambekX86Proof.EndToEndBench.fib_opt_elf_partial
#check @LambekX86Proof.EndToEndBench.stack_align32_raw_elf_partial
#check @LambekX86Proof.EndToEndBench.stack_align32_opt_elf_partial
#check @LambekX86Proof.EndToEndBench.vtable_raw_elf_partial
#check @LambekX86Proof.EndToEndBench.vtable_opt_elf_partial
#check @LambekX86Proof.EndToEndBench.lbk_forest_opt_elf_partial

/-! Independent audit of every module under LambekX86Proof. The model gate
checks import coverage, proof dependencies and compiled-code integrity. -/

open Lean Elab Command in
run_cmd do
  X86.checkProved `LambekX86Proof
  let mods := (← getEnv).header.moduleNames.filter (fun m => m.getRoot == `LambekX86Proof)
  logInfo m!"X86.checkProved passed for {mods.size} modules {mods.toList}"

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  -- Follow the same bounded, fail-closed traversal as LambekCheck.
  let rec codeUsesQuot : Nat → Compiler.LCNF.Code .pure → Bool
    | 0, _ => true
    | fuel + 1, .let d k =>
      let hit := match d.value with
        | .const n .. => n.getRoot == `Quot
        | _ => false
      hit || codeUsesQuot fuel k
    | fuel + 1, .fun d k | fuel + 1, .jp d k =>
      codeUsesQuot fuel d.value || codeUsesQuot fuel k
    | fuel + 1, .cases cs => cs.alts.any fun a => codeUsesQuot fuel a.getCode
    | _ + 1, .jmp .. | _ + 1, .return .. | _ + 1, .unreach .. => false
  let mut total := 0
  let mut checked := 0
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if mod.getRoot == `Mathlib then throwError "Forbidden import {mod}"
    unless mod.getRoot == `LambekX86Proof do continue
    for decl in data.constants do
      total := total + 1
      unless decl matches .defnInfo _ do continue
      if isNoncomputable env decl.name then
        throwError "{decl.name} is noncomputable"
      if let some base ← liftCoreM <| Compiler.LCNF.getBaseDecl? decl.name then
        checked := checked + 1
        match base.value with
        | .code c =>
          if codeUsesQuot 8192 c then
            throwError "{decl.name} uses Quot or exceeds the LCNF traversal bound"
        | .extern .. => throwError "{decl.name} has an external LCNF body"
  if total == 0 then throwError "No LambekX86Proof declarations found"
  logInfo m!"Option B audit passed for {total} declarations and {checked} Quot-free LCNF .base bodies"
