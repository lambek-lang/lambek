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

/-! Independent audit of every module under LambekX86Proof. Enforces every
invariant of `X86.checkProved` (import coverage, compiled-code integrity,
unsafe/unproven-Prop checks, standard-axiom closure) using the shared-visited
worklist DFS from `LambekCheck` instead of per-declaration `collectAxioms`,
plus Option B LCNF `Quot`-freeness. Upstream `X86` and `X86User` remain audited
by `X86.checkProved` via the imports above. -/

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let header := env.header
  let library : Name := `LambekX86Proof

  -- 1. Fail-closed file coverage (matching X86.checkProved).
  let here ← getMainModule
  let root := here.components.foldl (fun (p : System.FilePath) _ => p.parent.getD p) (← getFileName)
  let folder := root / library.toString
  for file in ← folder.walkDir do
    if file.extension == some "lean" then
      let below := (file.withExtension "").components.drop folder.components.length
      let name := below.foldl Name.mkStr library
      unless name == here || header.moduleNames.contains name do
        throwError "{name} is not imported"

  -- 2. Shared-visited worklist DFS + X86.checkProved & Option B invariants.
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

  let isProp (type : Expr) (deep : Bool) := liftTermElabM do
    Meta.withTransparency .all <| Meta.forallTelescopeReducing type (whnfType := true)
      fun xs body => return body.isProp && (deep || xs.isEmpty)

  let allowedAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let replaces : List Name := [``externAttr, ``exportAttr, ``regularInitAttr, ``builtinInitAttr]
  let checkEnv := env.setExporting false
  let checkedEnv := checkEnv.checked.get

  let mut modList : Array Name := #[]
  let mut libConstants : Array ConstantInfo := #[]
  for idx in [:header.moduleNames.size] do
    let mod := header.moduleNames[idx]!
    if mod.getRoot == `Mathlib then throwError "Forbidden import {mod}"
    unless library.isPrefixOf mod do continue
    modList := modList.push mod
    let data := header.moduleData[idx]!
    for (ext, entries) in data.entries do
      if replaces.contains ext && !entries.isEmpty then
        throwError "{mod} replaces compiled code via {ext}"
    for (decl, impl) in Compiler.implementedByAttr.ext.getModuleEntries env idx do
      let autoCtorIdx := (isCtorIdxCore? env decl).isSome && impl == Name.mkStr decl "_impl" &&
        (← findDeclarationRanges? impl).isNone
      unless autoCtorIdx do
        throwError "{mod} replaces compiled code ({decl} -> {impl})"
    libConstants := libConstants ++ data.constants

  let mut visited : Std.HashSet Name := {}
  let mut total := 0
  let mut baseChecked := 0
  for c in libConstants do
    total := total + 1
    if c.isUnsafe then
      if (← findDeclarationRanges? c.name).isSome ||
          (← liftTermElabM (Meta.isProp c.type)) then
        throwError "{c.name} is not checked"
      let autoCtorIdx := match c.name with
        | .str parent "_impl" => (isCtorIdxCore? env parent).isSome
        | _ => false
      unless autoCtorIdx do
        match Compiler.isUnsafeRecName? c.name with
        | none => throwError "{c.name} is unsafe"
        | some f =>
          unless (← getConstInfo f) matches .opaqueInfo _ ||
              (← liftCoreM (Meta.isRecursiveDefinition f)) do
            throwError "{c.name} replaces compiled code"
    else
      if let some f := Compiler.isUnsafeRecName? c.name then
        unless (← getConstInfo f) matches .opaqueInfo _ ||
            (← liftCoreM (Meta.isRecursiveDefinition f)) do
          throwError "{c.name} replaces compiled code"
      let stated := c.name.getPrefix.components.contains `Theorems && !c.isTheorem
      if ← pure (!c.isTheorem && (stated || !c.type.isForall)) <&&> isProp c.type stated then
        unless libConstants.any fun p =>
            p.isTheorem && p.type == mkConst c.name && !isPrivateName p.name do
          throwError "{c.name} has no proof"
      if !visited.contains c.name then
        let mut stack : Array Name := #[c.name]
        while h : stack.size > 0 do
          let nm := stack[stack.size - 1]
          stack := stack.pop
          if visited.contains nm then continue
          visited := visited.insert nm
          match checkedEnv.find? nm with
          | some (.axiomInfo v) =>
            if (checkEnv.getModuleIdxFor? nm).isSome &&
                !(Lean.getOriginalConstKind? checkEnv nm matches some .axiom) then
              throwError "{c.name} depends on unresolved imported declaration {nm}"
            else if !allowedAxioms.contains nm then
              throwError "{c.name} depends on {nm}, which is not one of Lean's standard axioms"
            for n in v.type.getUsedConstants do
              if !visited.contains n then stack := stack.push n
          | some (.defnInfo v) =>
            for n in v.type.getUsedConstants do
              if !visited.contains n then stack := stack.push n
            for n in v.value.getUsedConstants do
              if !visited.contains n then stack := stack.push n
          | some (.thmInfo v) =>
            for n in v.type.getUsedConstants do
              if !visited.contains n then stack := stack.push n
            for n in v.value.getUsedConstants do
              if !visited.contains n then stack := stack.push n
          | some (.opaqueInfo v) =>
            for n in v.type.getUsedConstants do
              if !visited.contains n then stack := stack.push n
            for n in v.value.getUsedConstants do
              if !visited.contains n then stack := stack.push n
          | some (.quotInfo _) => pure ()
          | some (.ctorInfo v) =>
            for n in v.type.getUsedConstants do
              if !visited.contains n then stack := stack.push n
          | some (.recInfo v) =>
            for n in v.type.getUsedConstants do
              if !visited.contains n then stack := stack.push n
          | some (.inductInfo v) =>
            for n in v.type.getUsedConstants do
              if !visited.contains n then stack := stack.push n
            for ctor in v.ctors do
              if !visited.contains ctor then stack := stack.push ctor
          | none => pure ()
    if c matches .defnInfo _ then
      if isNoncomputable env c.name then
        throwError "{c.name} is noncomputable"
      if let some base ← liftCoreM <| Compiler.LCNF.getBaseDecl? c.name then
        baseChecked := baseChecked + 1
        match base.value with
        | .code code =>
          if codeUsesQuot 8192 code then
            throwError "{c.name} uses Quot or exceeds the LCNF traversal bound"
        | .extern .. => throwError "{c.name} has an external LCNF body"

  if total == 0 then throwError "No LambekX86Proof declarations found"
  logInfo m!"LambekX86Check passed for {modList.size} modules, {total} declarations, and {baseChecked} Quot-free LCNF .base bodies (axioms ⊆ \{propext, Classical.choice, Quot.sound})"
