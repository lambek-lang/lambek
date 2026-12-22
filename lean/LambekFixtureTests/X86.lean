import LambekText.ParseLirt
import LambekX86Proof.ValMachCoverage
import LambekX86Proof.ValFlat
import LambekX86Proof.EndToEndTests
import LambekX86Proof.EndToEndBench

namespace LambekFixtureTests.X86
open LambekSpec LambekBackend LambekX86Proof

namespace Coverage

open LambekX86Proof.ValMach (coveredProg)

#guard (LambekText.parseLirt (include_str "../../examples/m1/fib.lirt")).toOption.any coveredProg
#guard (LambekText.parseLirt (include_str "../../examples/m1/bitops_mulhi.lirt")).toOption.any coveredProg
#guard (LambekText.parseLirt (include_str "../../examples/m1/vtable.lirt")).toOption.any coveredProg
#guard (LambekText.parseLirt (include_str "../../examples/m1/stack_align32.lirt")).toOption.any coveredProg
#guard (LambekText.parseLirt (include_str "../../examples/m1/array.lirt")).toOption.any coveredProg
#guard (LambekText.parseLirt (include_str "../../examples/m1/box.lirt")).toOption.any coveredProg
#guard (LambekText.parseLirt (include_str "../../examples/m1/option_box.lirt")).toOption.any coveredProg
#guard (LambekText.parseLirt (include_str "../../examples/forest_chase/lbk_forest.lirt")).toOption.any coveredProg
#guard (LambekText.parseLirt (include_str "../../examples/forest_chase/isa_forest.lirt")).toOption.any coveredProg
#guard (LambekText.parseLirt (include_str "../../examples/forest_chase/lean_forest.lirt")).toOption.any coveredProg

end Coverage

namespace Flat

open LambekX86Proof.Flat.Tests (image)

private def fixture (input : String) (opt := true) : Option (ElfView × MSSAProg) := do
  image (← (LambekText.parseLirt input).toOption) opt

private def accepts (input : String) (opt := true) : Bool :=
  (fixture input opt).any fun (v,m) => checkFlatX86 v m

#guard accepts (include_str "../../examples/m1/fib.lirt")
#guard accepts (include_str "../../examples/m1/array.lirt")
#guard accepts (include_str "../../examples/m1/box.lirt")
#guard accepts (include_str "../../examples/m1/option_box.lirt")
#guard accepts (include_str "../../examples/m1/vtable.lirt")
#guard accepts (include_str "../../examples/m1/stack_align32.lirt")
-- Keep the software bit loops and high products instead of folding constants.
#guard accepts (include_str "../../examples/m1/bitops_mulhi.lirt") false
#guard accepts (include_str "../../examples/forest_chase/lbk_forest.lirt")

/-- Require mutation of an actual file byte and a successful reparse. -/
private def rejects (v : ElfView) (m : MSSAProg) (atByte : Nat) (mask := 1#8) : Bool :=
  v.elfBytes[atByte]?.any fun b =>
    (checkElfLayout (v.elfBytes.set atByte (b ^^^ mask))).any fun bad => !checkFlatX86 bad m

private def controls (input : String) : Bool := Id.run do
  let some (v,m) := fixture input | return false
  let some l := flatLayout v m | return false
  let some f := l.funcs.head? | return false
  let start := v.entryOff + f.start
  -- PUSH RBP -> PUSH RSP, then interchange RBP/RSP in the MOV ModRM.
  unless (v.textBytes.drop start).take 4 == [0x55,0x48,0x8b,0xec] do return false
  unless rejects v m start && rejects v m (start+3) (0xec ^^^ 0xe5) do return false
  let some call := f.sites.find? (fun s => match s.op with
    | .rel .call _ => true | _ => false) | return false
  let some jump := f.sites.find? (fun s => match s.op with
    | .rel .jmp _ | .rel (.jcc _) _ => s.len ≥ 5 | _ => false) | return false
  unless rejects v m (v.entryOff + call.off + 1) &&
    rejects v m (v.entryOff + jump.off + jump.len - 4) do return false
  let g :: gs := m.funcs | return false
  let (x,_) :: homes := g.alloc | return false
  let bad := { g with alloc := (x,.reg (.x86Gpr .rsp)) :: homes }
  let _ :: more := g.shrinkWrap.restores | return false
  let lost := { g with shrinkWrap := { g.shrinkWrap with restores := more } }
  return !checkFlatX86 v { m with funcs := bad :: gs } &&
    !checkFlatX86 v { m with funcs := lost :: gs }

#guard controls (include_str "../../examples/m1/fib.lirt")
#guard (fixture (include_str "../../examples/m1/vtable.lirt")).any fun (v,m) =>
  !v.isDyn && v.roRange.any (fun (off,_,_) => rejects v m off)

end Flat

namespace EndToEnd

private def accepts (input : String) : Bool :=
  (LambekText.parseLirt input).toOption.any fun p => EndToEndTests.accepts p

#guard accepts (include_str "../../examples/m1/fib.lirt")
#guard accepts (include_str "../../examples/m1/array.lirt")
#guard accepts (include_str "../../examples/m1/box.lirt")
#guard accepts (include_str "../../examples/m1/option_box.lirt")
#guard accepts (include_str "../../examples/m1/vtable.lirt")
#guard accepts (include_str "../../examples/m1/stack_align32.lirt")
#guard accepts (include_str "../../examples/m1/bitops_mulhi.lirt")

private def forest := LambekText.parseLirt (include_str "../../examples/forest_chase/lbk_forest.lirt")
private def plan : CertLivePlan := [(2,[0,0],0)]

#guard (forest.bind fun p => compileNativeElfRaw p plan).isOk
#guard (forest.bind fun p => compileNativeElfCertified p (Passes.fullOptWithPlan p plan).2).isOk

end EndToEnd

namespace Snapshots

open LambekX86Proof.EndToEndBench

private def fixture (src : String) (p : Prog) : Bool :=
  (LambekText.parseLirt src).toOption.any fun q => decide (q = p)

#guard fixture (include_str "../../examples/m1/fib.lirt") fib
#guard fixture (include_str "../../examples/m1/stack_align32.lirt") stack_align32
#guard fixture (include_str "../../examples/m1/vtable.lirt") vtable
#guard fixture (include_str "../../examples/m1/box.lirt") box
#guard fixture (include_str "../../examples/m1/option_box.lirt") option_box
#guard fixture (include_str "../../examples/m1/array.lirt") array
#guard fixture (include_str "../../examples/m1/bitops_mulhi.lirt") bitops_mulhi
#guard fixture (include_str "../../examples/forest_chase/lbk_forest.lirt") forest

-- The two optimized snapshots are derived from the corresponding source files.
#guard (LambekText.parseLirt (include_str "../../examples/m1/fib.lirt")).toOption.any fun p =>
  decide (Passes.fullOptProg p = fibOpt)
#guard (LambekText.parseLirt (include_str "../../examples/m1/stack_align32.lirt")).toOption.any fun p =>
  decide (Passes.fullOptProg p = stack_align32Opt)

end Snapshots

end LambekFixtureTests.X86
