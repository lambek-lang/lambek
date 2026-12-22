import LambekX86Proof.ValFlat

/-! A frameless unconditional branch falls through to a MOV and RET.
The low byte of the immediate is CLD if fetched as a new instruction. -/
namespace LambekX86Proof.Flat.Stitch.EmptyEntry
open LambekBackend RegAlloc
def abi := callABI .x86_64 .fast [] [.gpr]
def body := MSSAExpr.branch .always [.step (.movImm 252 0) (.ret [0] abi)]
def fn : MSSAFunc :=
  let f : MSSAFunc := {
    id := 0, cc := .fast, abi, params := [], classes := #[some .gpr],
    numVals := 1, depRegs := [], body, spilledExpr := body, roRemat := body.recipes,
    alloc := [(0,.reg (.x86Gpr .rax))] }
  { f with spilledExpr := spillExpr .x86_64 f (homes f) }
def prog : MSSAProg := ⟨.x86_64,[fn],[],[],0,[]⟩
def emptyStart (m : MSSAProg) (view : ElfView) (l : FlatLayout) : Bool :=
  (m.funcs.find? (·.id == m.main)).any (fun g => g.abi.sretBytes == 0) &&
  l.funcs.any (fun f => f.native.id == m.main && f.start == l.mainOff &&
    (f.native.blocks.head?.any fun b => b.id == 0 && b.code.isEmpty)) &&
  view.textBytes[view.entryOff+l.mainOff+1]? == some 0xfc#8

private def test : Option Bool := do
  let p ← (lowerProg prog).toOption
  let fs ← (p.funcs.mapM Phys.xfunc).toOption
  let elf ← (LambekOracles.emitNativeProg p.main [] fs).toOption
  let view ← checkElfLayout (elf.data.toList.map UInt8.toBitVec)
  let l ← flatLayout view prog
  let f ← l.funcs.head?
  return checkFlatX86 view prog && emptyStart prog view l &&
    f.native.blocks.map (·.code.length) == [0,2] &&
    f.labels == [(0,l.mainOff),(1,l.mainOff)]

#guard test == some true
end LambekX86Proof.Flat.Stitch.EmptyEntry
