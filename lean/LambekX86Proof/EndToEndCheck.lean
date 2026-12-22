import LambekBackend.Native.ValMach
import LambekX86Proof.ValFlat

/-! The two validators share a single allocated program. Certificate paths
are relative to the optimized program, as in the machine validator. -/
namespace LambekX86Proof
open LambekBackend LambekSpec
open _root_.X86 (Byte)

mutual
def exprNoTrap : MSSAExpr → Bool
  | .trap => false
  | .step _ n | .call _ _ _ _ n | .join _ _ n | .loop _ _ n => exprNoTrap n
  | .jp _ _ b n | .spawn _ _ _ b n => exprNoTrap b && exprNoTrap n
  | .branch _ es => armsNoTrap es
  | _ => true

def armsNoTrap : List MSSAExpr → Bool
  | [] => true
  | e::es => exprNoTrap e && armsNoTrap es
end

def mssaNoTrap (m : MSSAProg) : Bool :=
  m.funcs.all fun f => exprNoTrap f.body

def entryPorts (f : Func) : Bool :=
  decide (f.quant = {}) && f.paramVals.isEmpty &&
    (f.paramCaps.isEmpty || decide (f.paramCaps.map Prod.snd = [.effect .io])) &&
    match f.retVals with
    | .bits (.int _) :: _ => true
    | _ => false

def entryOK (q : Prog) : Bool :=
  (q.lookupFunc? q.main).any entryPorts &&
    -- Nonempty static heaps use the fixed image installed by Flat.staticHeap.
    (q.statics.isEmpty || !q.statics.all (fun s => s.relocs.isEmpty))

/-- Allocate the exact virtual bodies produced by erasure. In particular
there is no intervening live range splitting or coalescing. -/
def certifiedCandidate (q : Prog) (plan : CertLivePlan) :
    Except String (MSSAProg × List Byte) := do
  let selected ← selectProg .x86_64 q [] plan
  let raw := eraseProg (scheduleProg selected false)
  let fs ← raw.funcs.mapM (allocateFunc raw.arch)
  let m := {raw with funcs := fs}
  let phys ← lowerProg m
  let chunks ← phys.funcs.mapM Phys.xfunc
  let ss := phys.statics.map fun s => PhysStatic.mk s.id s.align s.bytes s.relocs
  let elf ← LambekOracles.emitNativeProg (phys.startup.getD phys.main) ss chunks
  return (m,elf.data.toList.map UInt8.toBitVec)

def compileNativeElfRaw (q : Prog) (plan : CertLivePlan := []) :
    Except String (List Byte) :=
  if entryOK q then
    match certifiedCandidate q plan with
    | .error msg => .error msg
    | .ok (m,elf) =>
      if checkMach q m plan then
        if mssaNoTrap m then
          match checkElfLayout elf with
          | none => .error "invalid ELF layout"
          | some view =>
            if checkFlatX86 view m then .ok elf else .error "invalid x86 translation"
        else .error "explicit machine trap"
      else .error "invalid MSSA translation"
  else .error "invalid entry ports"

def compileNativeElfCertified (p : Prog) (plan : CertLivePlan := []) :
    Except String (List Byte) :=
  compileNativeElfRaw (Passes.fullOptProg p) plan

end LambekX86Proof
