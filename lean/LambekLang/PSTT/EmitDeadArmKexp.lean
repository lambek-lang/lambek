import LambekLang.PSTT.EmitDeadArmKexpVerify
import LambekLang.PSTT.EmitDeadArmKexpWalk

namespace LambekLang.PSTT.EmitDeadArmKexp
open Lean LambekSpec LambekProof LambekKexp LambekKernel.Kexp
local instance : ToExpr Nat := ⟨mkRawNatLit,mkConst ``Nat⟩

structure DeadArmCertOutput where
  prog : LambekSpec.Prog
  names : LambekText.DebugNames
  plan : LambekLang.Plan
  declName : String
  kexp : ByteArray

private def bundle (ctx : VCGen.Context) (sites : Plan) (vcs : List ArithVC) : Emit Unit := do
  certifyVCs vcs
  let pe ← save (mkConst ``Prog) (toExpr ctx.prog) false
  let verified ← verifyAll ctx.prog pe
  let te ← save (toTypeExpr RawProgTypes) (toExpr ctx.types) false
  let ce ← save (mkConst ``VCGen.Context)
    (mkApp4 (mkConst ``VCGen.Context.mk) pe te (toExpr ctx.plan) (toExpr ctx.ann)) false
  let checked ← replayGeneration ctx ce
  let a := reflArg
  let h ← applyRule (replayRule% VCGenReplay.finish) #[ce,a,a,a,verified,checked] true
  let s ← get
  let ty := quoteClosedDeadArmBundle ctx.prog sites
  let (_,builder) ← ToKexp.declare s.root ty h true s.builder
  set {s with builder}

/-- Construct a self-contained certificate for a closed M0 entry. Proof
checking and binding to the caller's program remain kernel operations. -/
def emitDeadArmKexp (baseKexp : ByteArray) (m : Ast.Module) (entryName : String)
    (declName : String := "LbkSelfCert.cert") (opt := false) : Except String DeadArmCertOutput := do
  if (declName.splitOn ".").any (·.isEmpty) then throw "invalid theorem name"
  let (ctx,names,plan,vcs) ← extract m entryName opt
  let (_,s) ← bundle ctx plan vcs { root := declName.toName }
  let policy := policyStdAxioms
  let src := LambekStd.RoBytes.ofByteArray baseKexp
  unless src.len ≥ headerSize.toUInt64 && src.readU32LE 8 == policy do
    throw "expected a standard-policy proof base"
  let kexp ← mergeKexp baseKexp (s.builder.finish policy) policy
  return ⟨ctx.prog,names,plan,declName,kexp⟩

end LambekLang.PSTT.EmitDeadArmKexp
