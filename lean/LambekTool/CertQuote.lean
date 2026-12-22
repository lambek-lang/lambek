import LambekKexp.QuoteProg
import LambekProof.CertFacts

namespace LambekKexp
open Lean LambekSpec LambekProof

def encodeConcDeadArmBundleExpect (p : Prog) (sites : List (Nat × List Nat × Nat))
    (policy : UInt32) : Except String ByteArray :=
  leanExprToKexp (mkApp2 (mkConst ``ConcDeadArmBundle) (toExpr p) (quoteSites sites)) policy

-- Match quoteSites, including raw literals in paths and constructor fields.
local instance : ToExpr Nat := ⟨mkRawNatLit, mkConst ``Nat⟩

instance : ToExpr ArithWrapKind where
  toTypeExpr := mkConst ``ArithWrapKind
  toExpr
    | .nuw => mkConst ``ArithWrapKind.nuw
    | .nsw => mkConst ``ArithWrapKind.nsw
    | .both => mkConst ``ArithWrapKind.both

instance : ToExpr CertFactSite where
  toTypeExpr := mkConst ``CertFactSite
  toExpr
    | .noWrap f path dst kind =>
      mkApp4 (mkConst ``CertFactSite.noWrap) (toExpr f) (toExpr path) (toExpr dst) (toExpr kind)
    | .align f path r n =>
      mkApp4 (mkConst ``CertFactSite.align) (toExpr f) (toExpr path) (toExpr r) (toExpr n)
    | .range f path r lo hi =>
      mkApp5 (mkConst ``CertFactSite.range) (toExpr f) (toExpr path) (toExpr r) (toExpr lo) (toExpr hi)

def encodeClosedCertFactBundleExpect (p : Prog) (facts : CertFactPlan)
    (policy : UInt32) : Except String ByteArray :=
  leanExprToKexp (mkApp2 (mkConst ``ClosedCertFactBundle) (toExpr p) (toExpr facts)) policy

end LambekKexp
