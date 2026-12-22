import LambekX86Proof.EndToEndCheck

namespace LambekX86Proof.EndToEndTests
open LambekSpec LambekBackend

def accepts (p : Prog) (plan : CertLivePlan := []) : Bool :=
  match compileNativeElfCertified p plan with
  | .ok _ => true
  | .error msg => dbg_trace "{msg}"
                  false

end LambekX86Proof.EndToEndTests
