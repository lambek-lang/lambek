import LambekX86Proof.EndToEndCheck

namespace LambekX86Proof.EndToEndTests
open LambekSpec LambekBackend

def accepts (p : Prog) (plan : CertLivePlan := []) : Bool :=
  match compileNativeElfCertified p plan with
  | .ok _ => true
  | .error msg => dbg_trace "{msg}"
                  false

private def staticRead : Prog :=
  let f : Func := {
    id := 0, paramVals := [], paramCaps := [], retVals := [.bits (.int .u64)], retCaps := []
    numVals := 10, numCaps := 2, numPacks := 0
    body := .step (.mem (.staticPtr 0 1 0 1 0)) <|
      .branch (.brTakeBytes 1 1 2 2 3) [
        .step (.ghost (.staticCap 1)) <|
        .step (.mem (.oneLen 4 2)) <|
        .step (.mem (.ptrSplit 5 6 1 0 4 3)) <|
        .step (.mem (.load 5 2 1 [] none [7] none)) <|
        .step (.ghost (.dropImm 1)) <|
        .step (.pure .toWord [7] 8) (.ret [8] [] {}),
        .step (.pure (.const .u64 0) [] 9) (.ret [9] [] {})] }
  { schema := [], packs := [], sigs := [], externs := [], main := 0, funcs := [f]
    statics := [⟨0,1,.bits (.int .u8) true,[73],[]⟩] }

#guard (verifyProg staticRead).isOk && accepts staticRead
#guard (compileNativeElfCertified staticRead).toOption.any fun elf =>
  (checkElfLayout elf).any fun view => view.isDyn && view.roRange.any (fun (_,_,bs) => bs == [73#8])

end LambekX86Proof.EndToEndTests
