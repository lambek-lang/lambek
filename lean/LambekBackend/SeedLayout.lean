import LambekSpec.Syntax

namespace LambekBackend
open LambekSpec

/-- Both seeds assign one word per packed slot. Register-only vector
packages remain available in the abstract machines. -/
def wordArm (arm : PackArm) : Bool :=
  !arm.valTypes.any fun
    | .bits (.vec _) => true
    | _ => false

def wordPacks (packs : PackTable) : Bool :=
  packs.all fun p => p.2.arms.all wordArm

end LambekBackend
