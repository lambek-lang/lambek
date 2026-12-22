import LambekX86Proof.ValFlatTemplatesMemBoundary
import LambekX86Proof.ValFlatTemplatesMemBridge
import LambekX86Proof.ValFlatTemplatesMemStep

/-!
# Scalar memory and transfer templates

The public rules live in `Flat.Mem`. A `Window` relates a contiguous portion of a
native block to checked sites and their exact entry-relative endpoints.
`stepParts` factors a lowered step and `stepBlock` composes its input reloads,
the selected instruction rule and its output saves.

* `simpleLoad`, `simpleStore` and the stack rules connect the instruction
  dispatcher to the access or local-address template. `indexedHeap` supplies
  lookup consistency and freshness from a well-formed heap.
* `checkedSlots` extracts frame geometry. `stackAllocChecked` uses the selected
  frame slot and the placement of the other live blocks.
* `callSlots` supplies the two words below SP for a call and an alignment push.
  I/O additionally needs its decimal buffer. `simpleAlloc`, `simpleFree` and
  `simpleIo` expose the runtime instruction sequences.
* `AbiWP` splits argument and result transfers around the register shuffle.
  `EdgeWP` uses the full home permutation, including identities. To supply its
  static routing premise one can evaluate `checkHomes` on a list of observable
  destinations and apply `checkedHomes`. `setupCall` handles the hidden
  result address and `returns` covers direct, incoming and sret destinations.
-/
namespace LambekX86Proof.Flat

export Mem (load store stackAlloc stackAllocChecked stackFree allocCell freeCell ioEmit
  reloadCode reloads saveCode shuffle memCopy toMem emitHome scheduleHomes
  sendEdge edgeMoves sendValues sendOverlap receive setupCall returns copyBlock stepParts stepBlock)

end LambekX86Proof.Flat
