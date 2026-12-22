import LambekSpec.RichFacts

namespace LambekSpec.RichFacts.Tests
open Verify

private def word : V := .bits (.int .u64)

private def program (fs : List Func) : Prog :=
  { schema := [], packs := [], sigs := [], statics := [], externs := [], funcs := fs, main := 0 }

private def lo := PosExpr.var 0
private def hi := PosExpr.var 1
private def cell (c : Nat) : V := .ptr byte (.cell c) lo hi
private def cells : Func :=
  let caps : List C := [.mem byte 0 lo hi .uninit,.mem byte 1 lo hi full,
    .mem byte 2 lo hi (.read (.share .half)),.mem byte 3 lo hi (.read .imm),
    .mem byte 4 lo hi full,.mem byte 5 hi lo full,.poolCap (.var 0) (.share .one) .rw]
  { id := 0
    quant := {forallNoms := ⟨[0,1,2,3,4,5],[0],[],[],[],[]⟩, forallPos := [0,1]}
    paramVals := [(0,cell 0),(1,.align 0 lo 8),(2,cell 1),(3,cell 2),(4,cell 3),
      (5,cell 4),(6,cell 4),(7,cell 5),(8,.ptr byte (.pool .static) lo hi),
      (9,.ptr byte (.pool (.var 0)) lo hi)]
    paramCaps := caps.zipIdx.map Prod.swap
    retVals := [], retCaps := caps, body := .ret [] (List.range caps.length) {}
    numVals := 10, numCaps := caps.length + 1, numPacks := 0 }

#guard ((extractProgFacts (program [cells])).bind (·.lookupFunc? 0)).any fun ff =>
  ff.nonnullParams == [0,2,3,4,5,6,7,8,9] &&
  ff.noaliasParams == [0,2] && ff.alignFacts == [(0,8)] && ff.staticLoadPtrs == [8] &&
  ff.readonlyPoolParams == [8] && ff.roPoolPtrs.isEmpty &&
  (ff.valFacts.lookup 2).any (fun z => decide (z.ptrClass = some (.exclusiveCell 1))) &&
  (ff.valFacts.lookup 3).any (fun z => decide (z.ptrClass = some (.sharedCell 2))) &&
  (ff.valFacts.lookup 9).any (fun z => decide (z.ptrClass = some (.dynamicPool 0 (some .rw))))

-- A byte buffer and a u32 array flank a read-only pool pointer. The array's
-- spare capacity precedes its initialized prefix in the capability list.
def splitCells : Func :=
  let mid := PosExpr.var 2
  let u32 : E := .bits (.int .u32)
  let caps : List C := [
    .mem byte 0 lo mid full, .mem byte 0 mid hi .uninit, .base 0 lo hi,
    .poolCap (.var 0) (.share .one) (.ro true),
    .mem u32 1 mid hi .uninit, .base 1 lo hi, .mem u32 1 lo mid full,
    -- Fractional prefix, another pointer to the prefix, and a gap.
    .mem byte 2 lo mid (.read (.share .half)), .mem byte 2 mid hi .uninit, .base 2 lo hi,
    .mem byte 3 lo mid full, .mem byte 3 mid hi .uninit, .base 3 lo hi,
    .mem byte 4 lo mid full, .mem byte 4 (.var 3) hi .uninit, .base 4 lo hi]
  { id := 0
    quant := {forallNoms := ⟨[0,1,2,3,4],[0],[],[],[],[]⟩, forallPos := [0,1,2,3]}
    paramVals := [(0,cell 0),(1,.ptr byte (.pool (.var 0)) lo hi),(2,.ptr u32 (.cell 1) lo hi),
      (3,cell 2),(4,cell 3),(5,.ptr byte (.cell 3) lo mid),(6,cell 4)]
    paramCaps := caps.zipIdx.map Prod.swap
    retVals := [], retCaps := caps, body := .ret [] (List.range caps.length) {}
    numVals := 7, numCaps := caps.length + 1, numPacks := 0 }

#guard ((extractProgFacts (program [splitCells])).bind (·.lookupFunc? 0)).any fun ff =>
  ff.noaliasParams == [0,2] && ff.readonlyPoolParams == [1] &&
  (ff.valFacts.lookup 0).any (fun z => decide (z.ptrClass = some (.exclusiveCell 0))) &&
  (ff.valFacts.lookup 3).any (fun z => decide (z.ptrClass = some (.sharedCell 2))) &&
  (ff.valFacts.lookup 4).any (fun z => decide (z.ptrClass = some (.sharedCell 3)))

-- Exercise the verifier and the fact extractor together. The two levels
-- reuse local cell and pack indices. A formal pool flows through both arms.
private def octet : ElemTy PackPool := .bits (.int .u8) true

private def pairArm : PackArm :=
  { existsQuant := {cells := [0,1], pos := [0,1,2]}
    valTypes := [.ptr octet (.cell 0) lo hi, .ptr octet (.cell 1) lo hi,
      .ptr octet (.pool (.param 0)) lo hi]
    hiddenCaps := [.base 0 lo hi, .mem octet 0 lo (.var 2) full,
      .mem octet 0 (.var 2) hi .uninit, .base 1 lo hi, .mem octet 1 lo hi .uninit] }

private def nestedArm : PackArm :=
  { existsQuant := {packs := [0]}
    valTypes := [.packSlot 0 [.param 0] 0 0, .packSlot 0 [.param 0] 0 1]
    hiddenCaps := [.packCap 0 [.param 0] 0] }

private def single (a : PackArm) : PackDecl :=
  {poolArity := 1, disc := .unit, slotCount := a.valTypes.length, arms := [a]}

private def packFacts (packs : PackTable) (vs : List V) (cs : List C) : Option FuncFacts := do
  let f : Func := {
    id := 0, quant := {forallNoms := ⟨[0],[0],[],[0,1],[],[]⟩, forallPos := [0,1]}
    paramVals := vs.zipIdx.map Prod.swap, paramCaps := cs.zipIdx.map Prod.swap
    retVals := [], retCaps := cs, body := .ret [] (List.range cs.length) {}
    numVals := vs.length, numCaps := cs.length + 1, numPacks := 2 }
  (← extractProgFacts {program [f] with packs}).lookupFunc? 0

private def slot (k pv j : Nat) : V := .packSlot k [.var 0] pv j
private def cap (k pv : Nat) : C := .packCap k [.var 0] pv
private def pairTable : PackTable := [(0,single pairArm)]

#guard (packFacts pairTable [slot 0 0 0,slot 0 0 1,slot 0 0 2,word] [cap 0 0]).any fun ff =>
  ff.noaliasParams == [0,1] && ff.nonnullParams == [0,1,2]

-- Both sibling slots of the same nested pack, a separate top-level pack,
-- a direct cell and a direct pool pointer.
#guard (packFacts (pairTable ++ [(1,single nestedArm)])
    [slot 1 0 0,slot 1 0 1,slot 0 1 0,cell 0,.ptr byte (.pool (.var 0)) lo hi,word]
    [cap 0 1,.mem byte 0 lo hi full,cap 1 0]).any fun ff =>
  ff.noaliasParams == [0,1,2,3] && ff.nonnullParams == [0,1,2,3,4]

private def copyArm : PackArm :=
  {existsQuant := {pos := [0,1]}, valTypes := [.ptr octet (.pool (.param 0)) lo hi]}

#guard (packFacts [(0,single copyArm)] [slot 0 0 0] []).any fun ff =>
  (single copyArm).isCopy && ff.noaliasParams.isEmpty && ff.nonnullParams == [0]

private def borrowed : V := .packSlot 0 [.var 0] 0 0 false (.ro (.var 0))

#guard (packFacts pairTable [borrowed] [cap 0 0]).any fun ff =>
  ff.noaliasParams.isEmpty && ff.nonnullParams.isEmpty

#guard (packFacts pairTable [slot 0 0 0,borrowed] [cap 0 0]).any fun ff =>
  ff.noaliasParams.isEmpty && ff.nonnullParams == [0]

#guard (packFacts pairTable [slot 0 0 0,slot 0 0 0,slot 0 0 1] [cap 0 0]).any fun ff =>
  ff.noaliasParams == [2] && ff.nonnullParams == [0,1,2]

private def sumDecl (disc : PackDisc) : PackDecl :=
  {single pairArm with disc, arms := [{valTypes := []},pairArm]}

#guard (packFacts [(0,sumDecl (.nicheNull 0))] [slot 0 0 0] [cap 0 0]).any fun ff =>
  ff.noaliasParams.isEmpty && ff.nonnullParams.isEmpty
#guard (packFacts [(0,sumDecl .tag)] [slot 0 0 0] [cap 0 0]).any fun ff =>
  ff.noaliasParams.isEmpty && ff.nonnullParams.isEmpty

-- Base alone does not cover the bytes. A duplicate value in the arm also
-- disqualifies the slot even when only one copy crosses the function boundary.
#guard (packFacts [(0,single {pairArm with hiddenCaps := [.base 0 lo hi,.base 1 lo hi]})]
    [slot 0 0 0] [cap 0 0]).any fun ff =>
  ff.noaliasParams.isEmpty && ff.nonnullParams == [0]
#guard (packFacts [(0,single {pairArm with valTypes := pairArm.valTypes ++ [.ptr octet (.cell 0) lo hi]})]
    [slot 0 0 0,slot 0 0 1] [cap 0 0]).any fun ff =>
  ff.noaliasParams == [1] && ff.nonnullParams == [0,1]

private def duplicateInner := {nestedArm with
  valTypes := nestedArm.valTypes ++ [ValTy.packSlot (P := PackPool) 0 [.param 0] 0 0]}
private def borrowedInner := {nestedArm with
  valTypes := [.packSlot 0 [.param 0] 0 0 false (.ro (.param 0))]}

#guard (packFacts (pairTable ++ [(1,single duplicateInner)]) [slot 1 0 0] [cap 1 0]).any fun ff =>
  ff.noaliasParams.isEmpty && ff.nonnullParams == [0]
#guard (packFacts (pairTable ++ [(1,single borrowedInner)]) [slot 1 0 0] [cap 1 0]).any fun ff =>
  ff.noaliasParams.isEmpty && ff.nonnullParams.isEmpty

-- Missing, mismatched and repeated authorities fail independently of pointer shape.
#guard (packFacts pairTable [slot 0 0 0] []).any fun ff =>
  ff.noaliasParams.isEmpty && ff.nonnullParams == [0]
#guard (packFacts pairTable [slot 0 0 0] [.packCap 0 [.static] 0]).any fun ff =>
  ff.noaliasParams.isEmpty && ff.nonnullParams == [0]
#guard (packFacts pairTable [slot 0 0 0] [cap 0 0,cap 0 0]).any fun ff =>
  ff.noaliasParams.isEmpty && ff.nonnullParams == [0]
#guard (packFacts [] [cell 0] [.mem byte 0 lo hi full,.mem byte 0 lo hi full]).any fun ff =>
  ff.noaliasParams.isEmpty && ff.nonnullParams == [0]

-- Both arms split the same pointer. Only the first has the alignment witness.
private def scopedAlign : Func :=
  { id := 0, quant := {forallNoms := ⟨[0],[],[],[],[],[]⟩, forallPos := [0,1]}
    paramVals := [(0,cell 0),(1,.len 1 lo hi),(2,.len 1 hi hi)]
    paramCaps := [], retVals := [], retCaps := []
    body := .branch (.brAligned 0 16 3)
      [.step (.mem (.ptrSplit 4 5 1 0 1 2)) (.ret [] [] {}),
       .step (.mem (.ptrSplit 6 7 1 0 1 2)) (.ret [] [] {})]
    numVals := 8, numCaps := 1, numPacks := 0 }

#guard (extractProgFacts (program [scopedAlign])).any fun pf =>
  !pf.noAddrObs && (pf.lookupFunc? 0).any fun ff => ff.alignFacts == [(4,16)]

private def tailTest (extra : Bool) : Option FuncFacts := do
  let g : Func := {id := 1, paramVals := [], paramCaps := [], retVals := [], retCaps := []
                   body := .ret [] [] {}, numVals := 0, numCaps := 1, numPacks := 0}
  let f := {g with
    id := 0, body := .tailCall (.direct 1) [] [] {} {},
    paramVals := if extra then [(0,word)] else [], numVals := if extra then 1 else 0}
  (← extractProgFacts (program [f,g])).lookupFunc? 0

#guard (tailTest false).any fun ff => ff.sigMatchTailCalls == [1]
#guard (tailTest true).any fun ff => ff.sigMatchTailCalls.isEmpty
#guard (extractProgFacts (program [{cells with numVals := 0}])).isNone

end LambekSpec.RichFacts.Tests
