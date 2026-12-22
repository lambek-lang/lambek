import LambekX86Proof.EndToEndBenchCore

namespace LambekX86Proof.EndToEndBench
open LambekSpec

-- Constructor snapshots keep the text parser out of kernel reduction.
-- EndToEndBench checks them against the canonical LIR files.

def option_box : Prog :=
  ⟨[], [(0, ⟨0, .nicheNull 0, 1, [⟨{}, [], [], []⟩, ⟨⟨[0], [], [], [], [0, 1]⟩, [.ptr (.bits (.int .u64)
    false) (.cell 0) (.var 0) (.var 1)], [.isOne 8 (.var 0) (.var 1)], [.base 0 (.var 0) (.var 1), .mem
    (.bits (.int .u64) false) 0 (.var 0) (.var 1) (.read (.share .one))]⟩], true, true⟩)], [], [], [],
    [⟨0, .fast, {}, [], [], [.bits (.int .u64)], [],
        .step (.pure (.const .u64 8) [] 0) <|
        .step (.pure (.const .u64 99) [] 1) <|
        .step (.mem (.mkPack 0 [] 0 0 {} none [2] (some 1) [] [] [])) <|
        .branch (.brOpenPack 0 [] 0 none [2] (some 1) [⟨{}, [], [], []⟩, ⟨⟨[0], [], [], [], [0, 1]⟩, [3],
          [4], [2, 3]⟩]) [.branch (.brNz 0 5) [.branch (.brAllocCell 5 0 8 1 2 3 6 7 8 4 5) [.branch
          (.brDivLen 6 8 9) [.branch (.brUnconsLen 9 4 10 11 12) [
        .step (.mem (.freeCell 7 5 4)) (.ret [1] [] {}), .branch (.brUnconsLen 12 5 13 14 15) [
        .step (.ghost (.castPosVal 16 13 11 false)) <|
        .step (.ghost (.castMem (.bits (.int .u64) false) 17 7 8 9 4 6)) <|
        .step (.pure (.const .u64 34) [] 18) <|
        .step (.mem (.put 17 16 6 7 [] none [18] none)) <|
        .step (.mem (.mkPack 0 [] 1 1 ⟨[(0, 1)], [], [], [], [(0, .var 2), (1, .var 3)]⟩ none [19] (some 8)
          [17] [16] [5, 7])) <|
        .branch (.brOpenPack 0 [] 1 none [19] (some 8) [⟨{}, [], [], []⟩, ⟨⟨[2], [], [], [], [6, 7]⟩, [20],
          [21], [9, 10]⟩]) [.ret [1] [] {}, .step (.mem (.load 20 21 10 [] none [22] none)) <|
        .step (.ghost (.dropMem 10 11)) <|
        .step (.ghost (.uncastMem 23 20 (some (11, 12)))) <|
        .step (.mem (.freeCell 23 9 12)) (.ret [22] [] {})], .step (.mem (.freeCell 7 5 4)) (.ret
          [1] [] {})]], .step (.mem (.freeCell 7 5 4)) (.ret [1] [] {})], .ret [1] [] {}], .ret [1] [] {}],
          .step (.mem (.load 3 4 3 [] none [24] none)) <|
        .step (.ghost (.dropMem 3 13)) <|
        .step (.ghost (.uncastMem 25 3 (some (13, 14)))) <|
        .step (.mem (.freeCell 25 2 14)) (.ret [1] [] {})],
      26, 15, 2⟩], 0, false, false, false, none, .w64⟩

def array : Prog :=
  ⟨[], [(0, ⟨0, .unit, 3, [⟨⟨[0], [], [], [], [0, 1]⟩, [.ptr (.bits (.int .u64) false) (.cell 0) (.var 0)
    (.var 1), .len 8 (.var 0) (.var 1), .len 8 (.var 0) (.var 1)], [], [.base 0 (.var 0) (.var 1), .mem
    (.bits (.int .u64) false) 0 (.var 0) (.var 1) (.read (.share .one))]⟩], true, true⟩)], [], [], [],
    [⟨0, .fast, {}, [], [], [.bits (.int .u64)], [],
        .step (.pure (.const .u64 99) [] 0) <|
        .step (.pure (.const .u64 24) [] 1) <|
        .step (.pure (.const .u64 8) [] 2) <|
        .step (.pure (.const .u64 0) [] 3) <|
        .step (.pure (.const .u64 1) [] 4) <|
        .step (.pure (.const .u64 10) [] 5) <|
        .branch (.brNz 1 6) [.branch (.brAllocCell 6 2 8 0 0 1 7 8 9 1 2) [.branch (.brDivLen 7 8 10) [
        .step (.ghost (.castMem (.bits (.int .u64) false) 11 8 9 10 1 3)) <|
        .branch (.brUnconsLen 10 2 12 13 14) [
        .step (.ghost (.uncastMem 15 11 (some (3, 4)))) <|
        .step (.mem (.freeCell 15 2 4)) (.ret [0] [] {}), .step (.mem (.oneLen 16 13)) <|
        .step (.mem (.ptrSplit 17 18 8 11 16 14)) <|
        .step (.ghost (.memSplit 3 5 6 16 14)) <|
        .step (.mem (.put 17 13 5 7 [] none [3] none)) <|
        .branch (.brUnconsLen 14 3 19 20 21) [
        .step (.ghost (.dropMem 7 8)) <|
        .step (.ghost (.joinMem 8 6 9)) <|
        .step (.ghost (.uncastMem 22 11 (some (9, 10)))) <|
        .step (.mem (.freeCell 22 2 10)) (.ret [0] [] {}), .step (.mem (.oneLen 23 20)) <|
        .step (.mem (.ptrSplit 24 25 8 18 23 21)) <|
        .step (.ghost (.memSplit 6 11 12 23 21)) <|
        .step (.mem (.put 24 20 11 13 [] none [3] none)) <|
        .branch (.brUnconsLen 21 4 26 27 28) [
        .step (.ghost (.dropMem 7 14)) <|
        .step (.ghost (.dropMem 13 15)) <|
        .step (.ghost (.joinMem 14 15 16)) <|
        .step (.ghost (.joinMem 16 12 17)) <|
        .step (.ghost (.uncastMem 29 11 (some (17, 18)))) <|
        .step (.mem (.freeCell 29 2 18)) (.ret [0] [] {}), .step (.mem (.oneLen 30 27)) <|
        .step (.mem (.ptrSplit 31 32 8 25 30 28)) <|
        .step (.ghost (.memSplit 12 19 20 30 28)) <|
        .step (.mem (.put 31 27 19 21 [] none [3] none)) <|
        .branch (.brUnconsLen 28 5 33 34 35) [
        .step (.ghost (.joinMem 7 13 22)) <|
        .step (.ghost (.joinMem 22 21 23)) <|
        .step (.ghost (.castPosCap 33 false 20 24)) <|
        .step (.ghost (.emptyMem true 24 25)) <|
        .step (.ghost (.castPosCap 33 false 23 26)) <|
        .step (.ghost (.joinMem 26 25 27)) <|
        .step (.mem (.mkPack 0 [] 0 0 ⟨[(0, 0)], [], [], [], [(0, .var 0), (1, .var 1)]⟩ none [36, 37, 38]
          (some 28) [11, 10, 10] [] [2, 27])) <|
        .step (.mem (.openPack 0 [] 0 ⟨[1], [], [], [], [6, 7]⟩ [36, 37, 38] (some 28) [39, 40, 41] [] [29,
          30])) (.loop [3, 3] [0, 29, 30] {} [(42, .bits (.int .u64)), (43, .bits (.int .u64))] [(31,
          .stackTop 0 0), (32, .base 1 (.var 6) (.var 7)), (33, .mem (.bits (.int .u64) false) 1 (.var 6)
          (.var 7) (.read (.share .one)))] {} <|
        .branch (.brLt 42 41 44) [
        .step (.mem (.splitIdxPos 45 46 47 8 9 44 41)) <|
        .step (.mem (.oneLen 48 46)) <|
        .step (.mem (.lenJoin 49 48 47)) <|
        .step (.mem (.ptrSplit 50 51 8 39 45 49)) <|
        .step (.mem (.ptrSplit 52 53 8 51 48 47)) <|
        .step (.ghost (.memSplit 33 34 35 45 49)) <|
        .step (.ghost (.memSplit 35 36 37 48 47)) <|
        .step (.pure (.alu .add) [42, 4] 54) <|
        .step (.pure (.alu .mul) [54, 5] 55) <|
        .step (.mem (.store 52 46 36 [] none [55])) <|
        .step (.ghost (.joinMem 34 36 38)) <|
        .step (.ghost (.joinMem 38 37 39)) (.contLoop [54, 43] [31, 32, 39] {}), .loop [3, 3]
          [31, 32, 33] {} [(56, .bits (.int .u64)), (57, .bits (.int .u64))] [(40, .stackTop 0 0), (41,
          .base 1 (.var 6) (.var 7)), (42, .mem (.bits (.int .u64) false) 1 (.var 6) (.var 7) (.read (.share
          .one)))] {} <|
        .branch (.brLt 56 40 58) [
        .step (.mem (.splitIdxPos 59 60 61 10 11 58 40)) <|
        .step (.mem (.oneLen 62 60)) <|
        .step (.mem (.lenJoin 63 62 61)) <|
        .step (.mem (.ptrSplit 64 65 8 39 59 63)) <|
        .step (.mem (.ptrSplit 66 67 8 65 62 61)) <|
        .step (.ghost (.memSplit 42 43 44 59 63)) <|
        .step (.ghost (.memSplit 44 45 46 62 61)) <|
        .step (.pure (.alu .add) [56, 4] 68) <|
        .step (.mem (.load 66 60 45 [] none [69] none)) <|
        .step (.pure (.alu .add) [57, 69] 70) <|
        .step (.ghost (.joinMem 43 45 47)) <|
        .step (.ghost (.joinMem 47 46 48)) (.contLoop [68, 70] [40, 41, 48] {}), .step (.ghost
          (.dropMem 42 49)) <|
        .step (.ghost (.uncastMem 71 39 (some (49, 50)))) <|
        .step (.mem (.freeCell 71 41 50)) (.ret [57] [] {})]]), .step (.ghost (.dropMem 7 51)) <|
        .step (.ghost (.dropMem 13 52)) <|
        .step (.ghost (.dropMem 21 53)) <|
        .step (.ghost (.joinMem 51 52 54)) <|
        .step (.ghost (.joinMem 54 53 55)) <|
        .step (.ghost (.joinMem 55 20 56)) <|
        .step (.ghost (.uncastMem 72 11 (some (56, 57)))) <|
        .step (.mem (.freeCell 72 2 57)) (.ret [0] [] {})]]]], .step (.mem (.freeCell 8
          2 1)) (.ret [0] [] {})], .ret [0] [] {}], .ret [0] [] {}],
      73, 58, 1⟩], 0, false, false, false, none, .w64⟩

end LambekX86Proof.EndToEndBench
