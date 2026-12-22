import LambekX86Proof.EndToEndBenchCore

namespace LambekX86Proof.EndToEndBench
open LambekSpec

-- Constructor snapshots keep the text parser out of kernel reduction.
-- EndToEndBench checks them against the canonical LIR files.

def fib : Prog :=
  ⟨[], [], [], [], [],
    [⟨0, .fast, {}, [], [(0, .effect .io)], [.bits (.int .u64)], [.effect .io],
        .step (.pure (.const .u64 0) [] 0) <|
        .step (.pure (.const .u64 1) [] 1) <|
        .step (.pure (.const .u64 10) [] 2) (.loop [0, 1, 2, 0] [0, 1] {} [(3, .bits (.int .u64)), (4, .bits
          (.int .u64)), (5, .bits (.int .u64)), (6, .bits (.int .u64))] [(2, .effect .io), (3, .stackTop 0
          0)] {} <|
        .branch (.brNz 5 7) [.branch (.brNz 6 8) [
        .step (.pure (.alu .add) [3, 4] 9) <|
        .step (.pure (.alu .sub) [5, 1] 10) (.contLoop [3, 9, 10, 0] [2, 3] {}), .contLoop [4, 3, 5, 1] [2,
          3] {}], .step (.effect (.ioEmit 3 2)) (.ret [3] [2] {})]),
      11, 4, 0⟩], 0, false, false, false, none, .w64⟩

def fibOpt : Prog :=
  ⟨[], [], [], [], [],
    [⟨0, .fast, {}, [], [(0, .effect .io)], [.bits (.int .u64)], [.effect .io],
        .step (.pure (.const .u64 0) [] 0) <|
        .step (.pure (.const .u64 1) [] 1) <|
        .step (.pure (.const .u64 10) [] 2) (.loop [0, 1, 2, 0] [0, 1] {} [(3, .bits (.int .u64)), (4, .bits
          (.int .u64)), (5, .bits (.int .u64)), (6, .bits (.int .u64))] [(2, .effect .io), (3, .stackTop 0
          0)] {} <|
        .branch (.brNz 6 7) [
        .step (.pure (.alu .add) [3, 4] 8) <|
        .step (.pure (.alu .sub) [5, 1] 9) <|
        .branch (.brNz 9 10) [.contLoop [3, 8, 9, 0] [2, 3] {}, .step (.effect (.ioEmit 3 2)) (.ret [3] [2]
          {})], .branch (.brNz 5 11) [.contLoop [4, 3, 5, 1] [2, 3] {}, .step (.effect (.ioEmit 4 2))
          (.ret [4] [2] {})]]),
      12, 4, 0⟩], 0, false, false, false, none, .w64⟩

def stack_align32 : Prog :=
  ⟨[], [], [], [], [],
    [⟨0, .fast, {}, [], [], [.bits (.int .u64)], [],
        .step (.mem (.pushStack 7 8 0 0 1 1 0 1 2 0 1 2 3)) <|
        .step (.mem (.pushStack 32 32 1 2 3 2 3 4 5 1 4 5 6)) <|
        .step (.pure (.const .u64 31) [] 6) <|
        .step (.pure .ptrAddr [4] 7) <|
        .step (.pure (.alu .and) [7, 6] 8) <|
        .branch (.brAligned 4 32 9) [
        .step (.mem (.popStack 4 4 5 6 7)) <|
        .step (.mem (.popStack 1 7 2 3 8)) (.ret [8] [] {}), .step (.mem (.popStack 4 4 5 6 9)) <|
        .step (.mem (.popStack 1 9 2 3 10)) (.ret [6] [] {})],
      10, 11, 0⟩], 0, false, false, false, none, .w64⟩

def stack_align32Opt : Prog :=
  ⟨[], [], [], [], [],
    [⟨0, .fast, {}, [], [], [.bits (.int .u64)], [],
        .step (.mem (.pushStack 7 8 0 0 1 1 0 1 2 0 1 2 3)) <|
        .step (.mem (.pushStack 32 32 1 2 3 2 3 4 5 1 4 5 6)) <|
        .step (.pure (.const .u64 31) [] 6) <|
        .step (.pure .ptrAddr [4] 7) <|
        .step (.pure (.alu .and) [7, 6] 8) <|
        .step (.mem (.popStack 4 4 5 6 7)) <|
        .step (.mem (.popStack 1 7 2 3 8)) (.ret [8] [] {}),
      9, 9, 0⟩], 0, false, false, false, none, .w64⟩

def vtable : Prog :=
  ⟨[], [(0, ⟨0, .unit, 1, [⟨{}, [.fnPtr 0], [], []⟩], true, true⟩)], [(0, ⟨{}, [.bits (.int .u64)], [],
    [.bits (.int .u64)], []⟩)], [⟨9, 8, .pack 0 [] [.word false], [0, 0, 0, 0, 0, 0, 0, 0], [.fnPtr 0 1]⟩],
    [],
    [⟨0, .fast, {}, [], [], [.bits (.int .u64)], [],
        .step (.mem (.staticPtr 0 1 0 1 9)) <|
        .step (.pure (.const .u64 37) [] 2) <|
        .branch (.brUnconsLen 1 2 3 4 5) [.ret [2] [] {}, .step (.ghost (.staticCap 1)) <|
        .step (.mem (.oneLen 6 4)) <|
        .step (.mem (.ptrSplit 7 8 8 0 6 5)) <|
        .step (.mem (.load 7 4 1 [] none [9] (some (0, none)))) <|
        .step (.ghost (.dropImm 1)) <|
        .step (.mem (.openPack 0 [] 0 {} [9] none [10] [] [])) (.call (.indirect 10) [2] [] [11] [] {} {}
          (.ret [11] [] {}))],
      12, 2, 1⟩,
      ⟨1, .fast, {}, [(0, .bits (.int .u64))], [], [.bits (.int .u64)], [],
        .step (.pure (.const .u64 5) [] 1) <|
        .step (.pure (.alu .add) [0, 1] 2) (.ret [2] [] {}),
      3, 1, 0⟩], 0, false, false, false, none, .w64⟩

def box : Prog :=
  ⟨[], [(0, ⟨0, .unit, 1, [⟨⟨[0], [], [], [], [0, 1]⟩, [.ptr (.bits (.int .u64) false) (.cell 0) (.var 0)
    (.var 1)], [.isOne 8 (.var 0) (.var 1)], [.base 0 (.var 0) (.var 1), .mem (.bits (.int .u64) false) 0
    (.var 0) (.var 1) (.read (.share .one))]⟩], true, true⟩)], [], [], [],
    [⟨0, .fast, {}, [], [], [.bits (.int .u64)], [],
        .step (.pure (.const .u64 8) [] 0) <|
        .step (.pure (.const .u64 99) [] 1) <|
        .branch (.brNz 0 2) [.branch (.brAllocCell 2 0 8 0 0 1 3 4 5 1 2) [.branch (.brDivLen 3 8 6)
          [.branch (.brUnconsLen 6 2 7 8 9) [
        .step (.mem (.freeCell 4 2 1)) (.ret [1] [] {}), .branch (.brUnconsLen 9 3 10 11 12) [
        .step (.ghost (.castPosVal 13 10 8 false)) <|
        .step (.ghost (.castMem (.bits (.int .u64) false) 14 4 5 6 1 3)) <|
        .step (.pure (.const .u64 34) [] 15) <|
        .step (.mem (.put 14 13 3 4 [] none [15] none)) <|
        .step (.mem (.mkPack 0 [] 0 0 ⟨[(0, 0)], [], [], [], [(0, .var 0), (1, .var 1)]⟩ none [16] (some 5)
          [14] [13] [2, 4])) <|
        .step (.mem (.openPack 0 [] 0 ⟨[1], [], [], [], [4, 5]⟩ [16] (some 5) [17] [18] [6, 7])) <|
        .step (.mem (.load 17 18 7 [] none [19] none)) <|
        .step (.pure (.alu .add) [19, 0] 20) <|
        .step (.mem (.store 17 18 7 [] none [20])) <|
        .step (.mem (.load 17 18 7 [] none [21] none)) <|
        .step (.ghost (.dropMem 7 8)) <|
        .step (.ghost (.uncastMem 22 17 (some (8, 9)))) <|
        .step (.mem (.freeCell 22 6 9)) (.ret [21] [] {}), .step (.mem (.freeCell 4 2 1)) (.ret
          [1] [] {})]], .step (.mem (.freeCell 4 2 1)) (.ret [1] [] {})], .ret [1] [] {}], .ret [1] []
          {}],
      23, 10, 1⟩], 0, false, false, false, none, .w64⟩

end LambekX86Proof.EndToEndBench
