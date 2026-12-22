import LambekX86Proof.EndToEndBenchCore

namespace LambekX86Proof.EndToEndBench
open LambekSpec

-- Constructor snapshots keep the text parser out of kernel reduction.
-- EndToEndBench checks them against the canonical LIR files.

def forest : Prog :=
  ⟨[], [], [], [], [],
    [⟨0, .fast, {}, [(0, .bits (.int .u64))], [], [.bits (.int .u32)], [],
        .step (.pure (.const .u64 16) [] 1) (
        .step (.pure (.alu .lt) [0, 1] 2) (
        .branch (.brSwitch 2 1) [
        .step (.pure (.const .u64 1) [] 3) (
        .step (.pure (.alu .shr) [0, 3] 4) (
        .step (.pure (.unop (.trunc .u32)) [4] 5) (.ret [5] [] {}))), .step (.pure (.unop (.trunc .u32)) [0]
          6) (.ret [6] [] {})])),
      7, 1, 0⟩,
      ⟨1, .fast, ⟨⟨[0], [], [], [], [], []⟩, [0, 1], [], {}⟩, [(0, .ptr (.bits (.int .u32) false) (.cell 0)
        (.var 0) (.var 1)), (1, .len 4 (.var 0) (.var 1)), (2, .bits (.int .u64))], [(0, .mem (.bits (.int
        .u32) false) 0 (.var 0) (.var 1) (.read (.share .one)))], [], [.mem (.bits (.int .u32) false) 0
        (.var 0) (.var 1) (.read (.share .one))],
        .step (.pure (.const .u64 0) [] 3) (.loop [3] [0, 1] {} [(4, .bits (.int .u64))] [(2, .mem (.bits
          (.int .u32) false) 0 (.var 0) (.var 1) (.read (.share .one))), (3, .stackTop 0 0)] {} (
        .step (.pure (.alu .lt) [4, 2] 5) (
        .branch (.brSwitch 5 1) [.ret [] [2] {}, .branch (.brLt 4 1 6) [.call (.direct 0) [4] [] [7] [] {}
          {} (
        .step (.mem (.splitIdxPos 8 9 10 2 3 6 1)) (
        .step (.mem (.oneLen 11 9)) (
        .step (.mem (.lenJoin 12 11 10)) (
        .step (.mem (.ptrSplit 13 14 4 0 8 12)) (
        .step (.mem (.ptrSplit 15 16 4 14 11 10)) (
        .step (.ghost (.memSplit 2 4 5 8 12)) (
        .step (.ghost (.memSplit 5 6 7 11 10)) (
        .step (.mem (.store 15 9 6 [] none [7])) (
        .step (.ghost (.joinMem 6 7 8)) (
        .step (.ghost (.joinMem 4 8 9)) (
        .step (.pure (.const .u64 1) [] 17) (
        .step (.pure (.alu .add) [4, 17] 18) (.contLoop [18] [9, 3] {}))))))))))))), .ret [] [2] {}]]))),
      19, 10, 0⟩,
      ⟨2, .fast, ⟨⟨[0], [], [], [], [], []⟩, [0, 1], [], {}⟩, [(0, .ptr (.bits (.int .u32) false) (.cell 0)
        (.var 0) (.var 1)), (1, .len 4 (.var 0) (.var 1)), (2, .bits (.int .u64)), (3, .bits (.int .u64)),
        (4, .bits (.int .u64))], [(0, .mem (.bits (.int .u32) false) 0 (.var 0) (.var 1) (.read (.share
        .one)))], [.bits (.int .u64)], [.mem (.bits (.int .u32) false) 0 (.var 0) (.var 1) (.read (.share
        .one))],
        .loop [2, 3, 4] [0, 1] {} [(5, .bits (.int .u64)), (6, .bits (.int .u64)), (7, .bits (.int .u64))]
          [(2, .mem (.bits (.int .u32) false) 0 (.var 0) (.var 1) (.read (.share .one))), (3, .stackTop 0
          0)] {} (
        .branch (.brNz 6 8) [.branch (.brLt 5 1 9) [
        .step (.mem (.splitIdxPos 10 11 12 2 3 9 1)) (
        .step (.mem (.oneLen 13 11)) (
        .step (.mem (.lenJoin 14 13 12)) (
        .step (.mem (.ptrSplit 15 16 4 0 10 14)) (
        .step (.mem (.ptrSplit 17 18 4 16 13 12)) (
        .step (.ghost (.memSplit 2 4 5 10 14)) (
        .step (.ghost (.memSplit 5 6 7 13 12)) (
        .step (.mem (.load 17 11 6 [] none [19] none)) (
        .step (.ghost (.joinMem 6 7 8)) (
        .step (.ghost (.joinMem 4 8 9)) (
        .step (.pure .toWord [19] 20) (
        .step (.pure (.alu .eq) [20, 5] 21) (
        .branch (.brSwitch 21 1) [
        .step (.pure (.const .u64 1) [] 22) (
        .step (.pure (.alu .sub) [6, 22] 23) (
        .step (.pure (.const .u64 1) [] 24) (
        .step (.pure (.alu .add) [7, 24] 25) (.contLoop [20, 23, 25] [9, 3] {})))), .step (.pure (.const
          .u64 31) [] 26) (
        .step (.pure (.alu .mul) [5, 26] 27) (
        .step (.pure (.alu .add) [27, 7] 28) (.ret [28] [9] {})))])))))))))))), .step (.pure (.const .u64 0)
          [] 29) (.ret [29] [2] {})], .step (.pure (.const .u64 31) [] 30) (
        .step (.pure (.alu .mul) [5, 30] 31) (
        .step (.pure (.alu .add) [31, 7] 32) (.ret [32] [2] {})))]),
      33, 10, 0⟩,
      ⟨3, .fast, ⟨⟨[0], [], [], [], [], []⟩, [0, 1], [], {}⟩, [(0, .ptr (.bits (.int .u32) false) (.cell 0)
        (.var 0) (.var 1)), (1, .len 4 (.var 0) (.var 1)), (2, .bits (.int .u64))], [(0, .mem (.bits (.int
        .u32) false) 0 (.var 0) (.var 1) (.read (.share .one)))], [.bits (.int .u64)], [.mem (.bits (.int
        .u32) false) 0 (.var 0) (.var 1) (.read (.share .one))],
        .step (.pure (.const .u64 0) [] 3) (
        .step (.pure (.const .u64 0) [] 4) (.loop [3, 4] [0, 1] {} [(5, .bits (.int .u64)), (6, .bits (.int
          .u64))] [(2, .mem (.bits (.int .u32) false) 0 (.var 0) (.var 1) (.read (.share .one))), (3,
          .stackTop 0 0)] {} (
        .step (.pure (.alu .lt) [5, 2] 7) (
        .branch (.brSwitch 7 1) [.ret [6] [2] {}, .step (.pure (.const .u64 64) [] 8) (
        .step (.pure (.const .u64 0) [] 9) (.call (.direct 2) [0, 1, 5, 8, 9] [2] [10] [4] ⟨[(0, 0)], [],
          [], [], [], [(0, .var 0), (1, .var 1)], []⟩ {} (
        .step (.pure (.const .u64 1) [] 11) (
        .step (.pure (.alu .add) [5, 11] 12) (
        .step (.pure (.alu .add) [6, 10] 13) (.contLoop [12, 13] [4, 3] {}))))))])))),
      14, 5, 0⟩,
      ⟨4, .fast, ⟨⟨[0], [], [], [], [], []⟩, [0, 1], [], {}⟩, [(0, .ptr (.bits (.int .u32) false) (.cell 0)
        (.var 0) (.var 1)), (1, .len 4 (.var 0) (.var 1)), (2, .bits (.int .u64)), (3, .bits (.int .u64))],
        [(0, .mem (.bits (.int .u32) false) 0 (.var 0) (.var 1) (.read (.share .one)))], [.bits (.int
        .u64)], [.mem (.bits (.int .u32) false) 0 (.var 0) (.var 1) (.read (.share .one))],
        .step (.pure (.const .u64 0) [] 4) (.loop [3, 4] [0, 1] {} [(5, .bits (.int .u64)), (6, .bits (.int
          .u64))] [(2, .mem (.bits (.int .u32) false) 0 (.var 0) (.var 1) (.read (.share .one))), (3,
          .stackTop 0 0)] {} (
        .branch (.brNz 5 7) [.call (.direct 3) [0, 1, 2] [2] [8] [4] ⟨[(0, 0)], [], [], [], [], [(0, .var
          0), (1, .var 1)], []⟩ {} (
        .step (.pure (.const .u64 1) [] 9) (
        .step (.pure (.alu .sub) [5, 9] 10) (
        .step (.pure (.alu .add) [6, 8] 11) (.contLoop [10, 11] [4, 3] {})))), .ret [6] [2] {}])),
      12, 5, 0⟩,
      ⟨5, .fast, {}, [], [], [.bits (.int .u64)], [],
        .step (.pure (.const .u64 64) [] 0) (
        .step (.pure (.const .u64 4) [] 1) (
        .step (.pure (.const .u64 4611686018427387903) [] 2) (
        .step (.pure (.alu .le) [0, 2] 3) (
        .step (.pure (.alu .mul) [0, 1] 4) (
        .step (.pure (.alu .mul) [4, 3] 5) (.jp 1 [] [(1, .stackTop 0 0)] {} (
        .step (.pure (.const .u64 0) [] 6) (.ret [6] [] {})) (
        .branch (.brNz 5 7) [.branch (.brAllocCell 7 1 4 0 0 1 8 9 10 2 3) [.branch (.brDivLen 8 4 11) [
        .step (.ghost (.castMem (.bits (.int .u32) false) 12 9 10 11 2 4)) (.jp 5 [] [(5, .mem (.bits (.int
          .u32) false) 0 (.var 0) (.var 1) (.read (.share .one))), (6, .base 0 (.var 0) (.var 1)), (7,
          .stackTop 0 0)] {} (.call (.direct 1) [12, 11, 0] [5] [] [8] ⟨[(0, 0)], [], [], [], [], [(0, .var
          0), (1, .var 1)], []⟩ {} (
        .step (.pure (.const .u64 1) [] 13) (.call (.direct 4) [12, 11, 0, 13] [8] [14] [9] ⟨[(0, 0)], [],
          [], [], [], [(0, .var 0), (1, .var 1)], []⟩ {} (
        .step (.ghost (.dropMem 9 10)) (
        .step (.ghost (.uncastMem 15 12 (some (10, 11)))) (
        .step (.mem (.freeCell 15 6 11)) (.ret [14] [] {}))))))) (
        .step (.pure (.const .u32 0) [] 16) (
        .step (.mem (.zeroLen 17 4 11 false)) (
        .step (.ghost (.memSplit 4 12 13 17 11)) (
        .step (.ghost (.emptyMem true 12 14)) (.loop [17, 11] [14, 13, 3, 0] ⟨[], [], [], [], [(2, .var 0)]⟩
          [(18, .len 4 (.var 0) (.var 2)), (19, .len 4 (.var 2) (.var 1))] [(15, .mem (.bits (.int .u32)
          false) 0 (.var 0) (.var 2) (.read (.share .one))), (16, .mem (.bits (.int .u32) false) 0 (.var 2)
          (.var 1) .uninit), (17, .base 0 (.var 0) (.var 1)), (18, .stackTop 0 0)] ⟨[], [], [], [], [2]⟩ (
        .branch (.brUnconsLen 19 3 20 21 22) [
        .step (.ghost (.castPosCap 20 true 16 19)) (
        .step (.ghost (.emptyMem true 19 20)) (
        .step (.ghost (.joinMem 15 20 21)) (
        .step (.ghost (.castPosCap 20 false 21 22)) (.jmp 5 [] [22, 17, 18] {})))), .step (.mem (.oneLen 23
          21)) (
        .step (.mem (.ptrSplit 24 25 4 12 18 19)) (
        .step (.mem (.ptrSplit 26 27 4 25 23 22)) (
        .step (.ghost (.memSplit 16 23 24 23 22)) (
        .step (.mem (.put 26 21 23 25 [] none [16] none)) (
        .step (.ghost (.joinMem 15 25 26)) (
        .step (.mem (.lenJoin 28 18 23)) (.contLoop [28, 22] [26, 24, 17, 18] ⟨[], [], [], [], [(2, .var
          3)]⟩)))))))]))))))), .step (.mem (.freeCell 9 3 2)) (.jmp 1 [] [0] {})], .jmp 1 [] [0] {}], .jmp 1
          [] [0] {}]))))))),
      29, 27, 0⟩,
      ⟨6, .fast, {}, [], [], [.bits (.int .u64)], [],
        .step (.pure (.const .u64 4096) [] 0) (
        .step (.pure (.const .u64 4) [] 1) (
        .step (.pure (.const .u64 4611686018427387903) [] 2) (
        .step (.pure (.alu .le) [0, 2] 3) (
        .step (.pure (.alu .mul) [0, 1] 4) (
        .step (.pure (.alu .mul) [4, 3] 5) (.jp 1 [] [(1, .stackTop 0 0)] {} (
        .step (.pure (.const .u64 0) [] 6) (.ret [6] [] {})) (
        .branch (.brNz 5 7) [.branch (.brAllocCell 7 1 4 0 0 1 8 9 10 2 3) [.branch (.brDivLen 8 4 11) [
        .step (.ghost (.castMem (.bits (.int .u32) false) 12 9 10 11 2 4)) (.jp 5 [] [(5, .mem (.bits (.int
          .u32) false) 0 (.var 0) (.var 1) (.read (.share .one))), (6, .base 0 (.var 0) (.var 1)), (7,
          .stackTop 0 0)] {} (.call (.direct 1) [12, 11, 0] [5] [] [8] ⟨[(0, 0)], [], [], [], [], [(0, .var
          0), (1, .var 1)], []⟩ {} (
        .step (.pure (.const .u64 2000) [] 13) (.call (.direct 4) [12, 11, 0, 13] [8] [14] [9] ⟨[(0, 0)],
          [], [], [], [], [(0, .var 0), (1, .var 1)], []⟩ {} (
        .step (.ghost (.dropMem 9 10)) (
        .step (.ghost (.uncastMem 15 12 (some (10, 11)))) (
        .step (.mem (.freeCell 15 6 11)) (.ret [14] [] {}))))))) (
        .step (.pure (.const .u32 0) [] 16) (
        .step (.mem (.zeroLen 17 4 11 false)) (
        .step (.ghost (.memSplit 4 12 13 17 11)) (
        .step (.ghost (.emptyMem true 12 14)) (.loop [17, 11] [14, 13, 3, 0] ⟨[], [], [], [], [(2, .var 0)]⟩
          [(18, .len 4 (.var 0) (.var 2)), (19, .len 4 (.var 2) (.var 1))] [(15, .mem (.bits (.int .u32)
          false) 0 (.var 0) (.var 2) (.read (.share .one))), (16, .mem (.bits (.int .u32) false) 0 (.var 2)
          (.var 1) .uninit), (17, .base 0 (.var 0) (.var 1)), (18, .stackTop 0 0)] ⟨[], [], [], [], [2]⟩ (
        .branch (.brUnconsLen 19 3 20 21 22) [
        .step (.ghost (.castPosCap 20 true 16 19)) (
        .step (.ghost (.emptyMem true 19 20)) (
        .step (.ghost (.joinMem 15 20 21)) (
        .step (.ghost (.castPosCap 20 false 21 22)) (.jmp 5 [] [22, 17, 18] {})))), .step (.mem (.oneLen 23
          21)) (
        .step (.mem (.ptrSplit 24 25 4 12 18 19)) (
        .step (.mem (.ptrSplit 26 27 4 25 23 22)) (
        .step (.ghost (.memSplit 16 23 24 23 22)) (
        .step (.mem (.put 26 21 23 25 [] none [16] none)) (
        .step (.ghost (.joinMem 15 25 26)) (
        .step (.mem (.lenJoin 28 18 23)) (.contLoop [28, 22] [26, 24, 17, 18] ⟨[], [], [], [], [(2, .var
          3)]⟩)))))))]))))))), .step (.mem (.freeCell 9 3 2)) (.jmp 1 [] [0] {})], .jmp 1 [] [0] {}], .jmp 1
          [] [0] {}]))))))),
      29, 27, 0⟩], 5, false, false, false, none, .w64⟩

end LambekX86Proof.EndToEndBench
