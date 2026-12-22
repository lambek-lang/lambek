import LambekX86Proof.EndToEndBenchCore

namespace LambekX86Proof.EndToEndBench
open LambekSpec

-- This straight-line fixture binds exactly one fresh SSA register per
-- instruction. The destination is its zero-based position in the sequence.
private def ops0 : List (PureOp × List VReg) := [
    (.const .u64 1, []), (.const .u8 0, []), (.unop (.clz .u8), [1]), (.toWord, [2]),
    (.const .u64 8, []), (.alu .eq, [3, 4]), (.alu .and, [0, 5]), (.unop (.ctz .u8), [1]),
    (.toWord, [7]), (.alu .eq, [8, 4]), (.alu .and, [6, 9]), (.unop (.bswap .u8), [1]),
    (.toWord, [11]), (.const .u64 0, []), (.alu .eq, [12, 13]), (.alu .and, [10, 14]),
    (.const .u8 1, []), (.unop (.clz .u8), [16]), (.toWord, [17]), (.const .u64 7, []),
    (.alu .eq, [18, 19]), (.alu .and, [15, 20]), (.unop (.ctz .u8), [16]), (.toWord, [22]),
    (.alu .eq, [23, 13]), (.alu .and, [21, 24]), (.unop (.bswap .u8), [16]), (.toWord, [26]),
    (.alu .eq, [27, 0]), (.alu .and, [25, 28]), (.const .u8 128, []), (.unop (.clz .u8), [30]),
    (.toWord, [31]), (.alu .eq, [32, 13]), (.alu .and, [29, 33]), (.unop (.ctz .u8), [30]),
    (.toWord, [35]), (.alu .eq, [36, 19]), (.alu .and, [34, 37]), (.unop (.bswap .u8), [30]),
    (.toWord, [39]), (.const .u64 128, []), (.alu .eq, [40, 41]), (.alu .and, [38, 42]),
    (.const .u8 255, []), (.unop (.clz .u8), [44]), (.toWord, [45]), (.alu .eq, [46, 13]),
    (.alu .and, [43, 47]), (.unop (.ctz .u8), [44])]

private def ops50 : List (PureOp × List VReg) := [
    (.toWord, [49]), (.alu .eq, [50, 13]), (.alu .and, [48, 51]), (.unop (.bswap .u8), [44]),
    (.toWord, [53]), (.const .u64 255, []), (.alu .eq, [54, 55]), (.alu .and, [52, 56]),
    (.const .u8 239, []), (.unop (.clz .u8), [58]), (.toWord, [59]), (.alu .eq, [60, 13]),
    (.alu .and, [57, 61]), (.unop (.ctz .u8), [58]), (.toWord, [63]), (.alu .eq, [64, 13]),
    (.alu .and, [62, 65]), (.unop (.bswap .u8), [58]), (.toWord, [67]), (.const .u64 239, []),
    (.alu .eq, [68, 69]), (.alu .and, [66, 70]), (.alu .umulhi, [1, 44]), (.toWord, [72]),
    (.alu .eq, [73, 13]), (.alu .and, [71, 74]), (.alu .smulhi, [1, 44]), (.toWord, [76]),
    (.alu .eq, [77, 13]), (.alu .and, [75, 78]), (.alu .umulhi, [30, 30]), (.toWord, [80]),
    (.const .u64 64, []), (.alu .eq, [81, 82]), (.alu .and, [79, 83]), (.alu .smulhi, [30, 30]),
    (.toWord, [85]), (.alu .eq, [86, 82]), (.alu .and, [84, 87]), (.alu .umulhi, [44, 16]),
    (.toWord, [89]), (.alu .eq, [90, 13]), (.alu .and, [88, 91]), (.alu .smulhi, [44, 16]),
    (.toWord, [93]), (.alu .eq, [94, 55]), (.alu .and, [92, 95]), (.alu .umulhi, [44, 44]),
    (.toWord, [97]), (.const .u64 254, [])]

private def ops100 : List (PureOp × List VReg) := [
    (.alu .eq, [98, 99]), (.alu .and, [96, 100]), (.alu .smulhi, [44, 44]), (.toWord, [102]),
    (.alu .eq, [103, 13]), (.alu .and, [101, 104]), (.const .u8 127, []),
    (.alu .umulhi, [30, 106]), (.toWord, [107]), (.const .u64 63, []), (.alu .eq, [108, 109]),
    (.alu .and, [105, 110]), (.alu .smulhi, [30, 106]), (.toWord, [112]), (.const .u64 192, []),
    (.alu .eq, [113, 114]), (.alu .and, [111, 115]), (.const .u8 135, []),
    (.alu .umulhi, [58, 117]), (.toWord, [118]), (.const .u64 126, []), (.alu .eq, [119, 120]),
    (.alu .and, [116, 121]), (.alu .smulhi, [58, 117]), (.toWord, [123]), (.alu .eq, [124, 4]),
    (.alu .and, [122, 125]), (.const .u16 0, []), (.unop (.clz .u16), [127]), (.toWord, [128]),
    (.const .u64 16, []), (.alu .eq, [129, 130]), (.alu .and, [126, 131]),
    (.unop (.ctz .u16), [127]), (.toWord, [133]), (.alu .eq, [134, 130]), (.alu .and, [132, 135]),
    (.unop (.bswap .u16), [127]), (.toWord, [137]), (.alu .eq, [138, 13]), (.alu .and, [136, 139]),
    (.const .u16 1, []), (.unop (.clz .u16), [141]), (.toWord, [142]), (.const .u64 15, []),
    (.alu .eq, [143, 144]), (.alu .and, [140, 145]), (.unop (.ctz .u16), [141]), (.toWord, [147]),
    (.alu .eq, [148, 13])]

private def ops150 : List (PureOp × List VReg) := [
    (.alu .and, [146, 149]), (.unop (.bswap .u16), [141]), (.toWord, [151]), (.const .u64 256, []),
    (.alu .eq, [152, 153]), (.alu .and, [150, 154]), (.const .u16 32768, []),
    (.unop (.clz .u16), [156]), (.toWord, [157]), (.alu .eq, [158, 13]), (.alu .and, [155, 159]),
    (.unop (.ctz .u16), [156]), (.toWord, [161]), (.alu .eq, [162, 144]), (.alu .and, [160, 163]),
    (.unop (.bswap .u16), [156]), (.toWord, [165]), (.alu .eq, [166, 41]), (.alu .and, [164, 167]),
    (.const .u16 65535, []), (.unop (.clz .u16), [169]), (.toWord, [170]), (.alu .eq, [171, 13]),
    (.alu .and, [168, 172]), (.unop (.ctz .u16), [169]), (.toWord, [174]), (.alu .eq, [175, 13]),
    (.alu .and, [173, 176]), (.unop (.bswap .u16), [169]), (.toWord, [178]),
    (.const .u64 65535, []), (.alu .eq, [179, 180]), (.alu .and, [177, 181]),
    (.const .u16 52719, []), (.unop (.clz .u16), [183]), (.toWord, [184]), (.alu .eq, [185, 13]),
    (.alu .and, [182, 186]), (.unop (.ctz .u16), [183]), (.toWord, [188]), (.alu .eq, [189, 13]),
    (.alu .and, [187, 190]), (.unop (.bswap .u16), [183]), (.toWord, [192]),
    (.const .u64 61389, []), (.alu .eq, [193, 194]), (.alu .and, [191, 195]),
    (.alu .umulhi, [127, 169]), (.toWord, [197]), (.alu .eq, [198, 13])]

private def ops200 : List (PureOp × List VReg) := [
    (.alu .and, [196, 199]), (.alu .smulhi, [127, 169]), (.toWord, [201]), (.alu .eq, [202, 13]),
    (.alu .and, [200, 203]), (.alu .umulhi, [156, 156]), (.toWord, [205]), (.const .u64 16384, []),
    (.alu .eq, [206, 207]), (.alu .and, [204, 208]), (.alu .smulhi, [156, 156]), (.toWord, [210]),
    (.alu .eq, [211, 207]), (.alu .and, [209, 212]), (.alu .umulhi, [169, 141]), (.toWord, [214]),
    (.alu .eq, [215, 13]), (.alu .and, [213, 216]), (.alu .smulhi, [169, 141]), (.toWord, [218]),
    (.alu .eq, [219, 180]), (.alu .and, [217, 220]), (.alu .umulhi, [169, 169]), (.toWord, [222]),
    (.const .u64 65534, []), (.alu .eq, [223, 224]), (.alu .and, [221, 225]),
    (.alu .smulhi, [169, 169]), (.toWord, [227]), (.alu .eq, [228, 13]), (.alu .and, [226, 229]),
    (.const .u16 32767, []), (.alu .umulhi, [156, 231]), (.toWord, [232]), (.const .u64 16383, []),
    (.alu .eq, [233, 234]), (.alu .and, [230, 235]), (.alu .smulhi, [156, 231]), (.toWord, [237]),
    (.const .u64 49152, []), (.alu .eq, [238, 239]), (.alu .and, [236, 240]),
    (.const .u16 32775, []), (.alu .umulhi, [183, 242]), (.toWord, [243]), (.const .u64 26365, []),
    (.alu .eq, [244, 245]), (.alu .and, [241, 246]), (.alu .smulhi, [183, 242]), (.toWord, [248])]

private def ops250 : List (PureOp × List VReg) := [
    (.const .u64 6407, []), (.alu .eq, [249, 250]), (.alu .and, [247, 251]), (.const .u32 0, []),
    (.unop (.clz .u32), [253]), (.toWord, [254]), (.const .u64 32, []), (.alu .eq, [255, 256]),
    (.alu .and, [252, 257]), (.unop (.ctz .u32), [253]), (.toWord, [259]), (.alu .eq, [260, 256]),
    (.alu .and, [258, 261]), (.unop (.bswap .u32), [253]), (.toWord, [263]), (.alu .eq, [264, 13]),
    (.alu .and, [262, 265]), (.const .u32 1, []), (.unop (.clz .u32), [267]), (.toWord, [268]),
    (.const .u64 31, []), (.alu .eq, [269, 270]), (.alu .and, [266, 271]),
    (.unop (.ctz .u32), [267]), (.toWord, [273]), (.alu .eq, [274, 13]), (.alu .and, [272, 275]),
    (.unop (.bswap .u32), [267]), (.toWord, [277]), (.const .u64 16777216, []),
    (.alu .eq, [278, 279]), (.alu .and, [276, 280]), (.const .u32 2147483648, []),
    (.unop (.clz .u32), [282]), (.toWord, [283]), (.alu .eq, [284, 13]), (.alu .and, [281, 285]),
    (.unop (.ctz .u32), [282]), (.toWord, [287]), (.alu .eq, [288, 270]), (.alu .and, [286, 289]),
    (.unop (.bswap .u32), [282]), (.toWord, [291]), (.alu .eq, [292, 41]), (.alu .and, [290, 293]),
    (.const .u32 4294967295, []), (.unop (.clz .u32), [295]), (.toWord, [296]),
    (.alu .eq, [297, 13]), (.alu .and, [294, 298])]

private def ops300 : List (PureOp × List VReg) := [
    (.unop (.ctz .u32), [295]), (.toWord, [300]), (.alu .eq, [301, 13]), (.alu .and, [299, 302]),
    (.unop (.bswap .u32), [295]), (.toWord, [304]), (.const .u64 4294967295, []),
    (.alu .eq, [305, 306]), (.alu .and, [303, 307]), (.const .u32 2309737967, []),
    (.unop (.clz .u32), [309]), (.toWord, [310]), (.alu .eq, [311, 13]), (.alu .and, [308, 312]),
    (.unop (.ctz .u32), [309]), (.toWord, [314]), (.alu .eq, [315, 13]), (.alu .and, [313, 316]),
    (.unop (.bswap .u32), [309]), (.toWord, [318]), (.const .u64 4023233417, []),
    (.alu .eq, [319, 320]), (.alu .and, [317, 321]), (.alu .umulhi, [253, 295]), (.toWord, [323]),
    (.alu .eq, [324, 13]), (.alu .and, [322, 325]), (.alu .smulhi, [253, 295]), (.toWord, [327]),
    (.alu .eq, [328, 13]), (.alu .and, [326, 329]), (.alu .umulhi, [282, 282]), (.toWord, [331]),
    (.const .u64 1073741824, []), (.alu .eq, [332, 333]), (.alu .and, [330, 334]),
    (.alu .smulhi, [282, 282]), (.toWord, [336]), (.alu .eq, [337, 333]), (.alu .and, [335, 338]),
    (.alu .umulhi, [295, 267]), (.toWord, [340]), (.alu .eq, [341, 13]), (.alu .and, [339, 342]),
    (.alu .smulhi, [295, 267]), (.toWord, [344]), (.alu .eq, [345, 306]), (.alu .and, [343, 346]),
    (.alu .umulhi, [295, 295]), (.toWord, [348])]

private def ops350 : List (PureOp × List VReg) := [
    (.const .u64 4294967294, []), (.alu .eq, [349, 350]), (.alu .and, [347, 351]),
    (.alu .smulhi, [295, 295]), (.toWord, [353]), (.alu .eq, [354, 13]), (.alu .and, [352, 355]),
    (.const .u32 2147483647, []), (.alu .umulhi, [282, 357]), (.toWord, [358]),
    (.const .u64 1073741823, []), (.alu .eq, [359, 360]), (.alu .and, [356, 361]),
    (.alu .smulhi, [282, 357]), (.toWord, [363]), (.const .u64 3221225472, []),
    (.alu .eq, [364, 365]), (.alu .and, [362, 366]), (.const .u32 2147483655, []),
    (.alu .umulhi, [309, 368]), (.toWord, [369]), (.const .u64 1154868987, []),
    (.alu .eq, [370, 371]), (.alu .and, [367, 372]), (.alu .smulhi, [309, 368]), (.toWord, [374]),
    (.const .u64 992614661, []), (.alu .eq, [375, 376]), (.alu .and, [373, 377]),
    (.unop (.clz .u64), [13]), (.toWord, [379]), (.alu .eq, [380, 82]), (.alu .and, [378, 381]),
    (.unop (.ctz .u64), [13]), (.toWord, [383]), (.alu .eq, [384, 82]), (.alu .and, [382, 385]),
    (.unop (.bswap .u64), [13]), (.toWord, [387]), (.alu .eq, [388, 13]), (.alu .and, [386, 389]),
    (.unop (.clz .u64), [0]), (.toWord, [391]), (.alu .eq, [392, 109]), (.alu .and, [390, 393]),
    (.unop (.ctz .u64), [0]), (.toWord, [395]), (.alu .eq, [396, 13]), (.alu .and, [394, 397]),
    (.unop (.bswap .u64), [0])]

private def ops400 : List (PureOp × List VReg) := [
    (.toWord, [399]), (.const .u64 72057594037927936, []), (.alu .eq, [400, 401]),
    (.alu .and, [398, 402]), (.const .u64 9223372036854775808, []), (.unop (.clz .u64), [404]),
    (.toWord, [405]), (.alu .eq, [406, 13]), (.alu .and, [403, 407]), (.unop (.ctz .u64), [404]),
    (.toWord, [409]), (.alu .eq, [410, 109]), (.alu .and, [408, 411]),
    (.unop (.bswap .u64), [404]), (.toWord, [413]), (.alu .eq, [414, 41]), (.alu .and, [412, 415]),
    (.const .u64 18446744073709551615, []), (.unop (.clz .u64), [417]), (.toWord, [418]),
    (.alu .eq, [419, 13]), (.alu .and, [416, 420]), (.unop (.ctz .u64), [417]), (.toWord, [422]),
    (.alu .eq, [423, 13]), (.alu .and, [421, 424]), (.unop (.bswap .u64), [417]), (.toWord, [426]),
    (.alu .eq, [427, 417]), (.alu .and, [425, 428]), (.const .u64 81985529216486895, []),
    (.unop (.clz .u64), [430]), (.toWord, [431]), (.alu .eq, [432, 19]), (.alu .and, [429, 433]),
    (.unop (.ctz .u64), [430]), (.toWord, [435]), (.alu .eq, [436, 13]), (.alu .and, [434, 437]),
    (.unop (.bswap .u64), [430]), (.toWord, [439]), (.const .u64 17279655951921914625, []),
    (.alu .eq, [440, 441]), (.alu .and, [438, 442]), (.alu .umulhi, [13, 417]), (.toWord, [444]),
    (.alu .eq, [445, 13]), (.alu .and, [443, 446]), (.alu .smulhi, [13, 417]), (.toWord, [448])]

private def ops450 : List (PureOp × List VReg) := [
    (.alu .eq, [449, 13]), (.alu .and, [447, 450]), (.alu .umulhi, [404, 404]), (.toWord, [452]),
    (.const .u64 4611686018427387904, []), (.alu .eq, [453, 454]), (.alu .and, [451, 455]),
    (.alu .smulhi, [404, 404]), (.toWord, [457]), (.alu .eq, [458, 454]), (.alu .and, [456, 459]),
    (.alu .umulhi, [417, 0]), (.toWord, [461]), (.alu .eq, [462, 13]), (.alu .and, [460, 463]),
    (.alu .smulhi, [417, 0]), (.toWord, [465]), (.alu .eq, [466, 417]), (.alu .and, [464, 467]),
    (.alu .umulhi, [417, 417]), (.toWord, [469]), (.const .u64 18446744073709551614, []),
    (.alu .eq, [470, 471]), (.alu .and, [468, 472]), (.alu .smulhi, [417, 417]), (.toWord, [474]),
    (.alu .eq, [475, 13]), (.alu .and, [473, 476]), (.const .u64 9223372036854775807, []),
    (.alu .umulhi, [404, 478]), (.toWord, [479]), (.const .u64 4611686018427387903, []),
    (.alu .eq, [480, 481]), (.alu .and, [477, 482]), (.alu .smulhi, [404, 478]), (.toWord, [484]),
    (.const .u64 13835058055282163712, []), (.alu .eq, [485, 486]), (.alu .and, [483, 487]),
    (.const .u64 9223372036854775815, []), (.alu .umulhi, [430, 489]), (.toWord, [490]),
    (.const .u64 40992764608243447, []), (.alu .eq, [491, 492]), (.alu .and, [488, 493]),
    (.alu .smulhi, [430, 489]), (.toWord, [495]), (.const .u64 18405751309101308168, []),
    (.alu .eq, [496, 497]), (.alu .and, [494, 498])]

def bitops_mulhi : Prog :=
  let ops := ops0 ++ ops50 ++ ops100 ++ ops150 ++ ops200 ++ ops250 ++
    ops300 ++ ops350 ++ ops400 ++ ops450
  let body := ops.zipIdx.foldr (fun ((op, args), d) next =>
    Expr.step (.pure op args d) next) (.ret [499] [0] {})
  ⟨[], [], [], [], [], [⟨0, .fast, {}, [], [(0, .effect .io)], [.bits (.int .u64)],
    [.effect .io], body, 500, 2, 0⟩], 0, false, false, false, none, .w64⟩

end LambekX86Proof.EndToEndBench
