theory LambekWord
  imports "HOL-Library.Word"
begin

ML_file "code_lambek.ML"

unbundle bit_operations_syntax

type_synonym u8 = "8 word"
type_synonym u16 = "16 word"
type_synonym u32 = "32 word"
type_synonym u64 = "64 word"

abbreviation max_word :: "'a::len word" where "max_word \<equiv> -1"

subsection \<open>Unsigned 8-bit words\<close>

definition u8_add :: "u8 \<Rightarrow> u8 \<Rightarrow> u8" where
  "u8_add x y = x + y"
definition u8_sub :: "u8 \<Rightarrow> u8 \<Rightarrow> u8" where
  "u8_sub x y = x - y"
definition u8_mul :: "u8 \<Rightarrow> u8 \<Rightarrow> u8" where
  "u8_mul x y = x * y"
definition u8_div :: "u8 \<Rightarrow> u8 \<Rightarrow> u8" where
  "u8_div x y = x div y"
definition u8_mod :: "u8 \<Rightarrow> u8 \<Rightarrow> u8" where
  "u8_mod x y = x mod y"
definition u8_and :: "u8 \<Rightarrow> u8 \<Rightarrow> u8" where
  "u8_and x y = x AND y"
definition u8_or :: "u8 \<Rightarrow> u8 \<Rightarrow> u8" where
  "u8_or x y = x OR y"
definition u8_xor :: "u8 \<Rightarrow> u8 \<Rightarrow> u8" where
  "u8_xor x y = x XOR y"
definition u8_complement :: "u8 \<Rightarrow> u8" where
  "u8_complement x = NOT x"
definition u8_shl :: "u8 \<Rightarrow> u8 \<Rightarrow> u8" where
  "u8_shl x k = push_bit (unat (k AND 7)) x"
definition u8_shr :: "u8 \<Rightarrow> u8 \<Rightarrow> u8" where
  "u8_shr x k = drop_bit (unat (k AND 7)) x"
definition u8_eq :: "u8 \<Rightarrow> u8 \<Rightarrow> bool" where
  "u8_eq x y = (x = y)"
definition u8_lt :: "u8 \<Rightarrow> u8 \<Rightarrow> bool" where
  "u8_lt x y = (x < y)"
definition u8_le :: "u8 \<Rightarrow> u8 \<Rightarrow> bool" where
  "u8_le x y = (x \<le> y)"
definition u8_of_u8 :: "u8 \<Rightarrow> u8" where
  "u8_of_u8 x = ucast x"
definition u8_of_u16 :: "u16 \<Rightarrow> u8" where
  "u8_of_u16 x = ucast x"
definition u8_of_u32 :: "u32 \<Rightarrow> u8" where
  "u8_of_u32 x = ucast x"
definition u8_of_u64 :: "u64 \<Rightarrow> u8" where
  "u8_of_u64 x = ucast x"

subsection \<open>Unsigned 16-bit words\<close>

definition u16_add :: "u16 \<Rightarrow> u16 \<Rightarrow> u16" where
  "u16_add x y = x + y"
definition u16_sub :: "u16 \<Rightarrow> u16 \<Rightarrow> u16" where
  "u16_sub x y = x - y"
definition u16_mul :: "u16 \<Rightarrow> u16 \<Rightarrow> u16" where
  "u16_mul x y = x * y"
definition u16_div :: "u16 \<Rightarrow> u16 \<Rightarrow> u16" where
  "u16_div x y = x div y"
definition u16_mod :: "u16 \<Rightarrow> u16 \<Rightarrow> u16" where
  "u16_mod x y = x mod y"
definition u16_and :: "u16 \<Rightarrow> u16 \<Rightarrow> u16" where
  "u16_and x y = x AND y"
definition u16_or :: "u16 \<Rightarrow> u16 \<Rightarrow> u16" where
  "u16_or x y = x OR y"
definition u16_xor :: "u16 \<Rightarrow> u16 \<Rightarrow> u16" where
  "u16_xor x y = x XOR y"
definition u16_complement :: "u16 \<Rightarrow> u16" where
  "u16_complement x = NOT x"
definition u16_shl :: "u16 \<Rightarrow> u16 \<Rightarrow> u16" where
  "u16_shl x k = push_bit (unat (k AND 15)) x"
definition u16_shr :: "u16 \<Rightarrow> u16 \<Rightarrow> u16" where
  "u16_shr x k = drop_bit (unat (k AND 15)) x"
definition u16_eq :: "u16 \<Rightarrow> u16 \<Rightarrow> bool" where
  "u16_eq x y = (x = y)"
definition u16_lt :: "u16 \<Rightarrow> u16 \<Rightarrow> bool" where
  "u16_lt x y = (x < y)"
definition u16_le :: "u16 \<Rightarrow> u16 \<Rightarrow> bool" where
  "u16_le x y = (x \<le> y)"
definition u16_of_u8 :: "u8 \<Rightarrow> u16" where
  "u16_of_u8 x = ucast x"
definition u16_of_u16 :: "u16 \<Rightarrow> u16" where
  "u16_of_u16 x = ucast x"
definition u16_of_u32 :: "u32 \<Rightarrow> u16" where
  "u16_of_u32 x = ucast x"
definition u16_of_u64 :: "u64 \<Rightarrow> u16" where
  "u16_of_u64 x = ucast x"

subsection \<open>Unsigned 32-bit words\<close>

definition u32_add :: "u32 \<Rightarrow> u32 \<Rightarrow> u32" where
  "u32_add x y = x + y"
definition u32_sub :: "u32 \<Rightarrow> u32 \<Rightarrow> u32" where
  "u32_sub x y = x - y"
definition u32_mul :: "u32 \<Rightarrow> u32 \<Rightarrow> u32" where
  "u32_mul x y = x * y"
definition u32_div :: "u32 \<Rightarrow> u32 \<Rightarrow> u32" where
  "u32_div x y = x div y"
definition u32_mod :: "u32 \<Rightarrow> u32 \<Rightarrow> u32" where
  "u32_mod x y = x mod y"
definition u32_and :: "u32 \<Rightarrow> u32 \<Rightarrow> u32" where
  "u32_and x y = x AND y"
definition u32_or :: "u32 \<Rightarrow> u32 \<Rightarrow> u32" where
  "u32_or x y = x OR y"
definition u32_xor :: "u32 \<Rightarrow> u32 \<Rightarrow> u32" where
  "u32_xor x y = x XOR y"
definition u32_complement :: "u32 \<Rightarrow> u32" where
  "u32_complement x = NOT x"
definition u32_shl :: "u32 \<Rightarrow> u32 \<Rightarrow> u32" where
  "u32_shl x k = push_bit (unat (k AND 31)) x"
definition u32_shr :: "u32 \<Rightarrow> u32 \<Rightarrow> u32" where
  "u32_shr x k = drop_bit (unat (k AND 31)) x"
definition u32_eq :: "u32 \<Rightarrow> u32 \<Rightarrow> bool" where
  "u32_eq x y = (x = y)"
definition u32_lt :: "u32 \<Rightarrow> u32 \<Rightarrow> bool" where
  "u32_lt x y = (x < y)"
definition u32_le :: "u32 \<Rightarrow> u32 \<Rightarrow> bool" where
  "u32_le x y = (x \<le> y)"
definition u32_of_u8 :: "u8 \<Rightarrow> u32" where
  "u32_of_u8 x = ucast x"
definition u32_of_u16 :: "u16 \<Rightarrow> u32" where
  "u32_of_u16 x = ucast x"
definition u32_of_u32 :: "u32 \<Rightarrow> u32" where
  "u32_of_u32 x = ucast x"
definition u32_of_u64 :: "u64 \<Rightarrow> u32" where
  "u32_of_u64 x = ucast x"

subsection \<open>Unsigned 64-bit words\<close>

definition u64_add :: "u64 \<Rightarrow> u64 \<Rightarrow> u64" where
  "u64_add x y = x + y"
definition u64_sub :: "u64 \<Rightarrow> u64 \<Rightarrow> u64" where
  "u64_sub x y = x - y"
definition u64_mul :: "u64 \<Rightarrow> u64 \<Rightarrow> u64" where
  "u64_mul x y = x * y"
definition u64_div :: "u64 \<Rightarrow> u64 \<Rightarrow> u64" where
  "u64_div x y = x div y"
definition u64_mod :: "u64 \<Rightarrow> u64 \<Rightarrow> u64" where
  "u64_mod x y = x mod y"
definition u64_and :: "u64 \<Rightarrow> u64 \<Rightarrow> u64" where
  "u64_and x y = x AND y"
definition u64_or :: "u64 \<Rightarrow> u64 \<Rightarrow> u64" where
  "u64_or x y = x OR y"
definition u64_xor :: "u64 \<Rightarrow> u64 \<Rightarrow> u64" where
  "u64_xor x y = x XOR y"
definition u64_complement :: "u64 \<Rightarrow> u64" where
  "u64_complement x = NOT x"
definition u64_shl :: "u64 \<Rightarrow> u64 \<Rightarrow> u64" where
  "u64_shl x k = push_bit (unat (k AND 63)) x"
definition u64_shr :: "u64 \<Rightarrow> u64 \<Rightarrow> u64" where
  "u64_shr x k = drop_bit (unat (k AND 63)) x"
definition u64_eq :: "u64 \<Rightarrow> u64 \<Rightarrow> bool" where
  "u64_eq x y = (x = y)"
definition u64_lt :: "u64 \<Rightarrow> u64 \<Rightarrow> bool" where
  "u64_lt x y = (x < y)"
definition u64_le :: "u64 \<Rightarrow> u64 \<Rightarrow> bool" where
  "u64_le x y = (x \<le> y)"
definition u64_of_u8 :: "u8 \<Rightarrow> u64" where
  "u64_of_u8 x = ucast x"
definition u64_of_u16 :: "u16 \<Rightarrow> u64" where
  "u64_of_u16 x = ucast x"
definition u64_of_u32 :: "u32 \<Rightarrow> u64" where
  "u64_of_u32 x = ucast x"
definition u64_of_u64 :: "u64 \<Rightarrow> u64" where
  "u64_of_u64 x = ucast x"

subsection \<open>Bit operations\<close>

definition clz32 :: "u32 \<Rightarrow> u32" where
  "clz32 x = of_nat (length (takeWhile (\<lambda>i. \<not> bit x i) (rev [0..<32])))"
definition ctz32 :: "u32 \<Rightarrow> u32" where
  "ctz32 x = of_nat (length (takeWhile (\<lambda>i. \<not> bit x i) [0..<32]))"
definition popcnt32 :: "u32 \<Rightarrow> u32" where
  "popcnt32 x = of_nat (length (filter (bit x) [0..<32]))"
definition select32 :: "u32 \<Rightarrow> u32 \<Rightarrow> u32 \<Rightarrow> u32" where
  "select32 cond a b = (if cond = 0 then b else a)"
definition clz64 :: "u64 \<Rightarrow> u64" where
  "clz64 x = of_nat (length (takeWhile (\<lambda>i. \<not> bit x i) (rev [0..<64])))"
definition ctz64 :: "u64 \<Rightarrow> u64" where
  "ctz64 x = of_nat (length (takeWhile (\<lambda>i. \<not> bit x i) [0..<64]))"
definition popcnt64 :: "u64 \<Rightarrow> u64" where
  "popcnt64 x = of_nat (length (filter (bit x) [0..<64]))"
definition select64 :: "u64 \<Rightarrow> u64 \<Rightarrow> u64 \<Rightarrow> u64" where
  "select64 cond a b = (if cond = 0 then b else a)"

definition bswap16 :: "u16 \<Rightarrow> u16" where
  "bswap16 x =
    foldl (\<lambda>acc i. push_bit 8 acc OR (drop_bit (8 * i) x AND 255)) 0 [0..<2]"
definition bswap32 :: "u32 \<Rightarrow> u32" where
  "bswap32 x =
    foldl (\<lambda>acc i. push_bit 8 acc OR (drop_bit (8 * i) x AND 255)) 0 [0..<4]"
definition bswap64 :: "u64 \<Rightarrow> u64" where
  "bswap64 x =
    foldl (\<lambda>acc i. push_bit 8 acc OR (drop_bit (8 * i) x AND 255)) 0 [0..<8]"

text \<open>After 64 steps even the highest input bit has left the 32-bit accumulator.\<close>
definition bit_reverse :: "u32 \<Rightarrow> u32 \<Rightarrow> u32" where
  "bit_reverse bits x =
    foldl (\<lambda>acc i. push_bit 1 acc OR (drop_bit i x AND 1)) 0 [0..<unat (min bits 64)]"
definition umulhi64 :: "u64 \<Rightarrow> u64 \<Rightarrow> u64" where
  "umulhi64 x y = word_of_int ((uint x * uint y) div 2^64)"
definition smulhi64 :: "u64 \<Rightarrow> u64 \<Rightarrow> u64" where
  "smulhi64 x y = word_of_int (((sint x * sint y) mod 2^128) div 2^64)"

lemma u64_div_zero: "u64_div x 0 = 0"
  by (simp add: u64_div_def)
lemma u64_mod_zero: "u64_mod x 0 = x"
  by (simp add: u64_mod_def)
lemma u64_shl_width: "u64_shl x 64 = x"
  by (simp add: u64_shl_def)
lemma u64_complement_zero: "u64_complement 0 = max_word"
  by (simp add: u64_complement_def not_eq_complement)
lemma select64_zero: "select64 0 a b = b"
  by (simp add: select64_def)
lemma select64_one: "select64 1 a b = a"
  by (simp add: select64_def)

code_printing
  constant "u8_add" \<rightharpoonup> (LambekIR) "u8add"
| constant "u8_sub" \<rightharpoonup> (LambekIR) "u8sub"
| constant "u8_mul" \<rightharpoonup> (LambekIR) "u8mul"
| constant "u8_div" \<rightharpoonup> (LambekIR) "u8div"
| constant "u8_mod" \<rightharpoonup> (LambekIR) "u8mod"
| constant "u8_and" \<rightharpoonup> (LambekIR) "u8and"
| constant "u8_or" \<rightharpoonup> (LambekIR) "u8or"
| constant "u8_xor" \<rightharpoonup> (LambekIR) "u8xor"
| constant "u8_complement" \<rightharpoonup> (LambekIR) "u8complement"
| constant "u8_shl" \<rightharpoonup> (LambekIR) "u8shl"
| constant "u8_shr" \<rightharpoonup> (LambekIR) "u8shr"
| constant "u8_eq" \<rightharpoonup> (LambekIR) "u8eq"
| constant "u8_lt" \<rightharpoonup> (LambekIR) "u8lt"
| constant "u8_le" \<rightharpoonup> (LambekIR) "u8le"
| constant "u8_of_u8" \<rightharpoonup> (LambekIR) "u8ofu8"
| constant "u8_of_u16" \<rightharpoonup> (LambekIR) "u8ofu16"
| constant "u8_of_u32" \<rightharpoonup> (LambekIR) "u8ofu32"
| constant "u8_of_u64" \<rightharpoonup> (LambekIR) "u8ofu64"
| constant "u16_add" \<rightharpoonup> (LambekIR) "u16add"
| constant "u16_sub" \<rightharpoonup> (LambekIR) "u16sub"
| constant "u16_mul" \<rightharpoonup> (LambekIR) "u16mul"
| constant "u16_div" \<rightharpoonup> (LambekIR) "u16div"
| constant "u16_mod" \<rightharpoonup> (LambekIR) "u16mod"
| constant "u16_and" \<rightharpoonup> (LambekIR) "u16and"
| constant "u16_or" \<rightharpoonup> (LambekIR) "u16or"
| constant "u16_xor" \<rightharpoonup> (LambekIR) "u16xor"
| constant "u16_complement" \<rightharpoonup> (LambekIR) "u16complement"
| constant "u16_shl" \<rightharpoonup> (LambekIR) "u16shl"
| constant "u16_shr" \<rightharpoonup> (LambekIR) "u16shr"
| constant "u16_eq" \<rightharpoonup> (LambekIR) "u16eq"
| constant "u16_lt" \<rightharpoonup> (LambekIR) "u16lt"
| constant "u16_le" \<rightharpoonup> (LambekIR) "u16le"
| constant "u16_of_u8" \<rightharpoonup> (LambekIR) "u16ofu8"
| constant "u16_of_u16" \<rightharpoonup> (LambekIR) "u16ofu16"
| constant "u16_of_u32" \<rightharpoonup> (LambekIR) "u16ofu32"
| constant "u16_of_u64" \<rightharpoonup> (LambekIR) "u16ofu64"
| constant "u32_add" \<rightharpoonup> (LambekIR) "u32add"
| constant "u32_sub" \<rightharpoonup> (LambekIR) "u32sub"
| constant "u32_mul" \<rightharpoonup> (LambekIR) "u32mul"
| constant "u32_div" \<rightharpoonup> (LambekIR) "u32div"
| constant "u32_mod" \<rightharpoonup> (LambekIR) "u32mod"
| constant "u32_and" \<rightharpoonup> (LambekIR) "u32and"
| constant "u32_or" \<rightharpoonup> (LambekIR) "u32or"
| constant "u32_xor" \<rightharpoonup> (LambekIR) "u32xor"
| constant "u32_complement" \<rightharpoonup> (LambekIR) "u32complement"
| constant "u32_shl" \<rightharpoonup> (LambekIR) "u32shl"
| constant "u32_shr" \<rightharpoonup> (LambekIR) "u32shr"
| constant "u32_eq" \<rightharpoonup> (LambekIR) "u32eq"
| constant "u32_lt" \<rightharpoonup> (LambekIR) "u32lt"
| constant "u32_le" \<rightharpoonup> (LambekIR) "u32le"
| constant "u32_of_u8" \<rightharpoonup> (LambekIR) "u32ofu8"
| constant "u32_of_u16" \<rightharpoonup> (LambekIR) "u32ofu16"
| constant "u32_of_u32" \<rightharpoonup> (LambekIR) "u32ofu32"
| constant "u32_of_u64" \<rightharpoonup> (LambekIR) "u32ofu64"
| constant "u64_add" \<rightharpoonup> (LambekIR) "u64add"
| constant "u64_sub" \<rightharpoonup> (LambekIR) "u64sub"
| constant "u64_mul" \<rightharpoonup> (LambekIR) "u64mul"
| constant "u64_div" \<rightharpoonup> (LambekIR) "u64div"
| constant "u64_mod" \<rightharpoonup> (LambekIR) "u64mod"
| constant "u64_and" \<rightharpoonup> (LambekIR) "u64and"
| constant "u64_or" \<rightharpoonup> (LambekIR) "u64or"
| constant "u64_xor" \<rightharpoonup> (LambekIR) "u64xor"
| constant "u64_complement" \<rightharpoonup> (LambekIR) "u64complement"
| constant "u64_shl" \<rightharpoonup> (LambekIR) "u64shl"
| constant "u64_shr" \<rightharpoonup> (LambekIR) "u64shr"
| constant "u64_eq" \<rightharpoonup> (LambekIR) "u64eq"
| constant "u64_lt" \<rightharpoonup> (LambekIR) "u64lt"
| constant "u64_le" \<rightharpoonup> (LambekIR) "u64le"
| constant "u64_of_u8" \<rightharpoonup> (LambekIR) "u64ofu8"
| constant "u64_of_u16" \<rightharpoonup> (LambekIR) "u64ofu16"
| constant "u64_of_u32" \<rightharpoonup> (LambekIR) "u64ofu32"
| constant "u64_of_u64" \<rightharpoonup> (LambekIR) "u64ofu64"
| constant "clz32" \<rightharpoonup> (LambekIR) "clz32"
| constant "ctz32" \<rightharpoonup> (LambekIR) "ctz32"
| constant "popcnt32" \<rightharpoonup> (LambekIR) "popcnt32"
| constant "select32" \<rightharpoonup> (LambekIR) "select32"
| constant "clz64" \<rightharpoonup> (LambekIR) "clz64"
| constant "ctz64" \<rightharpoonup> (LambekIR) "ctz64"
| constant "popcnt64" \<rightharpoonup> (LambekIR) "popcnt64"
| constant "select64" \<rightharpoonup> (LambekIR) "select64"
| constant "bswap16" \<rightharpoonup> (LambekIR) "bswap16"
| constant "bswap32" \<rightharpoonup> (LambekIR) "bswap32"
| constant "bswap64" \<rightharpoonup> (LambekIR) "bswap64"
| constant "bit_reverse" \<rightharpoonup> (LambekIR) "bitreverse"
| constant "umulhi64" \<rightharpoonup> (LambekIR) "umulhi64"
| constant "smulhi64" \<rightharpoonup> (LambekIR) "smulhi64"
| constant "0 :: 'a::len word" \<rightharpoonup> (LambekIR) "0"
| constant "1 :: 'a::len word" \<rightharpoonup> (LambekIR) "1"
| constant "uminus :: 'a::len word \<Rightarrow> 'a word" \<rightharpoonup> (LambekIR) "uminus"
| constant "Word.of_int" \<rightharpoonup> (LambekIR) "Wordofint"

end
