theory LambekStd
  imports LambekWord
begin

section \<open>Little-endian byte sequences\<close>

datatype ro_bytes = RoBytes (ro_data: "u8 list")

definition bytes16 :: "u16 \<Rightarrow> u8 list" where
  "bytes16 x = [ucast x, ucast (drop_bit 8 x)]"

definition bytes32 :: "u32 \<Rightarrow> u8 list" where
  "bytes32 x = bytes16 (ucast x) @ bytes16 (ucast (drop_bit 16 x))"

definition bytes64 :: "u64 \<Rightarrow> u8 list" where
  "bytes64 x = bytes32 (ucast x) @ bytes32 (ucast (drop_bit 32 x))"

definition join16 :: "u8 \<Rightarrow> u8 \<Rightarrow> u16" where
  "join16 a b = word_cat b a"

definition join32 :: "u16 \<Rightarrow> u16 \<Rightarrow> u32" where
  "join32 a b = word_cat b a"

definition decode32 :: "u8 list \<Rightarrow> u32" where
  "decode32 xs = (case xs of a # b # c # d # _ \<Rightarrow> join32 (join16 a b) (join16 c d) | _ \<Rightarrow> 0)"

definition ro_empty :: ro_bytes where
  "ro_empty = RoBytes []"

definition ro_of_u8_list :: "u8 list \<Rightarrow> ro_bytes" where
  "ro_of_u8_list xs = RoBytes xs"

definition ro_of_string :: "string \<Rightarrow> ro_bytes" where
  "ro_of_string s = RoBytes (map of_char s)"

definition ro_of_u16_list :: "u16 list \<Rightarrow> ro_bytes" where
  "ro_of_u16_list xs = RoBytes (concat (map bytes16 xs))"

definition ro_of_u32_list :: "u32 list \<Rightarrow> ro_bytes" where
  "ro_of_u32_list xs = RoBytes (concat (map bytes32 xs))"

definition ro_len :: "ro_bytes \<Rightarrow> u64" where
  "ro_len r = of_nat (length (ro_data r))"

definition ro_slice :: "ro_bytes \<Rightarrow> u64 \<Rightarrow> u64 \<Rightarrow> ro_bytes" where
  "ro_slice r off n = RoBytes (take (unat n) (drop (unat off) (ro_data r)))"

definition read_at :: "'a::zero list \<Rightarrow> u64 \<Rightarrow> 'a" where
  "read_at xs i = (if unat i < length xs then xs ! unat i else 0)"

definition ro_get_byte :: "ro_bytes \<Rightarrow> u64 \<Rightarrow> u8" where
  "ro_get_byte r i = read_at (ro_data r) i"

definition ro_read_u16le :: "ro_bytes \<Rightarrow> u64 \<Rightarrow> u16" where
  "ro_read_u16le r i =
    (case drop (unat i) (ro_data r) of a # b # _ \<Rightarrow> join16 a b | _ \<Rightarrow> 0)"

definition ro_read_u32le :: "ro_bytes \<Rightarrow> u64 \<Rightarrow> u32" where
  "ro_read_u32le r i = decode32 (drop (unat i) (ro_data r))"

definition ro_read_u64le :: "ro_bytes \<Rightarrow> u64 \<Rightarrow> u64" where
  "ro_read_u64le r i = (let xs = drop (unat i) (ro_data r) in
     if length xs < 8 then 0 else word_cat (decode32 (drop 4 xs)) (decode32 xs))"

lemma rejoin16: "join16 (ucast x) (ucast (drop_bit 8 x)) = (x :: u16)"
  unfolding join16_def
  by (rule word_cat_split_alt) (simp_all add: word_size word_split_def)

lemma rejoin32: "join32 (ucast x) (ucast (drop_bit 16 x)) = (x :: u32)"
  unfolding join32_def
  by (rule word_cat_split_alt) (simp_all add: word_size word_split_def)

lemma decode32_bytes: "decode32 (bytes32 x @ xs) = x"
  by (simp add: decode32_def bytes32_def bytes16_def rejoin16 rejoin32)

lemma decode32_table:
  "i < length xs \<Longrightarrow> decode32 (drop (i * 4) (concat (map bytes32 xs))) = xs ! i"
proof (induction i arbitrary: xs)
  case 0
  then show ?case by (cases xs) (simp_all add: decode32_bytes)
next
  case (Suc i)
  have step: "Suc i * 4 = Suc (Suc (Suc (Suc (i * 4))))" by arith
  show ?case
  proof (cases xs)
    case Nil
    with Suc.prems show ?thesis by simp
  next
    case (Cons x ys)
    with Suc.prems have bound: "i < length ys" by simp
    have skip: "drop (Suc i * 4) (concat (map bytes32 (x # ys))) =
        drop (i * 4) (concat (map bytes32 ys))"
      unfolding step by (simp add: bytes32_def bytes16_def)
    show ?thesis unfolding Cons skip using Suc.IH[OF bound] by simp
  qed
qed

lemma ro_of_u32_list_roundtrip:
  fixes i :: u64
  assumes "unat i < length xs" and "unat i * 4 < 2^64"
  shows "ro_read_u32le (ro_of_u32_list xs) (i * 4) = xs ! unat i"
proof -
  have four: "unat (4 :: u64) = 4" by (simp add: unat_numeral)
  have off: "unat (i * 4) = unat i * 4"
    using unat_mult_lem[where x=i and y="4 :: u64"] assms(2) by (simp add: four)
  show ?thesis by (simp add: ro_read_u32le_def ro_of_u32_list_def off decode32_table assms)
qed

section \<open>Capacity and byte buffers\<close>

definition max_elements :: "int \<Rightarrow> int" where
  "max_elements stride = (2^64 - 1) div stride"

definition grow_cap :: "int \<Rightarrow> u64 \<Rightarrow> nat \<Rightarrow> u64 \<Rightarrow> u64 option" where
  "grow_cap stride cap used extra =
    (let need = int used + uint extra; limit = max_elements stride in
     if need > limit then None
     else if need \<le> uint cap then Some cap
     else Some (word_of_int (max need (min (2 * uint cap) limit))))"

datatype lin_buf = LinBuf (buf_data: "u8 list") (buf_capacity: u64)

definition lin_buf_alloc :: "u64 \<Rightarrow> lin_buf option" where
  "lin_buf_alloc n = (if n = 0 then None else Some (LinBuf [] n))"

definition lin_buf_len :: "lin_buf \<Rightarrow> u64" where
  "lin_buf_len b = of_nat (length (buf_data b))"

definition lin_buf_cap :: "lin_buf \<Rightarrow> u64" where
  "lin_buf_cap b = buf_capacity b"

definition lin_buf_spare :: "lin_buf \<Rightarrow> u64" where
  "lin_buf_spare b = lin_buf_cap b - lin_buf_len b"

definition lin_buf_clear :: "lin_buf \<Rightarrow> lin_buf" where
  "lin_buf_clear b = LinBuf [] (buf_capacity b)"

definition lin_buf_reserve :: "lin_buf \<Rightarrow> u64 \<Rightarrow> lin_buf option" where
  "lin_buf_reserve b k = map_option (LinBuf (buf_data b))
    (grow_cap 1 (buf_capacity b) (length (buf_data b)) k)"

definition lin_buf_get_byte :: "lin_buf \<Rightarrow> u64 \<Rightarrow> u8" where
  "lin_buf_get_byte b i = read_at (buf_data b) i"

definition lin_buf_set_byte :: "lin_buf \<Rightarrow> u64 \<Rightarrow> u8 \<Rightarrow> lin_buf" where
  "lin_buf_set_byte b i x = LinBuf ((buf_data b)[unat i := x]) (buf_capacity b)"

definition lin_buf_to_ro_bytes :: "lin_buf \<Rightarrow> ro_bytes" where
  "lin_buf_to_ro_bytes b = RoBytes (buf_data b)"

definition append_bytes :: "lin_buf \<Rightarrow> u8 list \<Rightarrow> lin_buf" where
  "append_bytes b xs = (if length (buf_data b) + length xs \<le> unat (buf_capacity b)
    then LinBuf (buf_data b @ xs) (buf_capacity b) else b)"

definition lin_buf_push :: "lin_buf \<Rightarrow> u8 \<Rightarrow> lin_buf" where
  "lin_buf_push b x = append_bytes b [x]"

definition lin_buf_read_u16le :: "lin_buf \<Rightarrow> u64 \<Rightarrow> u16" where
  "lin_buf_read_u16le b i = ro_read_u16le (lin_buf_to_ro_bytes b) i"

definition lin_buf_write_u16le :: "lin_buf \<Rightarrow> u16 \<Rightarrow> lin_buf" where
  "lin_buf_write_u16le b x = append_bytes b (bytes16 x)"

definition lin_buf_read_u32le :: "lin_buf \<Rightarrow> u64 \<Rightarrow> u32" where
  "lin_buf_read_u32le b i = ro_read_u32le (lin_buf_to_ro_bytes b) i"

definition lin_buf_write_u32le :: "lin_buf \<Rightarrow> u32 \<Rightarrow> lin_buf" where
  "lin_buf_write_u32le b x = append_bytes b (bytes32 x)"

definition lin_buf_read_u64le :: "lin_buf \<Rightarrow> u64 \<Rightarrow> u64" where
  "lin_buf_read_u64le b i = ro_read_u64le (lin_buf_to_ro_bytes b) i"

definition lin_buf_write_u64le :: "lin_buf \<Rightarrow> u64 \<Rightarrow> lin_buf" where
  "lin_buf_write_u64le b x = append_bytes b (bytes64 x)"

definition lin_buf_copy_from_ro :: "lin_buf \<Rightarrow> ro_bytes \<Rightarrow> u64 \<Rightarrow> u64 \<Rightarrow> lin_buf" where
  "lin_buf_copy_from_ro b r off n = (if unat off + unat n \<le> length (ro_data r)
    then append_bytes b (ro_data (ro_slice r off n)) else b)"

text \<open>Read from the growing destination at each step, allowing overlapping copies.\<close>
definition lin_buf_extend_within :: "lin_buf \<Rightarrow> u64 \<Rightarrow> u64 \<Rightarrow> lin_buf" where
  "lin_buf_extend_within b dist n =
    (let d = unat dist; xs = buf_data b; c = buf_capacity b in
     if 1 \<le> d \<and> d \<le> length xs \<and> length xs + unat n \<le> unat c
     then LinBuf (foldl (\<lambda>ys i. ys @ [ys ! (length ys - d)]) xs [0..<unat n]) c
     else b)"

definition lin_buf_free :: "lin_buf \<Rightarrow> unit" where
  "lin_buf_free b = ()"

definition lin_buf_free_then :: "lin_buf \<Rightarrow> 'a \<Rightarrow> 'a" where
  "lin_buf_free_then b x = x"

lemma lin_buf_free_then_eq [simp]: "lin_buf_free_then b x = x"
  by (simp add: lin_buf_free_then_def)

section \<open>16-bit fixed arrays\<close>

datatype lin_u16_buf = LinU16Buf (lin_u16_buf_data: "u16 list")

definition lin_u16_buf_alloc :: "u64 \<Rightarrow> lin_u16_buf option" where
  "lin_u16_buf_alloc n = (if n = 0 \<or> uint n > max_elements 2 then None
    else Some (LinU16Buf (replicate (unat n) 0)))"

definition lin_u16_buf_len :: "lin_u16_buf \<Rightarrow> u64" where
  "lin_u16_buf_len b = of_nat (length (lin_u16_buf_data b))"

definition lin_u16_buf_get :: "lin_u16_buf \<Rightarrow> u64 \<Rightarrow> u16" where
  "lin_u16_buf_get b i = read_at (lin_u16_buf_data b) i"

definition lin_u16_buf_set :: "lin_u16_buf \<Rightarrow> u64 \<Rightarrow> u16 \<Rightarrow> lin_u16_buf" where
  "lin_u16_buf_set b i x = LinU16Buf ((lin_u16_buf_data b)[unat i := x])"

definition lin_u16_buf_fill :: "lin_u16_buf \<Rightarrow> u16 \<Rightarrow> lin_u16_buf" where
  "lin_u16_buf_fill b x = LinU16Buf (replicate (length (lin_u16_buf_data b)) x)"

definition lin_u16_buf_free :: "lin_u16_buf \<Rightarrow> unit" where
  "lin_u16_buf_free b = ()"

definition lin_u16_buf_free_then :: "lin_u16_buf \<Rightarrow> 'a \<Rightarrow> 'a" where
  "lin_u16_buf_free_then b x = x"

lemma lin_u16_buf_free_then_eq [simp]: "lin_u16_buf_free_then b x = x"
  by (simp add: lin_u16_buf_free_then_def)

section \<open>32-bit fixed arrays\<close>

datatype lin_u32_buf = LinU32Buf (lin_u32_buf_data: "u32 list")

definition lin_u32_buf_alloc :: "u64 \<Rightarrow> lin_u32_buf option" where
  "lin_u32_buf_alloc n = (if n = 0 \<or> uint n > max_elements 4 then None
    else Some (LinU32Buf (replicate (unat n) 0)))"

definition lin_u32_buf_len :: "lin_u32_buf \<Rightarrow> u64" where
  "lin_u32_buf_len b = of_nat (length (lin_u32_buf_data b))"

definition lin_u32_buf_get :: "lin_u32_buf \<Rightarrow> u64 \<Rightarrow> u32" where
  "lin_u32_buf_get b i = read_at (lin_u32_buf_data b) i"

definition lin_u32_buf_set :: "lin_u32_buf \<Rightarrow> u64 \<Rightarrow> u32 \<Rightarrow> lin_u32_buf" where
  "lin_u32_buf_set b i x = LinU32Buf ((lin_u32_buf_data b)[unat i := x])"

definition lin_u32_buf_fill :: "lin_u32_buf \<Rightarrow> u32 \<Rightarrow> lin_u32_buf" where
  "lin_u32_buf_fill b x = LinU32Buf (replicate (length (lin_u32_buf_data b)) x)"

definition lin_u32_buf_free :: "lin_u32_buf \<Rightarrow> unit" where
  "lin_u32_buf_free b = ()"

definition lin_u32_buf_free_then :: "lin_u32_buf \<Rightarrow> 'a \<Rightarrow> 'a" where
  "lin_u32_buf_free_then b x = x"

lemma lin_u32_buf_free_then_eq [simp]: "lin_u32_buf_free_then b x = x"
  by (simp add: lin_u32_buf_free_then_def)

section \<open>64-bit fixed arrays\<close>

datatype lin_u64_buf = LinU64Buf (lin_u64_buf_data: "u64 list")

definition lin_u64_buf_alloc :: "u64 \<Rightarrow> lin_u64_buf option" where
  "lin_u64_buf_alloc n = (if n = 0 \<or> uint n > max_elements 8 then None
    else Some (LinU64Buf (replicate (unat n) 0)))"

definition lin_u64_buf_len :: "lin_u64_buf \<Rightarrow> u64" where
  "lin_u64_buf_len b = of_nat (length (lin_u64_buf_data b))"

definition lin_u64_buf_get :: "lin_u64_buf \<Rightarrow> u64 \<Rightarrow> u64" where
  "lin_u64_buf_get b i = read_at (lin_u64_buf_data b) i"

definition lin_u64_buf_set :: "lin_u64_buf \<Rightarrow> u64 \<Rightarrow> u64 \<Rightarrow> lin_u64_buf" where
  "lin_u64_buf_set b i x = LinU64Buf ((lin_u64_buf_data b)[unat i := x])"

definition lin_u64_buf_fill :: "lin_u64_buf \<Rightarrow> u64 \<Rightarrow> lin_u64_buf" where
  "lin_u64_buf_fill b x = LinU64Buf (replicate (length (lin_u64_buf_data b)) x)"

definition lin_u64_buf_free :: "lin_u64_buf \<Rightarrow> unit" where
  "lin_u64_buf_free b = ()"

definition lin_u64_buf_free_then :: "lin_u64_buf \<Rightarrow> 'a \<Rightarrow> 'a" where
  "lin_u64_buf_free_then b x = x"

lemma lin_u64_buf_free_then_eq [simp]: "lin_u64_buf_free_then b x = x"
  by (simp add: lin_u64_buf_free_then_def)

section \<open>32-bit vectors\<close>

datatype lin_u32_vec = LinU32Vec (lin_u32_vec_data: "u32 list") (lin_u32_vec_capacity: u64)

definition lin_u32_vec_alloc :: "u64 \<Rightarrow> lin_u32_vec option" where
  "lin_u32_vec_alloc n = (if n = 0 \<or> uint n > max_elements 4 then None
    else Some (LinU32Vec [] n))"

definition lin_u32_vec_len :: "lin_u32_vec \<Rightarrow> u64" where
  "lin_u32_vec_len b = of_nat (length (lin_u32_vec_data b))"

definition lin_u32_vec_get :: "lin_u32_vec \<Rightarrow> u64 \<Rightarrow> u32" where
  "lin_u32_vec_get b i = read_at (lin_u32_vec_data b) i"

definition lin_u32_vec_set :: "lin_u32_vec \<Rightarrow> u64 \<Rightarrow> u32 \<Rightarrow> lin_u32_vec" where
  "lin_u32_vec_set b i x = LinU32Vec ((lin_u32_vec_data b)[unat i := x]) (lin_u32_vec_capacity b)"

definition lin_u32_vec_cap :: "lin_u32_vec \<Rightarrow> u64" where
  "lin_u32_vec_cap b = lin_u32_vec_capacity b"

definition lin_u32_vec_spare :: "lin_u32_vec \<Rightarrow> u64" where
  "lin_u32_vec_spare b = lin_u32_vec_cap b - lin_u32_vec_len b"

definition lin_u32_vec_clear :: "lin_u32_vec \<Rightarrow> lin_u32_vec" where
  "lin_u32_vec_clear b = LinU32Vec [] (lin_u32_vec_capacity b)"

definition lin_u32_vec_truncate :: "lin_u32_vec \<Rightarrow> u64 \<Rightarrow> lin_u32_vec" where
  "lin_u32_vec_truncate b n = LinU32Vec (take (unat n) (lin_u32_vec_data b)) (lin_u32_vec_capacity b)"

definition lin_u32_vec_reserve :: "lin_u32_vec \<Rightarrow> u64 \<Rightarrow> lin_u32_vec option" where
  "lin_u32_vec_reserve b k = map_option (LinU32Vec (lin_u32_vec_data b))
    (grow_cap 4 (lin_u32_vec_capacity b) (length (lin_u32_vec_data b)) k)"

definition lin_u32_vec_push :: "lin_u32_vec \<Rightarrow> u32 \<Rightarrow> lin_u32_vec" where
  "lin_u32_vec_push b x = (if length (lin_u32_vec_data b) < unat (lin_u32_vec_capacity b)
    then LinU32Vec (lin_u32_vec_data b @ [x]) (lin_u32_vec_capacity b) else b)"

definition lin_u32_vec_free :: "lin_u32_vec \<Rightarrow> unit" where
  "lin_u32_vec_free b = ()"

definition lin_u32_vec_free_then :: "lin_u32_vec \<Rightarrow> 'a \<Rightarrow> 'a" where
  "lin_u32_vec_free_then b x = x"

lemma lin_u32_vec_free_then_eq [simp]: "lin_u32_vec_free_then b x = x"
  by (simp add: lin_u32_vec_free_then_def)

section \<open>64-bit vectors\<close>

datatype lin_u64_vec = LinU64Vec (lin_u64_vec_data: "u64 list") (lin_u64_vec_capacity: u64)

definition lin_u64_vec_alloc :: "u64 \<Rightarrow> lin_u64_vec option" where
  "lin_u64_vec_alloc n = (if n = 0 \<or> uint n > max_elements 8 then None
    else Some (LinU64Vec [] n))"

definition lin_u64_vec_len :: "lin_u64_vec \<Rightarrow> u64" where
  "lin_u64_vec_len b = of_nat (length (lin_u64_vec_data b))"

definition lin_u64_vec_get :: "lin_u64_vec \<Rightarrow> u64 \<Rightarrow> u64" where
  "lin_u64_vec_get b i = read_at (lin_u64_vec_data b) i"

definition lin_u64_vec_set :: "lin_u64_vec \<Rightarrow> u64 \<Rightarrow> u64 \<Rightarrow> lin_u64_vec" where
  "lin_u64_vec_set b i x = LinU64Vec ((lin_u64_vec_data b)[unat i := x]) (lin_u64_vec_capacity b)"

definition lin_u64_vec_cap :: "lin_u64_vec \<Rightarrow> u64" where
  "lin_u64_vec_cap b = lin_u64_vec_capacity b"

definition lin_u64_vec_spare :: "lin_u64_vec \<Rightarrow> u64" where
  "lin_u64_vec_spare b = lin_u64_vec_cap b - lin_u64_vec_len b"

definition lin_u64_vec_clear :: "lin_u64_vec \<Rightarrow> lin_u64_vec" where
  "lin_u64_vec_clear b = LinU64Vec [] (lin_u64_vec_capacity b)"

definition lin_u64_vec_truncate :: "lin_u64_vec \<Rightarrow> u64 \<Rightarrow> lin_u64_vec" where
  "lin_u64_vec_truncate b n = LinU64Vec (take (unat n) (lin_u64_vec_data b)) (lin_u64_vec_capacity b)"

definition lin_u64_vec_reserve :: "lin_u64_vec \<Rightarrow> u64 \<Rightarrow> lin_u64_vec option" where
  "lin_u64_vec_reserve b k = map_option (LinU64Vec (lin_u64_vec_data b))
    (grow_cap 8 (lin_u64_vec_capacity b) (length (lin_u64_vec_data b)) k)"

definition lin_u64_vec_push :: "lin_u64_vec \<Rightarrow> u64 \<Rightarrow> lin_u64_vec" where
  "lin_u64_vec_push b x = (if length (lin_u64_vec_data b) < unat (lin_u64_vec_capacity b)
    then LinU64Vec (lin_u64_vec_data b @ [x]) (lin_u64_vec_capacity b) else b)"

definition lin_u64_vec_free :: "lin_u64_vec \<Rightarrow> unit" where
  "lin_u64_vec_free b = ()"

definition lin_u64_vec_free_then :: "lin_u64_vec \<Rightarrow> 'a \<Rightarrow> 'a" where
  "lin_u64_vec_free_then b x = x"

lemma lin_u64_vec_free_then_eq [simp]: "lin_u64_vec_free_then b x = x"
  by (simp add: lin_u64_vec_free_then_def)

section \<open>Scoped mutable slices of initialized vector elements\<close>

datatype mut_u64_slice = MutU64Slice (slice_data: "u64 list")

definition mut_u64_slice_len :: "mut_u64_slice \<Rightarrow> u64" where
  "mut_u64_slice_len s = of_nat (length (slice_data s))"

definition mut_u64_slice_get :: "mut_u64_slice \<Rightarrow> u64 \<Rightarrow> u64" where
  "mut_u64_slice_get s i = read_at (slice_data s) i"

definition mut_u64_slice_set :: "mut_u64_slice \<Rightarrow> u64 \<Rightarrow> u64 \<Rightarrow> mut_u64_slice" where
  "mut_u64_slice_set s i x = MutU64Slice ((slice_data s)[unat i := x])"

definition lin_u64_vec_with_mut_slice ::
  "(mut_u64_slice \<Rightarrow> u64 \<Rightarrow> mut_u64_slice) \<Rightarrow> lin_u64_vec \<Rightarrow> u64 \<Rightarrow> lin_u64_vec" where
  "lin_u64_vec_with_mut_slice f v arg =
    (let xs = lin_u64_vec_data v; ys = slice_data (f (MutU64Slice xs) arg)
     in if length ys = length xs then LinU64Vec ys (lin_u64_vec_capacity v) else v)"

definition fork_join2_mut ::
  "(mut_u64_slice \<Rightarrow> u64 \<Rightarrow> mut_u64_slice) \<Rightarrow>
   mut_u64_slice \<Rightarrow> u64 \<Rightarrow> u64 \<Rightarrow> u64 \<Rightarrow> mut_u64_slice" where
  "fork_join2_mut f s mid d1 d2 =
    (let xs = slice_data s; k = min (unat mid) (length xs)
     in MutU64Slice (slice_data (f (MutU64Slice (take k xs)) d1) @
                     slice_data (f (MutU64Slice (drop k xs)) d2)))"

section \<open>Counters and fork-join\<close>

datatype shared_counter = SC (counter_value: u64)

definition sc_alloc :: "u64 \<Rightarrow> shared_counter option" where
  "sc_alloc n = Some (SC n)"

definition sc_fetch_add :: "shared_counter \<Rightarrow> u64 \<Rightarrow> shared_counter \<times> u64" where
  "sc_fetch_add c delta = (SC (counter_value c + delta), counter_value c)"

definition sc_free :: "shared_counter \<Rightarrow> unit" where
  "sc_free b = ()"

definition sc_free_then :: "shared_counter \<Rightarrow> 'a \<Rightarrow> 'a" where
  "sc_free_then b x = x"

lemma sc_free_then_eq [simp]: "sc_free_then b x = x"
  by (simp add: sc_free_then_def)

definition fork_join2 ::
  "(ro_bytes \<Rightarrow> u64 \<Rightarrow> u64 \<Rightarrow> u64) \<Rightarrow> ro_bytes \<Rightarrow> u64 \<Rightarrow> u64 \<Rightarrow> u64 \<Rightarrow> u64 \<Rightarrow> u64 \<times> u64" where
  "fork_join2 f r lo1 hi1 lo2 hi2 = (f r lo1 hi1, f r lo2 hi2)"

definition fork_join2_work ::
  "(ro_bytes \<Rightarrow> ro_bytes \<Rightarrow> ro_bytes \<Rightarrow> shared_counter \<Rightarrow> u64 \<Rightarrow> u64 \<Rightarrow> shared_counter \<times> u64)
   \<Rightarrow> ro_bytes \<Rightarrow> ro_bytes \<Rightarrow> ro_bytes \<Rightarrow> shared_counter \<Rightarrow> u64 \<Rightarrow> u64 \<Rightarrow> u64 \<Rightarrow> u64
   \<Rightarrow> shared_counter \<times> (u64 \<times> u64)" where
  "fork_join2_work f r s t c lo1 hi1 lo2 hi2 =
    (let (c1, x) = f r s t c lo1 hi1;
         (c2, y) = f r s t c1 lo2 hi2
     in (c2, (x, y)))"

section \<open>Token-threaded I/O\<close>

text \<open>The singleton token models an empty input stream, successful output and
  a clock fixed at zero. The target supplies the actual streams and clock.\<close>

datatype io_token = IoTok
datatype 'a io_res = IoRes 'a io_token

definition io_mono_nanos :: "io_token \<Rightarrow> u64 io_res" where
  "io_mono_nanos t = IoRes 0 t"

definition io_error_code :: "io_token \<Rightarrow> u64 io_res" where
  "io_error_code t = IoRes max_word t"

definition io_emit_u64 :: "u64 \<Rightarrow> io_token \<Rightarrow> unit io_res" where
  "io_emit_u64 x t = IoRes () t"

definition io_read_fd :: "u64 \<Rightarrow> lin_buf \<Rightarrow> u64 \<Rightarrow> io_token \<Rightarrow> (lin_buf \<times> u64) io_res" where
  "io_read_fd fd b n t = IoRes (b, if fd = 0 then 0 else max_word) t"

definition io_write_fd :: "u64 \<Rightarrow> lin_buf \<Rightarrow> u64 \<Rightarrow> u64 \<Rightarrow> io_token \<Rightarrow> (lin_buf \<times> u64) io_res" where
  "io_write_fd fd b off n t = IoRes (b,
    if (fd = 1 \<or> fd = 2) \<and> unat off + unat n \<le> length (buf_data b)
    then n else max_word) t"

definition io_read_all_stdin :: "u64 \<Rightarrow> io_token \<Rightarrow> lin_buf option io_res" where
  "io_read_all_stdin n t = IoRes (lin_buf_alloc (min n 65536)) t"

definition io_write_all_stdout :: "lin_buf \<Rightarrow> io_token \<Rightarrow> (lin_buf \<times> bool) io_res" where
  "io_write_all_stdout b t = IoRes (b, True) t"

code_printing
  type_constructor "ro_bytes" \<rightharpoonup> (LambekIR) "robytes"
| type_constructor "lin_buf" \<rightharpoonup> (LambekIR) "linbuf"
| type_constructor "lin_u16_buf" \<rightharpoonup> (LambekIR) "linu16buf"
| type_constructor "lin_u32_buf" \<rightharpoonup> (LambekIR) "linu32buf"
| type_constructor "lin_u64_buf" \<rightharpoonup> (LambekIR) "linu64buf"
| type_constructor "lin_u32_vec" \<rightharpoonup> (LambekIR) "linu32vec"
| type_constructor "lin_u64_vec" \<rightharpoonup> (LambekIR) "linu64vec"
| type_constructor "mut_u64_slice" \<rightharpoonup> (LambekIR) "mutu64slice"
| type_constructor "shared_counter" \<rightharpoonup> (LambekIR) "sharedcounter"
| type_constructor "io_token" \<rightharpoonup> (LambekIR) "iotoken"
| type_constructor "io_res" \<rightharpoonup> (LambekIR) "iores _"
| constant "ro_empty" \<rightharpoonup> (LambekIR) "roempty"
| constant "ro_of_u8_list" \<rightharpoonup> (LambekIR) "roofu8list"
| constant "ro_of_string" \<rightharpoonup> (LambekIR) "roofstring"
| constant "ro_of_u16_list" \<rightharpoonup> (LambekIR) "roofu16list"
| constant "ro_of_u32_list" \<rightharpoonup> (LambekIR) "roofu32list"
| constant "ro_len" \<rightharpoonup> (LambekIR) "rolen"
| constant "ro_slice" \<rightharpoonup> (LambekIR) "roslice"
| constant "ro_get_byte" \<rightharpoonup> (LambekIR) "rogetbyte"
| constant "ro_read_u16le" \<rightharpoonup> (LambekIR) "roreadu16le"
| constant "ro_read_u32le" \<rightharpoonup> (LambekIR) "roreadu32le"
| constant "ro_read_u64le" \<rightharpoonup> (LambekIR) "roreadu64le"
| constant "lin_buf_alloc" \<rightharpoonup> (LambekIR) "linbufalloc"
| constant "lin_buf_len" \<rightharpoonup> (LambekIR) "linbuflen"
| constant "lin_buf_cap" \<rightharpoonup> (LambekIR) "linbufcap"
| constant "lin_buf_spare" \<rightharpoonup> (LambekIR) "linbufspare"
| constant "lin_buf_clear" \<rightharpoonup> (LambekIR) "linbufclear"
| constant "lin_buf_reserve" \<rightharpoonup> (LambekIR) "linbufreserve"
| constant "lin_buf_get_byte" \<rightharpoonup> (LambekIR) "linbufgetbyte"
| constant "lin_buf_set_byte" \<rightharpoonup> (LambekIR) "linbufsetbyte"
| constant "lin_buf_to_ro_bytes" \<rightharpoonup> (LambekIR) "linbuftorobytes"
| constant "lin_buf_push" \<rightharpoonup> (LambekIR) "linbufpush"
| constant "lin_buf_read_u16le" \<rightharpoonup> (LambekIR) "linbufreadu16le"
| constant "lin_buf_write_u16le" \<rightharpoonup> (LambekIR) "linbufwriteu16le"
| constant "lin_buf_read_u32le" \<rightharpoonup> (LambekIR) "linbufreadu32le"
| constant "lin_buf_write_u32le" \<rightharpoonup> (LambekIR) "linbufwriteu32le"
| constant "lin_buf_read_u64le" \<rightharpoonup> (LambekIR) "linbufreadu64le"
| constant "lin_buf_write_u64le" \<rightharpoonup> (LambekIR) "linbufwriteu64le"
| constant "lin_buf_copy_from_ro" \<rightharpoonup> (LambekIR) "linbufcopyfromro"
| constant "lin_buf_extend_within" \<rightharpoonup> (LambekIR) "linbufextendwithin"
| constant "lin_buf_free" \<rightharpoonup> (LambekIR) "linbuffree"
| constant "lin_buf_free_then" \<rightharpoonup> (LambekIR) "linbuffreethen"
| constant "lin_u16_buf_alloc" \<rightharpoonup> (LambekIR) "linu16bufalloc"
| constant "lin_u16_buf_len" \<rightharpoonup> (LambekIR) "linu16buflen"
| constant "lin_u16_buf_get" \<rightharpoonup> (LambekIR) "linu16bufget"
| constant "lin_u16_buf_set" \<rightharpoonup> (LambekIR) "linu16bufset"
| constant "lin_u16_buf_fill" \<rightharpoonup> (LambekIR) "linu16buffill"
| constant "lin_u16_buf_free" \<rightharpoonup> (LambekIR) "linu16buffree"
| constant "lin_u16_buf_free_then" \<rightharpoonup> (LambekIR) "linu16buffreethen"
| constant "lin_u32_buf_alloc" \<rightharpoonup> (LambekIR) "linu32bufalloc"
| constant "lin_u32_buf_len" \<rightharpoonup> (LambekIR) "linu32buflen"
| constant "lin_u32_buf_get" \<rightharpoonup> (LambekIR) "linu32bufget"
| constant "lin_u32_buf_set" \<rightharpoonup> (LambekIR) "linu32bufset"
| constant "lin_u32_buf_fill" \<rightharpoonup> (LambekIR) "linu32buffill"
| constant "lin_u32_buf_free" \<rightharpoonup> (LambekIR) "linu32buffree"
| constant "lin_u32_buf_free_then" \<rightharpoonup> (LambekIR) "linu32buffreethen"
| constant "lin_u64_buf_alloc" \<rightharpoonup> (LambekIR) "linu64bufalloc"
| constant "lin_u64_buf_len" \<rightharpoonup> (LambekIR) "linu64buflen"
| constant "lin_u64_buf_get" \<rightharpoonup> (LambekIR) "linu64bufget"
| constant "lin_u64_buf_set" \<rightharpoonup> (LambekIR) "linu64bufset"
| constant "lin_u64_buf_fill" \<rightharpoonup> (LambekIR) "linu64buffill"
| constant "lin_u64_buf_free" \<rightharpoonup> (LambekIR) "linu64buffree"
| constant "lin_u64_buf_free_then" \<rightharpoonup> (LambekIR) "linu64buffreethen"
| constant "lin_u32_vec_alloc" \<rightharpoonup> (LambekIR) "linu32vecalloc"
| constant "lin_u32_vec_len" \<rightharpoonup> (LambekIR) "linu32veclen"
| constant "lin_u32_vec_get" \<rightharpoonup> (LambekIR) "linu32vecget"
| constant "lin_u32_vec_set" \<rightharpoonup> (LambekIR) "linu32vecset"
| constant "lin_u32_vec_cap" \<rightharpoonup> (LambekIR) "linu32veccap"
| constant "lin_u32_vec_spare" \<rightharpoonup> (LambekIR) "linu32vecspare"
| constant "lin_u32_vec_clear" \<rightharpoonup> (LambekIR) "linu32vecclear"
| constant "lin_u32_vec_truncate" \<rightharpoonup> (LambekIR) "linu32vectruncate"
| constant "lin_u32_vec_reserve" \<rightharpoonup> (LambekIR) "linu32vecreserve"
| constant "lin_u32_vec_push" \<rightharpoonup> (LambekIR) "linu32vecpush"
| constant "lin_u32_vec_free" \<rightharpoonup> (LambekIR) "linu32vecfree"
| constant "lin_u32_vec_free_then" \<rightharpoonup> (LambekIR) "linu32vecfreethen"
| constant "lin_u64_vec_alloc" \<rightharpoonup> (LambekIR) "linu64vecalloc"
| constant "lin_u64_vec_len" \<rightharpoonup> (LambekIR) "linu64veclen"
| constant "lin_u64_vec_get" \<rightharpoonup> (LambekIR) "linu64vecget"
| constant "lin_u64_vec_set" \<rightharpoonup> (LambekIR) "linu64vecset"
| constant "lin_u64_vec_cap" \<rightharpoonup> (LambekIR) "linu64veccap"
| constant "lin_u64_vec_spare" \<rightharpoonup> (LambekIR) "linu64vecspare"
| constant "lin_u64_vec_clear" \<rightharpoonup> (LambekIR) "linu64vecclear"
| constant "lin_u64_vec_truncate" \<rightharpoonup> (LambekIR) "linu64vectruncate"
| constant "lin_u64_vec_reserve" \<rightharpoonup> (LambekIR) "linu64vecreserve"
| constant "lin_u64_vec_push" \<rightharpoonup> (LambekIR) "linu64vecpush"
| constant "lin_u64_vec_free" \<rightharpoonup> (LambekIR) "linu64vecfree"
| constant "lin_u64_vec_free_then" \<rightharpoonup> (LambekIR) "linu64vecfreethen"
| constant "mut_u64_slice_len" \<rightharpoonup> (LambekIR) "mutu64slicelen"
| constant "mut_u64_slice_get" \<rightharpoonup> (LambekIR) "mutu64sliceget"
| constant "mut_u64_slice_set" \<rightharpoonup> (LambekIR) "mutu64sliceset"
| constant "lin_u64_vec_with_mut_slice" \<rightharpoonup> (LambekIR) "linu64vecwithmutslice"
| constant "fork_join2_mut" \<rightharpoonup> (LambekIR) "forkjoin2mut"
| constant "sc_alloc" \<rightharpoonup> (LambekIR) "scalloc"
| constant "sc_fetch_add" \<rightharpoonup> (LambekIR) "scfetchadd"
| constant "sc_free" \<rightharpoonup> (LambekIR) "scfree"
| constant "sc_free_then" \<rightharpoonup> (LambekIR) "scfreethen"
| constant "fork_join2" \<rightharpoonup> (LambekIR) "forkjoin2"
| constant "fork_join2_work" \<rightharpoonup> (LambekIR) "forkjoin2work"
| constant "io_mono_nanos" \<rightharpoonup> (LambekIR) "iomononanos"
| constant "io_error_code" \<rightharpoonup> (LambekIR) "ioerrorcode"
| constant "io_emit_u64" \<rightharpoonup> (LambekIR) "ioemitu64"
| constant "io_read_fd" \<rightharpoonup> (LambekIR) "ioreadfd"
| constant "io_write_fd" \<rightharpoonup> (LambekIR) "iowritefd"
| constant "io_read_all_stdin" \<rightharpoonup> (LambekIR) "ioreadallstdin"
| constant "io_write_all_stdout" \<rightharpoonup> (LambekIR) "iowriteallstdout"

end
