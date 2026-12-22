theory Smoke
  imports "LambekStd.LambekStd"
begin

section \<open>Scalar operations and control flow\<close>

definition arith :: "u64 \<Rightarrow> u64" where
  "arith x =
    (let product = u64_mul (u64_sub x 2) 3;
         zero_den = u64_add (u64_div x 0) (u64_mod x 0);
         wrapped = u64_add (u64_shl x 64) (u64_shr x 65);
         neg = u64_add (u64_complement 0) (u64_add (-1) (-42));
         casted = u64_of_u32 (u32_of_u16 (u16_of_u8 (u8_of_u64 (u64_add x 256))));
         bits = u64_add (u64_of_u32 (bit_reverse 8 13)) (clz64 x)
     in u64_add (u64_add product zero_den)
       (u64_add (u64_add wrapped neg)
         (u64_add bits (u64_add (bswap64 72057594037927936) (select64 2 casted 0)))))"

definition entry_arith :: "unit \<Rightarrow> u64" where
  "entry_arith u = arith 42"

text \<open>At zero, evaluating the right operand strictly would wrap the counter.\<close>
declare HOL.conj_cong [fundef_cong] HOL.disj_cong [fundef_cong]

function guarded_and :: "u64 \<Rightarrow> bool" where
  "guarded_and n = (\<not> u64_eq n 0 \<and> guarded_and (u64_sub n 1))"
  by pat_completeness auto
termination by (relation "measure unat") (auto simp: u64_eq_def u64_sub_def intro: measure_unat)
declare guarded_and.simps [simp del]

function guarded_or :: "u64 \<Rightarrow> bool" where
  "guarded_or n = (u64_eq n 0 \<or> guarded_or (u64_sub n 1))"
  by pat_completeness auto
termination by (relation "measure unat") (auto simp: u64_eq_def u64_sub_def intro: measure_unat)
declare guarded_or.simps [simp del]

definition bool_branch :: "bool \<Rightarrow> bool \<Rightarrow> u64" where
  "bool_branch b c = (if b = c then 3 else (case b of True \<Rightarrow> 17 | False \<Rightarrow> 29))"

definition entry_bool_if :: "unit \<Rightarrow> u64" where
  "entry_bool_if u = u64_add (bool_branch (guarded_or 4) (guarded_and 3))
    (u64_add (bool_branch False True) (bool_branch False False))"

section \<open>Linear handles and data constructors\<close>

datatype ('a, 'b) flipped = Flipped 'b 'a

definition unpack :: "(u64, u8) flipped \<Rightarrow> u64 \<times> u8" where
  "unpack p = (case p of Flipped y x \<Rightarrow> (x, y))"

definition dispose_option :: "lin_buf option \<Rightarrow> u64" where
  "dispose_option opt = (case opt of None \<Rightarrow> 7 | Some b \<Rightarrow> lin_buf_free_then b 11)"

definition reuse_none :: "lin_buf option \<Rightarrow> u64" where
  "reuse_none opt = (case opt of None \<Rightarrow> dispose_option opt | Some b \<Rightarrow> lin_buf_free_then b 13)"

definition entry_option_niche :: "unit \<Rightarrow> u64" where
  "entry_option_niche u =
    (case unpack (Flipped 5 (reuse_none (lin_buf_alloc 0))) of
       (x, y) \<Rightarrow> u64_add (u64_add x (u64_of_u8 y)) (reuse_none (lin_buf_alloc 8)))"

definition fixed_array :: "u64 \<Rightarrow> u64" where
  "fixed_array n = (case lin_u32_buf_alloc n of None \<Rightarrow> 0 | Some a \<Rightarrow>
     (let initial = lin_u32_buf_get a 1;
          b = lin_u32_buf_set a 1 17;
          saved = lin_u32_buf_get b 1;
          c = lin_u32_buf_fill b 23
      in lin_u32_buf_free_then c
           (u64_add (lin_u32_buf_len c)
             (u64_of_u32 (u32_add initial (u32_add saved (lin_u32_buf_get c 1)))))))"

definition entry_linu32buf :: "unit \<Rightarrow> u64" where
  "entry_linu32buf u = (case lin_u32_buf_alloc (-1) of
     None \<Rightarrow> fixed_array 4 | Some b \<Rightarrow> lin_u32_buf_free_then b 0)"

definition sorted_table :: ro_bytes where
  "sorted_table = ro_of_u32_list [2, 3, 5, 7, 11, 13, 17, 19]"

definition grow_bytes :: "ro_bytes \<Rightarrow> u64" where
  "grow_bytes r = (case lin_buf_alloc 1 of None \<Rightarrow> 0 | Some a \<Rightarrow>
     (case lin_buf_reserve (lin_buf_push a 9) 8 of None \<Rightarrow> 0 | Some b \<Rightarrow>
       (let c = lin_buf_write_u32le b 42;
            d = lin_buf_copy_from_ro c r 16 4;
            x = lin_buf_read_u32le d 1;
            view = lin_buf_to_ro_bytes d
        in u64_add (u64_of_u8 (ro_get_byte view 0))
             (u64_of_u32 (u32_add x (ro_read_u32le view 5))))))"

definition grow_vector :: "u64 \<Rightarrow> u64" where
  "grow_vector n = (case lin_u32_vec_alloc n of None \<Rightarrow> 0 | Some a \<Rightarrow>
     (case lin_u32_vec_reserve (lin_u32_vec_push a 5) 1 of None \<Rightarrow> 0 | Some b \<Rightarrow>
       (let c = lin_u32_vec_push b 6 in lin_u32_vec_free_then c
          (u64_of_u32 (u32_add (lin_u32_vec_get c 0) (lin_u32_vec_get c 1))))))"

definition reserve_overflow :: "u64 \<Rightarrow> u64" where
  "reserve_overflow k = (case lin_buf_alloc 1 of None \<Rightarrow> 0 | Some b \<Rightarrow>
     (case lin_buf_reserve (lin_buf_push b 1) k of
        None \<Rightarrow> 1 | Some c \<Rightarrow> lin_buf_free_then c 0))"

definition entry_linbuf_vec :: "unit \<Rightarrow> u64" where
  "entry_linbuf_vec u = u64_add (reserve_overflow (-1))
    (u64_add (grow_bytes sorted_table) (grow_vector 1))"

definition finish_buf :: "lin_buf \<Rightarrow> u64 \<Rightarrow> u64" where
  "finish_buf b x = lin_buf_free_then b (u64_add (lin_buf_len b) x)"

definition borrow_move :: "lin_buf \<Rightarrow> lin_buf \<Rightarrow> u64" where
  "borrow_move a b = finish_buf (lin_buf_push b 1)
    (lin_buf_free_then a (u64_add (lin_buf_len b) (lin_buf_len a)))"

definition entry_borrow_move :: "unit \<Rightarrow> u64" where
  "entry_borrow_move u = (case lin_buf_alloc 2 of None \<Rightarrow> 0 | Some a \<Rightarrow>
    (case lin_buf_alloc 3 of None \<Rightarrow> lin_buf_free_then a 0
     | Some b \<Rightarrow> borrow_move (lin_buf_push a 7) (lin_buf_push b 8)))"

section \<open>Reflected CRC-32 with two four-bit table lookups per byte\<close>

definition crc_table :: ro_bytes where
  "crc_table = ro_of_u32_list
    [0, 498536548, 997073096, 651767980,
     1994146192, 1802195444, 1303535960, 1342533948,
     3988292384, 4027552580, 3604390888, 3412177804,
     2607071920, 2262029012, 2685067896, 3183342108]"

definition crc_input :: ro_bytes where
  "crc_input = ro_of_u8_list [49, 50, 51, 52, 53, 54, 55, 56, 57]"

definition crc_nibble :: "u32 \<Rightarrow> u32" where
  "crc_nibble c = u32_xor (u32_shr c 4)
    (ro_read_u32le crc_table (u64_mul 4 (u64_of_u32 (u32_and c 15))))"

function crc_loop :: "ro_bytes \<Rightarrow> u64 \<Rightarrow> u64 \<Rightarrow> u32 \<Rightarrow> u32" where
  "crc_loop r i n c = (if u64_eq n 0 then u32_complement c
     else crc_loop r (u64_add i 1) (u64_sub n 1)
       (crc_nibble (crc_nibble (u32_xor c (u32_of_u8 (ro_get_byte r i))))))"
  by pat_completeness auto
termination by (relation "measure (\<lambda>(r,i,n,c). unat n)")
  (auto simp: u64_eq_def u64_sub_def intro: measure_unat)

definition entry_crc32 :: "unit \<Rightarrow> u64" where
  "entry_crc32 u = u64_of_u32 (crc_loop crc_input 0 (ro_len crc_input) (-1))"

section \<open>Binary search and parallel summation\<close>

text \<open>A half-open interval of at most 2^64 - 1 elements needs at most 64 probes.\<close>
function bsearch :: "ro_bytes \<Rightarrow> u32 \<Rightarrow> u64 \<Rightarrow> u64 \<Rightarrow> u64 \<Rightarrow> u64" where
  "bsearch r key lo hi fuel =
    (if u64_eq fuel 0 then -1 else if u64_le hi lo then -1 else
      (let mid = u64_add lo (u64_shr (u64_sub hi lo) 1);
           x = ro_read_u32le r (u64_mul mid 4)
       in if u32_eq key x then mid
          else if u32_lt key x then bsearch r key lo mid (u64_sub fuel 1)
          else bsearch r key (u64_add mid 1) hi (u64_sub fuel 1)))"
  by pat_completeness auto
termination by (relation "measure (\<lambda>(r,key,lo,hi,fuel). unat fuel)")
  (auto simp: u64_eq_def u64_sub_def intro: measure_unat)

definition entry_bsearch :: "unit \<Rightarrow> u64" where
  "entry_bsearch u = bsearch sorted_table 13 0 8 64"

function sum_loop :: "ro_bytes \<Rightarrow> u64 \<Rightarrow> u64 \<Rightarrow> u64 \<Rightarrow> u64" where
  "sum_loop r i n acc = (if u64_eq n 0 then acc else
     sum_loop r (u64_add i 1) (u64_sub n 1)
       (u64_add acc (u64_of_u32 (ro_read_u32le r (u64_mul i 4)))))"
  by pat_completeness auto
termination by (relation "measure (\<lambda>(r,i,n,acc). unat n)")
  (auto simp: u64_eq_def u64_sub_def intro: measure_unat)

definition sum_range :: "ro_bytes \<Rightarrow> u64 \<Rightarrow> u64 \<Rightarrow> u64" where
  "sum_range r lo hi = (if u64_lt lo hi then sum_loop r lo (u64_sub hi lo) 0 else 0)"

definition entry_fork_join2 :: "unit \<Rightarrow> u64" where
  "entry_fork_join2 u =
    (case fork_join2 sum_range sorted_table 0 4 4 8 of (x, y) \<Rightarrow> u64_add x y)"

section \<open>Read, echo, then print the byte count\<close>

definition entry_echo_io :: "io_token \<Rightarrow> u64 io_res" where
  "entry_echo_io t =
    (case io_read_all_stdin 65536 t of IoRes opt t1 \<Rightarrow>
      (case opt of None \<Rightarrow> IoRes 1 t1 | Some b \<Rightarrow>
        (case io_write_all_stdout b t1 of IoRes pair t2 \<Rightarrow>
          (case pair of (c, ok) \<Rightarrow>
            (case io_emit_u64 (lin_buf_len c) t2 of IoRes u t3 \<Rightarrow>
              IoRes (lin_buf_free_then c (if ok then 0 else 2)) t3)))))"

section \<open>Golden results\<close>

lemma entry_arith_result: "entry_arith () = 458" by eval
lemma entry_bool_if_result: "entry_bool_if () = 49" by eval
lemma entry_option_niche_result: "entry_option_niche () = 25" by eval
lemma entry_linu32buf_result: "entry_linu32buf () = 44" by eval
lemma entry_linbuf_vec_result: "entry_linbuf_vec () = 74" by eval
lemma entry_borrow_move_result: "entry_borrow_move () = 4" by eval
lemma entry_crc32_result: "entry_crc32 () = 3421780262" by eval
lemma entry_bsearch_result: "entry_bsearch () = 5" by eval
lemma entry_fork_join2_result: "entry_fork_join2 () = 77" by eval

value [code] "map uint [entry_arith (), entry_bool_if (), entry_option_niche (),
  entry_linu32buf (), entry_linbuf_vec (), entry_borrow_move (), entry_crc32 (),
  entry_bsearch (), entry_fork_join2 ()]"

export_code entry_arith entry_bool_if entry_option_niche entry_linu32buf
  entry_linbuf_vec entry_borrow_move entry_crc32 entry_bsearch entry_fork_join2 entry_echo_io
  in LambekIR module_name Smoke file_prefix Smoke

end
