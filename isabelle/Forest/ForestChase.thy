theory ForestChase
  imports "LambekStd.LambekStd"
begin

section \<open>Valid-index forest root chase (3-frontend proof-aware benchmark)\<close>

definition valid_forest :: "lin_u32_buf \<Rightarrow> bool" where
  "valid_forest b \<longleftrightarrow> (\<forall>i < length (lin_u32_buf_data b).
     unat (lin_u32_buf_data b ! i) < length (lin_u32_buf_data b))"

definition parent_of :: "u64 \<Rightarrow> u32" where
  "parent_of i = (if u64_lt i 16 then u32_of_u64 i else u32_of_u64 (u64_shr i 1))"

lemma unat_inc_less:
  assumes "u64_lt i n"
  shows "unat n - unat (u64_add i 1) < unat n - unat i"
proof -
  have lt: "unat i < unat n" using assms by (simp add: u64_lt_def word_less_nat_alt)
  have bound: "unat n < 2 ^ 64" using unsigned_less[of n, where 'a=nat] by simp
  have "unat (u64_add i 1) = unat i + 1"
    using lt bound by (simp add: u64_add_def unat_word_ariths)
  thus ?thesis using lt by arith
qed

function fill_forest :: "lin_u32_buf \<Rightarrow> u64 \<Rightarrow> u64 \<Rightarrow> lin_u32_buf" where
  "fill_forest b i n =
    (if u64_lt i n then
       fill_forest (lin_u32_buf_set b i (parent_of i)) (u64_add i 1) n
     else b)"
  by pat_completeness auto
termination by (relation "measure (\<lambda>(b, i, n). unat n - unat i)")
  (auto intro: unat_inc_less)

function chase_root :: "lin_u32_buf \<Rightarrow> u64 \<Rightarrow> u64 \<Rightarrow> u64 \<Rightarrow> lin_u32_buf \<times> u64" where
  "chase_root b cur rem hops =
    (if u64_eq rem 0 then (b, u64_add (u64_mul cur 31) hops)
     else
       (let nxt = u64_of_u32 (lin_u32_buf_get b cur)
        in if u64_eq nxt cur then (b, u64_add (u64_mul cur 31) hops)
           else chase_root b nxt (u64_sub rem 1) (u64_add hops 1)))"
  by pat_completeness auto
termination by (relation "measure (\<lambda>(b, cur, rem, hops). unat rem)")
  (auto simp: u64_eq_def u64_sub_def intro: measure_unat)

function sum_roots :: "lin_u32_buf \<Rightarrow> u64 \<Rightarrow> u64 \<Rightarrow> u64 \<Rightarrow> lin_u32_buf \<times> u64" where
  "sum_roots b i n acc =
    (if u64_lt i n then
       (case chase_root b i 64 0 of
          (b', score) \<Rightarrow> sum_roots b' (u64_add i 1) n (u64_add acc score))
     else (b, acc))"
  by pat_completeness auto
termination by (relation "measure (\<lambda>(b, i, n, acc). unat n - unat i)")
  (auto intro: unat_inc_less)

function run_rounds :: "lin_u32_buf \<Rightarrow> u64 \<Rightarrow> u64 \<Rightarrow> u64 \<Rightarrow> lin_u32_buf \<times> u64" where
  "run_rounds b n rounds acc =
    (if u64_eq rounds 0 then (b, acc)
     else
       (case sum_roots b 0 n acc of
          (b', acc') \<Rightarrow> run_rounds b' n (u64_sub rounds 1) acc'))"
  by pat_completeness auto
termination by (relation "measure (\<lambda>(b, n, rounds, acc). unat rounds)")
  (auto simp: u64_eq_def u64_sub_def intro: measure_unat)

definition entry_forest_chase :: "unit \<Rightarrow> u64" where
  "entry_forest_chase u =
    (case lin_u32_buf_alloc 64 of
       None \<Rightarrow> 0
     | Some b0 \<Rightarrow>
         (let b = fill_forest b0 0 64
          in case run_rounds b 64 1 0 of
               (b', res) \<Rightarrow> lin_u32_buf_free_then b' res))"

definition entry_forest_bench :: "unit \<Rightarrow> u64" where
  "entry_forest_bench u =
    (case lin_u32_buf_alloc 4096 of
       None \<Rightarrow> 0
     | Some b0 \<Rightarrow>
         (let b = fill_forest b0 0 4096
          in case run_rounds b 4096 2000 0 of
               (b', res) \<Rightarrow> lin_u32_buf_free_then b' res))"

section \<open>MF Prop invariant proofs in Isabelle/HOL\<close>

lemma valid_forest_step:
  assumes "valid_forest b"
  assumes "unat cur < length (lin_u32_buf_data b)"
  shows "unat (u64_of_u32 (lin_u32_buf_get b cur)) < length (lin_u32_buf_data b)"
proof -
  let ?v = "lin_u32_buf_data b ! unat cur"
  have v_lt: "unat ?v < length (lin_u32_buf_data b)"
    using assms by (simp add: valid_forest_def)
  have "unat (u64_of_u32 ?v) = unat ?v"
  proof -
    have b32: "unat ?v < 2 ^ 32" using unsigned_less[of ?v, where 'a=nat] by simp
    have b64: "unat ?v < 2 ^ 64" using b32 by simp
    show ?thesis
      using b64 by (simp add: u64_of_u32_def unsigned_ucast_eq take_bit_eq_mod)
  qed
  thus ?thesis
    using assms(2) v_lt by (simp add: lin_u32_buf_get_def read_at_def)
qed

export_code entry_forest_chase entry_forest_bench
  in LambekIR module_name ForestChase file_prefix ForestChase

end
