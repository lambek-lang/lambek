theory LNLRef_Tests imports LNLRef begin

section \<open>Linear synthesis from list programs\<close>

definition swap_spec :: "u64 list \<Rightarrow> u64 \<Rightarrow> u64 \<Rightarrow> u64 list nres" where
  "swap_spec xs i j =
    aget xs i >>= (\<lambda>x. aget xs j >>= (\<lambda>y.
    let ys = aset xs i y in RETURN (aset ys j x)))"

lnlref_definition swap_vec (v :: lin_u64_vec ^d, i :: u64 ^k, j :: u64 ^k) is swap_spec

definition branch_spec :: "u64 \<Rightarrow> u64 nres" where
  "branch_spec k = (case vec_alloc 4 of None \<Rightarrow> RETURN 9 | Some xs \<Rightarrow>
     if k = 0 then RETURN 0 else apush xs k >>= (\<lambda>ys. RETURN (alen ys)))"

lnlref_definition branch_cleanup_vec (k :: u64 ^k) is branch_spec

text \<open>Match the generated equation directly so that omitting a disposer
  fails this test even though disposal is observationally the identity.\<close>
lemma branch_cleanup_inserted:
  "branch_cleanup_vec k = (case lin_u64_vec_alloc 4 of None \<Rightarrow> 9 | Some v \<Rightarrow>
    if u64_eq k 0 then lin_u64_vec_free_then v 0 else
      let w = lin_u64_vec_push v k in lin_u64_vec_free_then w (lin_u64_vec_len w))"
  by (rule branch_cleanup_vec_code)

lemma branch_cleanup_vec_correct: "branch_cleanup_vec k = (if k = 0 then 0 else 1)"
  by (simp add: branch_cleanup_inserted lin_u64_vec_alloc_def max_elements_def
        u64_eq_def lin_u64_vec_push_def lin_u64_vec_len_def Let_def)

definition rev_inv :: "u64 list \<Rightarrow> u64 \<times> u64 list \<Rightarrow> bool" where
  "rev_inv xs = (\<lambda>(i,ys). length ys = length xs \<and> unat i \<le> length xs \<and>
    (\<forall>k<length xs. ys ! k = (if k < unat i \<or> length xs - Suc k < unat i
      then xs ! (length xs - Suc k) else xs ! k)))"

definition reverse_spec :: "u64 list \<Rightarrow> u64 list nres" where
  "reverse_spec xs = WHILEIT (rev_inv xs)
    (\<lambda>(i,ys). i < alen ys - i)
    (\<lambda>(i,ys). let j = alen ys - i - 1 in swap_spec ys i j >>= (\<lambda>zs. RETURN (i+1,zs)))
    (0,xs) >>= (\<lambda>(i,ys). RETURN ys)"

lnlref_definition reverse_vec (v :: lin_u64_vec ^d) is reverse_spec

definition ordered :: "u64 list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> bool" where
  "ordered ys n j \<longleftrightarrow> (\<forall>p q. p < q \<longrightarrow> q < n \<longrightarrow> q \<noteq> j \<longrightarrow> ys ! p \<le> ys ! q)"

definition sort_inv :: "u64 list \<Rightarrow> u64 \<times> u64 list \<Rightarrow> bool" where
  "sort_inv xs = (\<lambda>(i,ys). length ys = length xs \<and> mset_eq ys xs \<and>
     unat i \<le> length xs \<and> ordered ys (unat i) 0)"

definition insert_inv :: "u64 list \<Rightarrow> u64 \<Rightarrow> u64 \<times> u64 list \<Rightarrow> bool" where
  "insert_inv xs i = (\<lambda>(j,ys). length ys = length xs \<and> mset_eq ys xs \<and>
     unat j \<le> unat i \<and> ordered ys (Suc (unat i)) (unat j))"

definition insertion_sort_spec :: "u64 list \<Rightarrow> u64 list nres" where
  "insertion_sort_spec xs = WHILEIT (sort_inv xs)
    (\<lambda>(i,ys). i < alen ys)
    (\<lambda>(i,ys). WHILEIT (insert_inv xs i)
      (\<lambda>(j,zs). 0 < j)
      (\<lambda>(j,zs). ASSERT (unat j < length zs \<and> 0 < unat j) >>= (\<lambda>_.
         aget zs j >>= (\<lambda>x. aget zs (j-1) >>= (\<lambda>y.
           if x < y then swap_spec zs (j-1) j >>= (\<lambda>ws. RETURN (j-1,ws))
           else RETURN (0,zs)))))
      (i,ys) >>= (\<lambda>(j,zs). RETURN (i+1,zs)))
    (0,xs) >>= (\<lambda>(i,ys). RETURN ys)"

lnlref_definition insertion_sort_vec (v :: lin_u64_vec ^d) is insertion_sort_spec

section \<open>Exchange and bounded index arithmetic\<close>

lemma return_bind [simp]: "RETURN x >>= f = f x"
  by (cases "f x") (simp_all add: RETURN_def)

definition exchange where "exchange xs i j = xs[i := xs ! j, j := xs ! i]"

lemma exchange_len [simp]: "length (exchange xs i j) = length xs"
  by (simp add: exchange_def)

lemma exchange_nth:
  "k < length xs \<Longrightarrow> exchange xs i j ! k =
    (if k = j then xs ! i else if k = i then xs ! j else xs ! k)"
  by (simp add: exchange_def nth_list_update)

lemma exchange_mset:
  assumes i: "i < length xs" and j: "j < length xs"
  shows "mset_eq (exchange xs i j) xs"
proof (cases "i = j")
  case True then show ?thesis by (simp add: exchange_def)
next
  case False
  show ?thesis unfolding mset_eq_def
  proof
    fix x
    have j': "j < length (xs[i := xs ! j])" using j by simp
    show "count_list (exchange xs i j) x = count_list xs x"
      using count_update[OF i, of "xs ! j" x] count_update[OF j', of "xs ! i" x] False
      by (simp add: exchange_def; arith)
  qed
qed

lemma swap_spec_eq:
  "unat i < length xs \<Longrightarrow> unat j < length xs \<Longrightarrow>
    swap_spec xs i j = RETURN (exchange xs (unat i) (unat j))"
  by (simp add: swap_spec_def aget_def ASSERT_def aset_def Let_def exchange_def)

lemma swap_vec_correct:
  assumes "unat i < length (lv_list v)" "unat j < length (lv_list v)"
  shows "lv_list (swap_vec v i j) = exchange (lv_list v) (unat i) (unat j)"
  using swap_vec_refine[of v i j] assms
  by (simp add: refines_def swap_spec_eq RETURN_def)

lemma alen_nat: "length xs < 2^64 \<Longrightarrow> unat (alen xs) = length xs"
  by (simp add: alen_def unat_of_nat)

lemma inc_nat: "Suc (unat (i::u64)) < 2^64 \<Longrightarrow> unat (i+1) = Suc (unat i)"
  using unat_add_lem[of i 1] by simp

lemma dec_nat: "0 < unat (i::u64) \<Longrightarrow> unat (i-1) = unat i - 1"
  by (subst unat_sub) (simp_all add: word_le_nat_alt)

section \<open>Reversal\<close>

lemma rev_step:
  assumes inv: "rev_inv xs (i,ys)" and g: "unat i < length xs - unat i"
    and inc: "unat (i+1) = Suc (unat i)"
  shows "rev_inv xs (i+1, exchange ys (unat i) (length xs - Suc (unat i)))"
proof -
  let ?n = "length xs" and ?a = "unat i" and ?b = "length xs - Suc (unat i)"
  have len: "length ys = ?n" and at_k: "\<And>k. k < ?n \<Longrightarrow>
    ys ! k = (if k < ?a \<or> ?n - Suc k < ?a then xs ! (?n - Suc k) else xs ! k)"
    using inv unfolding rev_inv_def by auto
  have a: "?a < ?n" and b: "?b < ?n" and ab: "?a \<le> ?b" and ba: "?n - Suc ?b = ?a"
    using g by arith+
  have ya: "ys ! ?a = xs ! ?a" using at_k[OF a] ab by simp
  have yb: "ys ! ?b = xs ! ?b" using at_k[OF b] ab ba by simp
  show ?thesis unfolding rev_inv_def
  proof (simp only: split_conv exchange_len inc len, intro conjI allI impI)
    show "?n = ?n" by simp
    show "Suc ?a \<le> ?n" using a by simp
    fix k assume k: "k < ?n"
    have ky: "k < length ys" using k len by simp
    show "exchange ys ?a ?b ! k = (if k < Suc ?a \<or> ?n - Suc k < Suc ?a
      then xs ! (?n - Suc k) else xs ! k)"
    proof (cases "k = ?b")
      case True then show ?thesis using exchange_nth[OF ky, of ?a ?b] ya ba by simp
    next
      case False
      have neq: "?n - Suc k \<noteq> ?a" using False k by arith
      show ?thesis using exchange_nth[OF ky, of ?a ?b] False at_k[OF k] yb neq
        by (cases "k = ?a") (auto simp: less_Suc_eq)
    qed
  qed
qed

lemma rev_remaining:
  assumes "length xs < 2^64" "rev_inv xs (i,ys)"
  shows "unat (alen ys - i) = length xs - unat i"
proof -
  have len: "unat (alen ys) = length xs" and i: "unat i \<le> length xs"
    using assms by (auto simp: rev_inv_def alen_nat)
  then have "i \<le> alen ys" by (simp add: word_le_nat_alt)
  then show ?thesis by (simp add: unat_sub len)
qed

lemma reverse_spec_correct:
  assumes bound: "length xs < 2^64"
  shows "reverse_spec xs \<le> SPEC (\<lambda>ys. ys = rev xs)"
  unfolding reverse_spec_def
  apply (rule bind_le[where P="\<lambda>(i,ys). ys = rev xs"])
   apply (rule WHILEIT_rule[where R="measure (\<lambda>(i,ys). length xs - unat i)"])
      apply simp
     apply (simp add: rev_inv_def)
    apply (simp only: split_paired_all split_conv)
    subgoal for i ys
    proof -
      assume inv: "rev_inv xs (i,ys)" and guard: "i < alen ys - i"
      have len: "length ys = length xs" using inv by (simp add: rev_inv_def)
      have rem: "unat (alen ys - i) = length xs - unat i" by (rule rev_remaining[OF bound inv])
      have g: "unat i < length xs - unat i" using unat_mono[OF guard] rem by simp
      have i: "unat i < length ys" and pos: "0 < unat (alen ys - i)"
        and succ: "Suc (unat i) < 2^64" using g len rem bound by arith+
      have j: "unat (alen ys - i - 1) = length xs - Suc (unat i)"
        using dec_nat[OF pos] rem by simp
      have jb: "unat (alen ys - i - 1) < length ys" using i j len by arith
      show ?thesis using rev_step[OF inv g inc_nat[OF succ]] g
        by (simp add: Let_def swap_spec_eq[OF i jb] j inc_nat[OF succ]; arith)
    qed
   apply (simp only: split_paired_all split_conv)
   subgoal for i ys
   proof -
     assume inv: "rev_inv xs (i,ys)" and guard: "\<not> i < alen ys - i"
     have g: "length xs - unat i \<le> unat i"
       using guard by (simp add: word_less_nat_alt rev_remaining[OF bound inv])
     show "ys = rev xs"
     proof (rule nth_equalityI)
       show "length ys = length (rev xs)" using inv by (simp add: rev_inv_def)
       fix k assume "k < length ys"
       then have k: "k < length xs" using inv by (simp add: rev_inv_def)
       have "k < unat i \<or> length xs - Suc k < unat i" using k g by arith
       then show "ys ! k = rev xs ! k" using inv k by (auto simp: rev_inv_def rev_nth)
     qed
   qed
  by (auto split: prod.splits)

theorem reverse_vec_correct: "lv_list (reverse_vec v) = rev (lv_list v)"
  using refinesD[OF reverse_vec_refine[of v] reverse_spec_correct[OF lv_bound]] by simp

section \<open>Insertion sort\<close>

text \<open>All pairs in the prefix are ordered except possibly those ending at
  the insertion cursor. Swapping moves that exception one position left.
  Cursor zero leaves no exception because the first index is strictly smaller.\<close>

lemma ordered_swap:
  assumes ord: "ordered ys n j" and n: "n \<le> length ys" and j: "0 < j"
    and lt: "ys ! j < ys ! (j-1)"
  shows "ordered (exchange ys (j-1) j) n (j-1)"
  unfolding ordered_def
proof (intro allI impI)
  fix p q assume pq: "p < q" and q: "q < n" and ne: "q \<noteq> j-1"
  have old: "\<And>a b. a < b \<Longrightarrow> b < n \<Longrightarrow> b \<noteq> j \<Longrightarrow> ys ! a \<le> ys ! b"
    using ord unfolding ordered_def by blast
  have p': "p < length ys" and q': "q < length ys" using n pq q by arith+
  show "exchange ys (j-1) j ! p \<le> exchange ys (j-1) j ! q"
  proof (cases "q = j")
    case True
    have le: "ys ! p \<le> ys ! (j-1)"
    proof (cases "p = j-1")
      case True then show ?thesis by simp
    next
      case False show ?thesis by (rule old) (use False pq q True j in arith)+
    qed
    show ?thesis unfolding exchange_nth[OF p'] exchange_nth[OF q'] using True pq le less_imp_le[OF lt] by simp
  next
    case False
    have a: "p = j \<Longrightarrow> ys ! (j-1) \<le> ys ! q"
      by (rule old) (use pq q False in arith)+
    have b: "p = j-1 \<Longrightarrow> ys ! j \<le> ys ! q"
      by (rule old) (use pq q False in arith)+
    show ?thesis unfolding exchange_nth[OF p'] exchange_nth[OF q']
      using old[OF pq q False] ne False a b by (auto split: if_splits)
  qed
qed

lemma ordered_stop:
  assumes ord: "ordered ys n j" and le: "ys ! (j-1) \<le> ys ! j"
  shows "ordered ys n 0"
  unfolding ordered_def
proof (intro allI impI)
  fix p q assume pq: "p < q" and q: "q < n"
  have old: "\<And>a b. a < b \<Longrightarrow> b < n \<Longrightarrow> b \<noteq> j \<Longrightarrow> ys ! a \<le> ys ! b"
    using ord unfolding ordered_def by blast
  show "ys ! p \<le> ys ! q"
  proof (cases "q = j")
    case True
    have "ys ! p \<le> ys ! (j-1)"
    proof (cases "p = j-1")
      case True then show ?thesis by simp
    next
      case False show ?thesis by (rule old) (use False pq q True in arith)+
    qed
    then show ?thesis using le True by (meson order_trans)
  next
    case False show ?thesis by (rule old[OF pq q False])
  qed
qed

lemma insertion_sort_spec_correct:
  assumes bound: "length xs < 2^64"
  shows "insertion_sort_spec xs \<le> SPEC (\<lambda>ys. sorted ys \<and> mset_eq ys xs)"
  unfolding insertion_sort_spec_def
  apply (rule bind_le[where P="\<lambda>(i,ys). sorted ys \<and> mset_eq ys xs"])
   apply (rule WHILEIT_rule[where R="measure (\<lambda>(i,ys). length xs - unat i)"])
      apply simp
     apply (simp add: sort_inv_def ordered_def)
    apply (simp only: split_paired_all split_conv)
    subgoal for i ys
    proof -
      assume inv: "sort_inv xs (i,ys)" and guard: "i < alen ys"
      have len: "length ys = length xs" and ord: "ordered ys (unat i) 0"
        and ms: "mset_eq ys xs" using inv by (auto simp: sort_inv_def)
      have g: "unat i < length xs" using unat_mono[OF guard] len bound by (simp add: alen_nat)
      have inc: "unat (i+1) = Suc (unat i)" by (rule inc_nat) (use g bound in arith)
      have start: "ordered ys (Suc (unat i)) (unat i)"
        using ord by (auto simp: ordered_def less_Suc_eq)
      show ?thesis
        apply (rule bind_le[where P="\<lambda>(j,zs). sort_inv xs (i+1,zs)"])
         apply (rule WHILEIT_rule[where R="measure (\<lambda>(j,zs). unat j)"])
            apply simp
           apply (simp add: insert_inv_def len ms start)
          apply (simp only: split_paired_all split_conv)
          subgoal for j zs
          proof -
            assume inner: "insert_inv xs i (j,zs)" and guard': "0 < j"
            have l: "length zs = length xs" and m: "mset_eq zs xs"
              and ji: "unat j \<le> unat i" and o: "ordered zs (Suc (unat i)) (unat j)"
              using inner by (auto simp: insert_inv_def)
            have pos: "0 < unat j" using unat_mono[OF guard'] by simp
            have prev: "unat (j-1) = unat j - 1" by (rule dec_nat[OF pos])
            have a: "unat (j-1) < length zs" and b: "unat j < length zs"
              and n: "Suc (unat i) \<le> length zs" using prev ji l g by arith+
            have m': "mset_eq (exchange zs (unat j - 1) (unat j)) xs"
              using mset_eq_trans[OF exchange_mset[OF a b] m] prev by simp
            show ?thesis
            proof (cases "zs ! unat j < zs ! (unat j - 1)")
              case True
              have moved: "ordered (exchange zs (unat j - 1) (unat j))
                (Suc (unat i)) (unat j - 1)" by (rule ordered_swap[OF o n pos True])
              show ?thesis
                using pos a b prev ji True moved m' l
                by (simp add: aget_def ASSERT_def swap_spec_eq[OF a b] insert_inv_def; arith)
            next
              case False
              have stopped: "ordered zs (Suc (unat i)) 0"
                by (rule ordered_stop[OF o]) (use False in simp)
              show ?thesis using pos a b prev False stopped m l
                by (simp add: aget_def ASSERT_def insert_inv_def)
            qed
          qed
         apply (simp only: split_paired_all split_conv)
         subgoal for j zs
         proof -
           assume inner: "insert_inv xs i (j,zs)" and stop: "\<not> 0 < j"
           have "unat j = 0" using stop by (simp add: word_less_nat_alt)
           then show "sort_inv xs (i+1,zs)" using inner g
             by (simp add: insert_inv_def sort_inv_def inc)
         qed
        apply (simp only: split_paired_all split_conv)
        using inc g by (simp; arith)
    qed
   apply (simp only: split_paired_all split_conv)
   subgoal for i ys
   proof -
     assume inv: "sort_inv xs (i,ys)" and stop: "\<not> i < alen ys"
     have len: "length ys = length xs" using inv by (simp add: sort_inv_def)
     have "length ys \<le> unat i" using bound stop len by (simp add: word_less_nat_alt alen_nat)
     then have "unat i = length ys" using inv by (auto simp: sort_inv_def)
     then show "sorted ys \<and> mset_eq ys xs" using inv
       by (auto simp: sort_inv_def ordered_def sorted_iff_nth_mono_less)
   qed
  by (auto split: prod.splits)

theorem insertion_sort_vec_correct:
  "sorted (lv_list (insertion_sort_vec v)) \<and> mset_eq (lv_list (insertion_sort_vec v)) (lv_list v)"
  using refinesD[OF insertion_sort_vec_refine[of v] insertion_sort_spec_correct[OF lv_bound]] by simp

section \<open>Kernel and extraction smoke test\<close>

definition entry_lnlref_smoke :: "unit \<Rightarrow> u64" where
  "entry_lnlref_smoke u = (case lin_u64_vec_alloc 3 of None \<Rightarrow> 8 | Some v \<Rightarrow>
    let a = lin_u64_vec_push v 2;
        b = lin_u64_vec_push a 3;
        c = lin_u64_vec_push b 1;
        r = reverse_vec c;
        s = insertion_sort_vec r;
        x = lin_u64_vec_get s 0;
        y = lin_u64_vec_get s 1;
        z = lin_u64_vec_get s 2
    in lin_u64_vec_free_then s
       (if u64_eq x 1 then if u64_eq y 2 then if u64_eq z 3
        then branch_cleanup_vec 0 else 3 else 2 else 1))"

lemma entry_lnlref_smoke_result: "entry_lnlref_smoke () = 0"
  by code_simp

ML \<open>
  local
    val results = @{thms swap_vec_refine reverse_vec_refine insertion_sort_vec_refine
      branch_cleanup_vec_refine swap_vec_correct reverse_vec_correct insertion_sort_vec_correct
      branch_cleanup_inserted branch_cleanup_vec_correct entry_lnlref_smoke_result}
  in
    val _ = Thm.consolidate results
    val _ = if null (Thm_Deps.all_oracles results) then () else error "Untrusted proof dependency"
  end
\<close>

export_code entry_lnlref_smoke in LambekIR module_name LNLRefTests file_prefix LNLRefTests

end
