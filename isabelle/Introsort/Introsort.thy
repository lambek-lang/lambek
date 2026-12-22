theory Introsort imports LambekLNLRef.LNLRef_Tests begin

section \<open>Loop and range rules\<close>

lemma loop_rule:
  assumes "I s"
    "\<And>x. I x \<Longrightarrow> b x \<Longrightarrow> f x \<le> SPEC (\<lambda>y. I y \<and> m y < (m x :: nat))"
    "\<And>x. I x \<Longrightarrow> \<not> b x \<Longrightarrow> P x"
  shows "WHILET b f s \<le> SPEC P"
proof -
  have t: "total (\<lambda>_. True) b f P x" if "I x" for x
    using that
  proof (induct x rule: measure_induct_rule[where f=m])
    case (less x)
    show ?case
    proof (cases "b x")
      case True
      obtain X where "f x = RES X" "\<forall>y\<in>X. I y \<and> m y < m x"
        using assms(2)[OF less.prems True] unfolding le_SPEC by auto
      show ?thesis by (rule total.step[where X=X]) (use True \<open>f x = RES X\<close> \<open>\<forall>y\<in>X. I y \<and> m y < m x\<close> in \<open>auto intro: less.hyps\<close>)
    next
      case False thus ?thesis by (intro total.exit_case) (auto intro: assms(3)[OF less.prems])
    qed
  qed
  have "\<exists>Q. total (\<lambda>_. True) b f Q s" using t[OF assms(1)] by blast
  thus ?thesis using t[OF assms(1)] unfolding WHILET_def WHILEIT_def SPEC_def by auto
qed

lemma get_bind: "unat i < length xs \<Longrightarrow> aget xs i >>= f = f (xs ! unat i)"
  by (simp add: aget_def ASSERT_def)

lemma sub_nat: "unat (j::u64) \<le> unat i \<Longrightarrow> unat (i-j) = unat i - unat j"
  by (rule unat_sub) (simp add: word_le_nat_alt)
lemma plus_nat: "unat (i::u64) + unat j < 2^64 \<Longrightarrow> unat (i+j) = unat i + unat j"
  using unat_add_lem[of i j] by simp
lemma word_bound: "unat (w::u64) < 2^64"
  using unsigned_less[of w, where 'a=nat] by simp
lemma next_nat: "unat (i::u64) < unat (j::u64) \<Longrightarrow> unat (i+1) = Suc (unat i)"
  by (rule inc_nat) (use word_bound[of j] in arith)

definition frame :: "u64 list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> u64 list \<Rightarrow> bool" where
  "frame xs l h ys \<longleftrightarrow> length ys = length xs \<and> mset_eq ys xs \<and>
    (\<forall>k. k < l \<or> h \<le> k \<longrightarrow> ys ! k = xs ! k)"
lemma frame_id [simp]: "frame xs l h xs" by (simp add: frame_def)
lemma frame_len: "frame xs l h ys \<Longrightarrow> length ys = length xs" by (simp add: frame_def)
lemma frame_trans: "frame xs l h ys \<Longrightarrow> frame ys l h zs \<Longrightarrow> frame xs l h zs"
  unfolding frame_def by (auto intro: mset_eq_trans)
lemma frame_widen: "frame xs a b ys \<Longrightarrow> l \<le> a \<Longrightarrow> b \<le> h \<Longrightarrow> frame xs l h ys"
  unfolding frame_def by auto
lemma frame_swap:
  assumes "l \<le> i" "i < h" "l \<le> j" "j < h" "h \<le> length xs"
  shows "frame xs l h (exchange xs i j)"
  using assms exchange_mset[of i xs j]
  by (auto simp: frame_def exchange_def nth_list_update)

definition segment where "segment xs l h = take (h-l) (drop l xs)"
definition mono_on_range :: "u64 list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> bool" where
  "mono_on_range xs l h \<longleftrightarrow> (\<forall>i j. l \<le> i \<longrightarrow> i < j \<longrightarrow> j < h \<longrightarrow> xs ! i \<le> xs ! j)"
definition sorts where
  "sorts xs l h ys \<longleftrightarrow> frame xs l h ys \<and> sorted (segment ys l h)"

lemma segment_mono: "h \<le> length xs \<Longrightarrow> mono_on_range xs l h \<Longrightarrow> sorted (segment xs l h)"
  by (auto simp: segment_def sorted_iff_nth_mono_less mono_on_range_def)

lnlref_definition swap_slice (s :: mut_u64_slice ^d, i :: u64 ^k, j :: u64 ^k) is swap_spec

section \<open>Insertion by shifting a hole\<close>

definition shift_spec :: "u64 list \<Rightarrow> u64 \<Rightarrow> u64 \<Rightarrow> u64 list nres" where
  "shift_spec xs lo i = aget xs i >>= (\<lambda>key.
    WHILET (\<lambda>(ys,j,go). go = (1::u64))
      (\<lambda>(ys,j,go). if lo < j then aget ys (j-1) >>= (\<lambda>a.
        if key < a then RETURN (aset ys j a,j-1,1) else RETURN (ys,j,0))
        else RETURN (ys,j,0))
      (xs,i,1) >>= (\<lambda>(ys,j,go). RETURN (aset ys j key)))"

lnlref_definition shift_slice (s :: mut_u64_slice ^d, lo :: u64 ^k, i :: u64 ^k) is shift_spec

definition insertion_spec :: "u64 list \<Rightarrow> u64 \<Rightarrow> u64 \<Rightarrow> u64 list nres" where
  "insertion_spec xs lo hi = WHILET (\<lambda>(ys,i). i < hi)
    (\<lambda>(ys,i). shift_spec ys lo i >>= (\<lambda>zs. RETURN (zs,i+1)))
    (xs,lo) >>= (\<lambda>(ys,i). RETURN ys)"
lnlref_definition insertion_sort_slice (s :: mut_u64_slice ^d, lo :: u64 ^k, hi :: u64 ^k) is insertion_spec

definition gap where
  "gap xs l i key ys j \<longleftrightarrow> l \<le> j \<and> j \<le> i \<and> frame xs l (Suc i) (ys[j:=key]) \<and>
    (\<forall>k. l \<le> k \<and> k < j \<longrightarrow> ys ! k = xs ! k) \<and>
    (\<forall>k. j < k \<and> k \<le> i \<longrightarrow> ys ! k = xs ! (k-1) \<and> key \<le> ys ! k)"

lemma gap_move:
  assumes g: "gap xs l i key ys j" and i: "i < length xs"
    and j: "l < j" and lt: "key < ys ! (j-1)"
  shows "gap xs l i key (ys[j:=ys ! (j-1)]) (j-1)"
proof -
  have ji: "j \<le> i" and f: "frame xs l (Suc i) (ys[j:=key])"
    and a: "ys ! (j-1) = xs ! (j-1)" using g j by (auto simp: gap_def)
  have len: "length ys = length xs" using frame_len[OF f] by simp
  have eq: "exchange (ys[j:=key]) (j-1) j = ys[j:=ys ! (j-1), j-1:=key]"
    using i j ji len by (intro nth_equalityI) (auto simp: exchange_def nth_list_update)
  have f': "frame xs l (Suc i) (ys[j:=ys ! (j-1), j-1:=key])"
    unfolding eq[symmetric] by (rule frame_trans[OF f], rule frame_swap) (use i j ji len in \<open>simp; arith\<close>)+
  have right: "\<And>k. j < k \<Longrightarrow> k \<le> i \<Longrightarrow> ys ! k = xs ! (k-1) \<and> key \<le> ys ! k"
    using g unfolding gap_def by blast
  show ?thesis unfolding gap_def
  proof (intro conjI allI impI)
    show "l \<le> j-1" "j-1 \<le> i" using j ji by arith+
    show "frame xs l (Suc i) (ys[j:=ys ! (j-1),j-1:=key])" by fact
    show "\<And>k. l \<le> k \<and> k < j-1 \<Longrightarrow> ys[j:=ys ! (j-1)] ! k = xs ! k"
      using g by (auto simp: gap_def)
    fix k assume k: "j-1 < k \<and> k \<le> i"
    have "k=j \<or> j<k" and bound: "k < length ys" using k i len by arith+
    then show "ys[j:=ys ! (j-1)] ! k = xs ! (k-1)" "key \<le> ys[j:=ys ! (j-1)] ! k"
      using right[of k] k lt a by (auto simp: nth_list_update)
  qed
qed

lemma gap_close:
  assumes g: "gap xs l i key ys j" and ord: "mono_on_range xs l i"
    and i: "i < length ys" and stop: "j = l \<or> ys ! (j-1) \<le> key"
  shows "mono_on_range (ys[j:=key]) l (Suc i)"
proof -
  have ji: "j \<le> i" using g by (simp add: gap_def)
  have a: "\<And>p. l \<le> p \<Longrightarrow> p < j \<Longrightarrow> ys ! p = xs ! p"
    and b: "\<And>q. j < q \<Longrightarrow> q \<le> i \<Longrightarrow> ys ! q = xs ! (q-1) \<and> key \<le> ys ! q"
    using g unfolding gap_def by blast+
  have le: "\<And>p q. l \<le> p \<Longrightarrow> p \<le> q \<Longrightarrow> q < i \<Longrightarrow> xs ! p \<le> xs ! q"
    using ord unfolding mono_on_range_def by (metis le_eq_less_or_eq order_refl)
  have before: "ys ! p \<le> key" if "l \<le> p" "p < j" for p
  proof -
    have z: "l < j" using that by simp
    have z': "l \<le> j-1" "j-1 < j" using z by arith+
    have "ys ! p \<le> ys ! (j-1)" unfolding a[OF that] a[OF z']
      by (rule le) (use that ji in arith)+
    thus ?thesis using stop z by auto
  qed
  show ?thesis unfolding mono_on_range_def
  proof (intro allI impI)
    fix p q assume pq: "l \<le> p" "p < q" "q < Suc i"
    show "ys[j:=key] ! p \<le> ys[j:=key] ! q"
    proof (cases "q < j")
      case True
      have "xs ! p \<le> xs ! q" by (rule le) (use pq True ji in arith)+
      thus ?thesis using True pq i by (simp add: nth_list_update a)
    next
      case False
      have right: "key \<le> ys[j:=key] ! q" using False pq i b[of q] by (auto simp: nth_list_update)
      show ?thesis
      proof (cases "j < p")
        case True
        have "xs ! (p-1) \<le> xs ! (q-1)" by (rule le) (use g True pq in \<open>simp add: gap_def; arith\<close>)+
        thus ?thesis using True pq i b[of p] b[of q] by (auto simp: nth_list_update)
      next
        case False
        have "p < length ys" using pq i by arith
        then show ?thesis using before[of p] False pq right by (cases "p=j") auto
      qed
    qed
  qed
qed

lemma gap_length: "gap xs l i key ys j \<Longrightarrow> length ys = length xs"
  by (simp add: gap_def frame_def)

lemma shift_ok:
  assumes li: "unat lo \<le> unat i" and i: "unat i < length xs"
    and ord: "mono_on_range xs (unat lo) (unat i)"
  shows "shift_spec xs lo i \<le> SPEC (\<lambda>ys. frame xs (unat lo) (Suc (unat i)) ys \<and>
    mono_on_range ys (unat lo) (Suc (unat i)))"
  unfolding shift_spec_def get_bind[OF i]
  apply (rule bind_le[where P="\<lambda>(ys,j,go). gap xs (unat lo) (unat i) (xs ! unat i) ys (unat j) \<and>
    (unat j = unat lo \<or> ys ! (unat j-1) \<le> xs ! unat i)"])
   apply (rule loop_rule[where I="\<lambda>(ys,j,go). gap xs (unat lo) (unat i) (xs ! unat i) ys (unat j) \<and>
     (go = 1 \<or> unat j = unat lo \<or> ys ! (unat j-1) \<le> xs ! unat i)"
     and m="\<lambda>(ys,j,go). unat j + (if go = 1 then 1 else 0)"])
     apply (auto simp: gap_def li)[1]
    apply (simp (no_asm_use) only: split_paired_all split_conv)
    subgoal for ys j go
    proof -
      let ?k = "xs ! unat i"
      assume inv: "gap xs (unat lo) (unat i) ?k ys (unat j) \<and>
        (go = 1 \<or> unat j = unat lo \<or> ys ! (unat j-1) \<le> ?k)" and go: "go = 1"
      have g: "gap xs (unat lo) (unat i) ?k ys (unat j)" using inv by simp
      have l: "unat lo \<le> unat j" and b: "unat j < length ys"
        using g i by (auto simp: gap_def frame_def)
      show ?thesis
      proof (cases "lo < j")
        case True
        have a: "unat lo < unat j" using unat_mono[OF True] .
        have d: "unat (j-1) = unat j-1" by (rule dec_nat) (use a in arith)
        have r: "unat (j-1) < length ys" using d b by arith
        show ?thesis using g go True a gap_move[OF g i a]
          by (auto simp: get_bind[OF r] d aset_def split: if_splits)
      next
        case False thus ?thesis using go g l by (simp add: word_less_nat_alt)
      qed
    qed
   apply (auto simp only: split_paired_all split_conv)[1]
  apply (simp only: split_paired_all split_conv RETURN_le_SPEC aset_def)
  subgoal for ys j go
    apply (rule conjI)
     apply (simp add: gap_def)
    apply (rule gap_close[OF _ ord])
      apply (erule conjunct1)
     apply (drule conjunct1, drule gap_length, simp add: i)
    by (erule conjunct2)
  done

lemma insertion_ok:
  assumes lh: "unat lo \<le> unat hi" and h: "unat hi \<le> length xs"
  shows "insertion_spec xs lo hi \<le> SPEC (sorts xs (unat lo) (unat hi))"
  unfolding insertion_spec_def
  apply (rule bind_le[where P="\<lambda>(ys,i). sorts xs (unat lo) (unat hi) ys"])
   apply (rule loop_rule[where I="\<lambda>(ys,i). frame xs (unat lo) (unat hi) ys \<and>
      unat lo \<le> unat i \<and> unat i \<le> unat hi \<and> mono_on_range ys (unat lo) (unat i)"
      and m="\<lambda>(ys,i). unat hi - unat i"])
     apply (simp add: lh mono_on_range_def)
    apply (simp only: split_paired_all split_conv)
    subgoal for ys i
    proof -
      assume inv: "frame xs (unat lo) (unat hi) ys \<and> unat lo \<le> unat i \<and>
        unat i \<le> unat hi \<and> mono_on_range ys (unat lo) (unat i)" and g: "i < hi"
      have a: "unat i < unat hi" using g by (simp add: word_less_nat_alt)
      have f: "frame xs (unat lo) (unat hi) ys" and l: "unat lo \<le> unat i"
        and b: "unat i < length ys" and o: "mono_on_range ys (unat lo) (unat i)"
        using inv a h by (auto dest: frame_len)
      have t: "\<And>zs. frame ys (unat lo) (Suc (unat i)) zs \<Longrightarrow> frame xs (unat lo) (unat hi) zs"
        by (rule frame_trans[OF f], erule frame_widen) (use a in simp_all)
      show ?thesis by (rule bind_le[OF shift_ok[OF l b o]])
        (use a l in \<open>auto simp: next_nat[OF a] t; arith\<close>)
    qed
   apply (simp only: split_paired_all split_conv)
   using h apply (auto simp: sorts_def word_less_nat_alt frame_def intro!: segment_mono)[1]
  by (auto split: prod.splits)

theorem insertion_sort_slice_correct:
  "unat lo \<le> unat hi \<Longrightarrow> unat hi \<le> length (slice_data s) \<Longrightarrow>
    sorts (slice_data s) (unat lo) (unat hi) (slice_data (insertion_sort_slice s lo hi))"
  using refinesD[OF insertion_sort_slice_refine[of s lo hi] insertion_ok] by (simp add: slice_list_def)

section \<open>Floyd heap construction and extraction\<close>

definition child_spec :: "u64 list \<Rightarrow> u64 \<Rightarrow> u64 \<Rightarrow> u64 \<Rightarrow> (u64 list \<times> u64) nres" where
  "child_spec xs lo n c =
    (if c+1 < n then aget xs (lo+c) >>= (\<lambda>a. aget xs (lo+(c+1)) >>= (\<lambda>b.
       if a < b then RETURN (xs,c+1) else RETURN (xs,c)))
     else RETURN (xs,c))"
lnlref_definition child_slice (s :: mut_u64_slice ^d, lo :: u64 ^k, n :: u64 ^k, c :: u64 ^k) is child_spec

definition sift_spec :: "u64 list \<Rightarrow> u64 \<Rightarrow> u64 \<Rightarrow> u64 \<Rightarrow> u64 list nres" where
  "sift_spec xs lo n r = WHILET (\<lambda>(ys,i). i < n div 2)
    (\<lambda>(ys,i). child_spec ys lo n (i+i+1) >>= (\<lambda>(zs,c).
      aget zs (lo+i) >>= (\<lambda>x. aget zs (lo+c) >>= (\<lambda>y.
        if x < y then swap_spec zs (lo+i) (lo+c) >>= (\<lambda>ws. RETURN (ws,c))
        else RETURN (zs,n)))))
    (xs,r) >>= (\<lambda>(ys,i). RETURN ys)"
lnlref_definition sift_down_slice (s :: mut_u64_slice ^d, lo :: u64 ^k, n :: u64 ^k, r :: u64 ^k) is sift_spec

definition heap_spec :: "u64 list \<Rightarrow> u64 \<Rightarrow> u64 \<Rightarrow> u64 list nres" where
  "heap_spec xs lo hi = (let n = hi-lo in
    WHILET (\<lambda>(ys,i). 0 < i)
      (\<lambda>(ys,i). sift_spec ys lo n (i-1) >>= (\<lambda>zs. RETURN (zs,i-1)))
      (xs,n div 2) >>= (\<lambda>(ys,i).
    WHILET (\<lambda>(zs,j). 1 < j)
      (\<lambda>(zs,j). swap_spec zs lo (lo+(j-1)) >>= (\<lambda>a.
        sift_spec a lo (j-1) 0 >>= (\<lambda>b. RETURN (b,j-1))))
      (ys,n) >>= (\<lambda>(zs,j). RETURN zs)))"
lnlref_definition heapsort_slice (s :: mut_u64_slice ^d, lo :: u64 ^k, hi :: u64 ^k) is heap_spec

definition edge where "edge n p c \<longleftrightarrow> c < (n::nat) \<and> (c = p+p+1 \<or> c = p+p+2)"
lemma edge_lt: "edge n p c \<Longrightarrow> p < c" unfolding edge_def by arith
lemma edge_bound: "edge n p c \<Longrightarrow> c < n" by (simp add: edge_def)
lemma edge_unique: "edge n p c \<Longrightarrow> edge n q c \<Longrightarrow> p = q" unfolding edge_def by arith

abbreviation val_at where "val_at xs l i \<equiv> xs ! (l+i)"
definition heap where
  "heap xs l r n \<longleftrightarrow> (\<forall>p c. r \<le> p \<longrightarrow> edge n p c \<longrightarrow> val_at xs l c \<le> (val_at xs l p::u64))"
definition hole where
  "hole xs l r n i \<longleftrightarrow> (\<forall>p c. r \<le> p \<longrightarrow> edge n p c \<longrightarrow> p \<noteq> i \<longrightarrow>
    val_at xs l c \<le> (val_at xs l p::u64) \<and>
    (c=i \<longrightarrow> (\<forall>k. edge n i k \<longrightarrow> val_at xs l k \<le> val_at xs l p)))"
definition best where
  "best xs l n i k \<longleftrightarrow> edge n i k \<and> (\<forall>c. edge n i c \<longrightarrow> val_at xs l c \<le> (val_at xs l k::u64))"

lemma hole_start: "heap xs l (Suc r) n \<Longrightarrow> hole xs l r n r"
  unfolding heap_def hole_def by (metis edge_lt leD le_neq_implies_less Suc_leI)
lemma hole_done: "hole xs l r n i \<Longrightarrow> n div 2 \<le> i \<Longrightarrow> heap xs l r n"
  unfolding heap_def hole_def edge_def by (intro allI impI, drule_tac x=p in spec, drule_tac x=c in spec; auto; presburger)
lemma hole_stop: "hole xs l r n i \<Longrightarrow> best xs l n i k \<Longrightarrow> val_at xs l k \<le> val_at xs l i \<Longrightarrow> heap xs l r n"
    unfolding heap_def hole_def best_def
  apply (intro allI impI)
  subgoal for p c by (cases "p=i") (auto intro: order_trans[of _ "val_at xs l k"])
  done
lemma heap_done: "heap xs l r n \<Longrightarrow> hole xs l r n n"
  unfolding heap_def hole_def edge_def by auto

lemma hole_move:
  assumes h: "hole xs l r n i" and b: "best xs l n i k" and ri: "r \<le> i"
    and lt: "val_at xs l i < val_at xs l k" and len: "l+n \<le> length xs"
  shows "hole (exchange xs (l+i) (l+k)) l r n k"
proof -
  let ?ys = "exchange xs (l+i) (l+k)"
  have ik: "edge n i k" and mx: "\<And>c. edge n i c \<Longrightarrow> val_at xs l c \<le> val_at xs l k"
    using b unfolding best_def by auto
  have a: "i < k" and kn: "k < n" using edge_lt[OF ik] edge_bound[OF ik] by simp_all
  have at: "val_at ?ys l t = (if t=k then val_at xs l i else if t=i then val_at xs l k
      else val_at xs l t)" if "t < n" for t
    using exchange_nth[of "l+t" xs "l+i" "l+k"] len that by simp
  have old: "\<And>p c. r \<le> p \<Longrightarrow> edge n p c \<Longrightarrow> p \<noteq> i \<Longrightarrow> val_at xs l c \<le> val_at xs l p \<and>
    (c=i \<longrightarrow> (\<forall>d. edge n i d \<longrightarrow> val_at xs l d \<le> val_at xs l p))"
    using h unfolding hole_def by blast
  show ?thesis unfolding hole_def
  proof (intro allI impI conjI)
    fix p c assume rp: "r \<le> p" and e: "edge n p c" and pk: "p \<noteq> k"
    have pc: "p < c" and cn: "c < n" by (rule edge_lt[OF e], rule edge_bound[OF e])
    show "val_at ?ys l c \<le> val_at ?ys l p"
    proof (cases "p=i")
      case True thus ?thesis using pc cn mx[of c] e a lt by (auto simp: at)
    next
      case False
      have "c \<noteq> k" using False edge_unique[OF _ ik] e by blast
      thus ?thesis using old[OF rp e False] pk False pc cn ik by (auto simp: at)
    qed
  next
    fix p c d assume e: "edge n p c" and ck: "c=k" and kd: "edge n k d"
    have pi: "p=i" using edge_unique[OF _ ik] e ck by simp
    have dk: "k < d" and dn: "d < n" by (rule edge_lt[OF kd], rule edge_bound[OF kd])
    have "val_at xs l d \<le> val_at xs l k" using old[of k d] ri kd a by simp
    thus "val_at ?ys l d \<le> val_at ?ys l p" using pi a dk dn by (simp add: at)
  qed
qed

lemma index_nat:
  assumes "unat (lo::u64) + n < 2^64" "unat (i::u64) < n"
  shows "unat (lo+i) = unat lo + unat i"
  by (rule plus_nat) (use assms in arith)

lemma child_ok:
  assumes len: "unat lo + unat n \<le> length xs" and rep: "unat lo + unat n < 2^64"
    and c: "unat c = i+i+1" "unat c < unat n"
  shows "child_spec xs lo n c \<le> SPEC (\<lambda>(ys,k). ys=xs \<and> best xs (unat lo) (unat n) i (unat k))"
proof -
  have s: "unat (c+1) = Suc (unat c)" by (rule next_nat[OF c(2)])
  show ?thesis unfolding child_spec_def
  proof (rule if_le)
    assume g: "c+1 < n"
    have d: "unat (c+1) < unat n" using g by (simp add: word_less_nat_alt)
    have a: "unat (lo+c) = unat lo + unat c" and b: "unat (lo+(c+1)) = unat lo + unat (c+1)"
      by (rule index_nat[OF rep c(2)], rule index_nat[OF rep d])
    have x: "unat (lo+c) < length xs" and y: "unat (lo+(c+1)) < length xs"
      using a b c d len by arith+
    show "aget xs (lo+c) >>= (\<lambda>a. aget xs (lo+(c+1)) >>= (\<lambda>b.
       if a < b then RETURN (xs,c+1) else RETURN (xs,c))) \<le> SPEC (\<lambda>(ys,k). ys=xs \<and> best xs (unat lo) (unat n) i (unat k))"
      unfolding get_bind[OF x] get_bind[OF y] a b s
      using d s c by (auto simp: best_def edge_def split: if_splits)
  next
    assume "\<not> c+1 < n"
    thus "RETURN (xs,c) \<le> SPEC (\<lambda>(ys,k). ys=xs \<and> best xs (unat lo) (unat n) i (unat k))"
      using s c by (auto simp: word_less_nat_alt best_def edge_def)
  qed
qed

lemma sift_ok:
  assumes len: "unat lo + unat n \<le> length xs" and rep: "unat lo + unat n < 2^64"
    and init: "heap xs (unat lo) (Suc (unat r)) (unat n)" and rn: "unat r \<le> unat n"
  shows "sift_spec xs lo n r \<le> SPEC (\<lambda>ys. frame xs (unat lo) (unat lo+unat n) ys \<and>
    heap ys (unat lo) (unat r) (unat n))"
  unfolding sift_spec_def
  apply (rule bind_le[where P="\<lambda>(ys,i). frame xs (unat lo) (unat lo+unat n) ys \<and>
    heap ys (unat lo) (unat r) (unat n)"])
   apply (rule loop_rule[where I="\<lambda>(ys,i). frame xs (unat lo) (unat lo+unat n) ys \<and>
      unat r \<le> unat i \<and> hole ys (unat lo) (unat r) (unat n) (unat i)"
      and m="\<lambda>(ys,i). unat n - unat i"])
     apply (simp add: hole_start[OF init])
    apply (simp only: split_paired_all split_conv)
    subgoal for ys i
    proof -
      let ?l = "unat lo" and ?n = "unat n" and ?i = "unat i" and ?r = "unat r"
      assume inv: "frame xs ?l (?l+?n) ys \<and> ?r \<le> ?i \<and> hole ys ?l ?r ?n ?i" and g: "i < n div 2"
      have f: "frame xs ?l (?l+?n) ys" and ri: "?r \<le> ?i" and h: "hole ys ?l ?r ?n ?i"
        using inv by auto
      have l: "?l+?n \<le> length ys" using len frame_len[OF f] by simp
      have b: "?i+?i+1 < ?n" using g by (simp add: word_less_nat_alt unat_div; presburger)
      have a: "?i < ?n" using b by arith
      have d: "unat (i+i) = ?i+?i" by (rule plus_nat) (use b rep in arith)
      have c: "unat (i+i+1) = ?i+?i+1" by (subst inc_nat) (use d b rep in \<open>simp; arith\<close>)+
      have cb: "unat (i+i+1) < ?n" using b c by simp
      show ?thesis
        apply (rule bind_le[OF child_ok[OF l rep c cb]])
        apply (simp only: split_paired_all split_conv)
        subgoal for zs k
        proof -
          assume z: "zs=ys \<and> best ys ?l ?n ?i (unat k)"
          have best: "best ys ?l ?n ?i (unat k)" and e: "edge ?n ?i (unat k)"
            using z by (auto simp: best_def)
          have ik: "?i < unat k" and kn: "unat k < ?n" by (rule edge_lt[OF e], rule edge_bound[OF e])
          have x: "unat (lo+i) = ?l+?i" and y: "unat (lo+k) = ?l+unat k"
            by (rule index_nat[OF rep a], rule index_nat[OF rep kn])
          have xi: "unat (lo+i) < length ys" and yi: "unat (lo+k) < length ys"
            using x y l a kn by arith+
          have sw: "frame xs ?l (?l+?n) (exchange ys (?l+?i) (?l+unat k))"
            by (rule frame_trans[OF f], rule frame_swap) (use a kn l in simp_all)
          show ?thesis
            unfolding z[THEN conjunct1] get_bind[OF xi] get_bind[OF yi] swap_spec_eq[OF xi yi] x y
            using hole_move[OF h best ri _ l] hole_stop[OF h best] sw ik kn ri a f rn
            by (auto simp: heap_done split: if_splits; arith)
        qed
        done
    qed
   apply (auto simp: word_less_nat_alt unat_div intro: hole_done split: prod.splits)[1]
  by (auto split: prod.splits)

lemma segment_set:
  assumes "h \<le> length xs" "x \<in> set (segment xs l h)"
  obtains i where "l \<le> i" "i < h" "x = xs ! i"
proof -
  obtain k where "k < length (segment xs l h)" "x = segment xs l h ! k"
    using assms(2) by (auto simp: in_set_conv_nth)
  thus thesis using that[of "l+k"] by (auto simp: segment_def)
qed
lemma in_segment: "l \<le> i \<Longrightarrow> i < h \<Longrightarrow> h \<le> length xs \<Longrightarrow> xs ! i \<in> set (segment xs l h)"
  unfolding in_set_conv_nth by (rule exI[of _ "i-l"]) (auto simp: segment_def)

lemma frame_segment:
  assumes f: "frame xs l h ys" and lh: "l \<le> h" "h \<le> length xs"
  shows "mset_eq (segment ys l h) (segment xs l h)"
proof -
  have len: "length ys = length xs" and m: "mset_eq ys xs"
    and out: "\<And>k. k < l \<or> h \<le> k \<Longrightarrow> ys ! k = xs ! k" using f by (auto simp: frame_def)
  have a: "take l ys = take l xs" and b: "drop h ys = drop h xs"
    by (intro nth_equalityI; auto simp: len out)+
  have split: "count_list zs x = count_list (take l zs) x + count_list (segment zs l h) x +
      count_list (drop h zs) x" for zs x
  proof -
    have "take l zs @ segment zs l h @ drop h zs = zs"
      using lh by (simp add: segment_def drop_take[symmetric] flip: append_assoc; metis append_take_drop_id min.absorb1 take_take)
    thus ?thesis by (metis count_list_append add.assoc)
  qed
  show ?thesis unfolding mset_eq_def
  proof
    fix x
    show "count_list (segment ys l h) x = count_list (segment xs l h) x"
      using split[of ys x] split[of xs x] m[unfolded mset_eq_def, THEN spec, of x] unfolding a b by arith
  qed
qed

lemma same_set: "mset_eq xs ys \<Longrightarrow> set xs = set ys"
  unfolding mset_eq_def by (metis count_list_0_iff set_eq_iff)
lemma frame_member:
  assumes f: "frame xs l h ys" and h: "h \<le> length xs" and i: "l \<le> i" "i < h"
  obtains j where "l \<le> j" "j < h" "ys ! i = xs ! j"
proof -
  have "ys ! i \<in> set (segment ys l h)" by (rule in_segment[OF i]) (simp add: frame_len[OF f] h)
  thus thesis using same_set[OF frame_segment[OF f _ h]] i
    by (intro segment_set[OF h _ that]) auto
qed

lemma heap_max:
  assumes h: "heap xs l 0 n" and i: "i < n"
  shows "val_at xs l i \<le> xs ! l"
  using i
proof (induct i rule: less_induct)
  case (less i)
  show ?case
  proof (cases "i=0")
    case True thus ?thesis by simp
  next
    case False
    have e: "edge n ((i-1) div 2) i" using False less.prems unfolding edge_def by presburger
    show ?thesis by (rule order_trans[OF _ less.hyps[OF edge_lt[OF e]]])
      (use h e less.prems edge_lt[OF e] in \<open>auto simp: heap_def\<close>)
  qed
qed

definition suffix_order where
  "suffix_order xs l t h \<longleftrightarrow> (\<forall>i j. l \<le> i \<longrightarrow> i < j \<longrightarrow> t \<le> j \<longrightarrow> j < h \<longrightarrow> (xs!i::u64) \<le> xs!j)"

lemma suffix_keep:
  assumes s: "suffix_order xs l t h" and f: "frame xs l t ys" and t: "t \<le> length xs"
  shows "suffix_order ys l t h"
  unfolding suffix_order_def
proof (intro allI impI)
  fix i j assume a: "l \<le> i" "i < j" "t \<le> j" "j < h"
  have o: "\<And>k. t \<le> k \<Longrightarrow> ys ! k = xs ! k" using f by (simp add: frame_def)
  show "ys!i \<le> ys!j"
  proof (cases "i<t")
    case True
    obtain k where k: "l \<le> k" "k < t" "ys ! i = xs ! k" by (rule frame_member[OF f t a(1) True])
    thus ?thesis using s a by (auto simp: suffix_order_def o)
  next
    case False thus ?thesis using a s by (auto simp: suffix_order_def o)
  qed
qed

lemma pop_heap:
  assumes h: "heap xs l 0 (Suc j)" and s: "suffix_order xs l (l+Suc j) hi"
    and len: "l+Suc j \<le> length xs"
  shows "heap (exchange xs l (l+j)) l 1 j \<and> suffix_order (exchange xs l (l+j)) l (l+j) hi"
proof -
  let ?ys = "exchange xs l (l+j)"
  have f: "frame xs l (l+Suc j) ?ys" by (rule frame_swap) (use len in simp_all)
  have old: "suffix_order ?ys l (l+Suc j) hi" by (rule suffix_keep[OF s f len])
  have same: "\<And>k. 1 \<le> k \<Longrightarrow> k < j \<Longrightarrow> val_at ?ys l k = val_at xs l k"
    using len by (simp add: exchange_nth)
  show ?thesis
  proof (intro conjI)
    show "heap ?ys l 1 j"
    proof (unfold heap_def, intro allI impI)
      fix p c assume p: "1 \<le> p" and e: "edge j p c"
      have pc: "p < c" and cj: "c < j" by (rule edge_lt[OF e], rule edge_bound[OF e])
      have "edge (Suc j) p c" using e by (auto simp: edge_def)
      thus "val_at ?ys l c \<le> val_at ?ys l p" using h p pc cj by (auto simp: same heap_def)
    qed
    show "suffix_order ?ys l (l+j) hi"
    proof (unfold suffix_order_def, intro allI impI)
      fix a b assume ab: "l \<le> a" "a < b" "l+j \<le> b" "b < hi"
      show "?ys ! a \<le> ?ys ! b"
      proof (cases "b=l+j")
        case False thus ?thesis using ab old by (auto simp: suffix_order_def)
      next
        case True
        have "xs ! a \<le> xs ! l" using heap_max[OF h, of "a-l"] ab True by simp
        thus ?thesis using heap_max[OF h, of j] ab len True by (auto simp: exchange_nth)
      qed
    qed
  qed
qed

lemma build_ok:
  assumes len: "unat lo+unat n \<le> length xs" and rep: "unat lo+unat n < 2^64"
  shows "WHILET (\<lambda>(ys,i). 0 < i)
      (\<lambda>(ys,i). sift_spec ys lo n (i-1) >>= (\<lambda>zs. RETURN (zs,i-1)))
      (xs,n div 2) \<le> SPEC (\<lambda>(ys,i). frame xs (unat lo) (unat lo+unat n) ys \<and>
        heap ys (unat lo) 0 (unat n))"
  apply (rule loop_rule[where I="\<lambda>(ys,i). frame xs (unat lo) (unat lo+unat n) ys \<and>
      unat i \<le> unat n \<and> heap ys (unat lo) (unat i) (unat n)" and m="\<lambda>(ys,i). unat i"])
    apply (simp add: unat_div heap_def edge_def; presburger)
   apply (simp only: split_paired_all split_conv)
   subgoal for ys i
   proof -
     assume inv: "frame xs (unat lo) (unat lo+unat n) ys \<and> unat i \<le> unat n \<and>
       heap ys (unat lo) (unat i) (unat n)" and g: "0 < i"
     have a: "0 < unat i" using g by (simp add: word_less_nat_alt)
     have d: "Suc (unat (i-1)) = unat i" using a by (simp add: dec_nat)
     have f: "frame xs (unat lo) (unat lo+unat n) ys"
       and l: "unat lo+unat n \<le> length ys"
       and h: "heap ys (unat lo) (Suc (unat (i-1))) (unat n)" and b: "unat (i-1) \<le> unat n"
       using inv d len by (auto simp: frame_def)
     show ?thesis by (rule bind_le[OF sift_ok[OF l rep h b]])
       (use b d in \<open>auto intro: frame_trans[OF f]\<close>)
   qed
  by (auto simp: word_less_nat_alt split: prod.splits)

lemma drain_ok:
  assumes len: "unat lo+unat n \<le> length xs" and rep: "unat lo+unat n < 2^64"
    and f: "frame xs (unat lo) (unat lo+unat n) ys" and h: "heap ys (unat lo) 0 (unat n)"
  shows "WHILET (\<lambda>(zs,j). 1 < j)
      (\<lambda>(zs,j). swap_spec zs lo (lo+(j-1)) >>= (\<lambda>a.
        sift_spec a lo (j-1) 0 >>= (\<lambda>b. RETURN (b,j-1))))
      (ys,n) \<le> SPEC (\<lambda>(zs,j). sorts xs (unat lo) (unat lo+unat n) zs)"
  apply (rule loop_rule[where I="\<lambda>(zs,j). frame xs (unat lo) (unat lo+unat n) zs \<and>
     unat j \<le> unat n \<and> heap zs (unat lo) 0 (unat j) \<and>
     suffix_order zs (unat lo) (unat lo+unat j) (unat lo+unat n)" and m="\<lambda>(zs,j). unat j"])
    apply (simp add: f h suffix_order_def)
   apply (simp only: split_paired_all split_conv)
   subgoal for zs j
   proof -
     let ?l = "unat lo" and ?n = "unat n" and ?j = "unat j" and ?k = "unat (j-1)"
     assume inv: "frame xs ?l (?l+?n) zs \<and> ?j \<le> ?n \<and> heap zs ?l 0 ?j \<and>
       suffix_order zs ?l (?l+?j) (?l+?n)" and g: "1 < j"
     have a: "1 < ?j" using g by (simp add: word_less_nat_alt)
     have d: "Suc ?k = ?j" using a by (subst dec_nat) auto
     have b: "?k < ?n" and z: "frame xs ?l (?l+?n) zs"
       and l: "?l+?n \<le> length zs" and e: "heap zs ?l 0 (Suc ?k)"
       and s: "suffix_order zs ?l (?l+Suc ?k) (?l+?n)"
       using inv d len by (auto simp: frame_def)
     have p: "unat (lo+(j-1)) = ?l+?k" by (rule index_nat[OF rep b])
     have x: "?l < length zs" and y: "unat (lo+(j-1)) < length zs" using p l b by arith+
     let ?ws = "exchange zs ?l (?l+?k)"
     have pop: "heap ?ws ?l 1 ?k \<and> suffix_order ?ws ?l (?l+?k) (?l+?n)"
       by (rule pop_heap[OF e s]) (use b l in arith)
     have sw: "frame xs ?l (?l+?n) ?ws"
       by (rule frame_trans[OF z], rule frame_swap) (use l b in arith)+
     have r: "?l+?k < 2^64" and w: "?l+?k \<le> length ?ws" using b rep l by simp_all
     have base: "heap ?ws ?l (Suc (unat (0::u64))) ?k" "unat (0::u64) \<le> ?k" using pop by simp_all
     have tr: "\<And>v. frame ?ws ?l (?l+?k) v \<Longrightarrow> frame xs ?l (?l+?n) v"
       by (rule frame_trans[OF sw], erule frame_widen) (use b in auto)
     show ?thesis unfolding swap_spec_eq[OF x y] p return_bind
       by (rule bind_le[OF sift_ok[OF w r base]])
          (use d b suffix_keep[OF pop[THEN conjunct2] _ w] in \<open>auto simp: tr\<close>)
   qed
  apply (simp only: split_paired_all split_conv)
  using len by (auto simp: sorts_def word_less_nat_alt frame_def intro!: segment_mono;
    unfold mono_on_range_def suffix_order_def; intro allI impI; drule_tac x=i in spec;
    drule_tac x=j in spec; simp)

lemma heapsort_ok:
  assumes lh: "unat lo \<le> unat hi" and h: "unat hi \<le> length xs"
  shows "heap_spec xs lo hi \<le> SPEC (sorts xs (unat lo) (unat hi))"
proof -
  have d: "unat lo + unat (hi-lo) = unat hi" by (simp add: sub_nat[OF lh] lh)
  have l: "unat lo + unat (hi-lo) \<le> length xs" and r: "unat lo + unat (hi-lo) < 2^64"
    using d h word_bound[of hi] by simp_all
  show ?thesis unfolding heap_spec_def Let_def
    apply (rule bind_le[OF build_ok[OF l r]])
    apply (simp only: split_paired_all split_conv)
    subgoal for ys i
      apply (rule bind_le[OF drain_ok[OF l r]])
      by (auto simp: d split: prod.splits)
    done
qed

theorem heapsort_slice_correct:
  "unat lo \<le> unat hi \<Longrightarrow> unat hi \<le> length (slice_data s) \<Longrightarrow>
    sorts (slice_data s) (unat lo) (unat hi) (slice_data (heapsort_slice s lo hi))"
  using refinesD[OF heapsort_slice_refine[of s lo hi] heapsort_ok] by (simp add: slice_list_def)

section \<open>Median of three and Hoare partition\<close>

definition median :: "u64 \<Rightarrow> u64 \<Rightarrow> u64 \<Rightarrow> u64" where
  "median a b c = (if a < b then if b < c then b else if a < c then c else a
    else if a < c then a else if b < c then c else b)"
definition median_spec :: "u64 \<Rightarrow> u64 \<Rightarrow> u64 \<Rightarrow> u64 nres" where
  "median_spec a b c = (if a < b then if b < c then RETURN b else if a < c then RETURN c else RETURN a
    else if a < c then RETURN a else if b < c then RETURN c else RETURN b)"
lnlref_definition median3_pivot (a :: u64 ^k, b :: u64 ^k, c :: u64 ^k) is median_spec

definition scan_spec :: "u64 list \<Rightarrow> u64 \<Rightarrow> u64 \<Rightarrow> u64 \<Rightarrow> (u64 list \<times> u64) nres" where
  "scan_spec xs lo hi v =
    WHILET (\<lambda>(ys,i,j). i < j)
      (\<lambda>(ys,i,j). aget ys i >>= (\<lambda>a.
        if a < v then RETURN (ys,i+1,j) else aget ys (j-1) >>= (\<lambda>b.
        if v < b then RETURN (ys,i,j-1) else
        if i = j-1 then (if i=lo then RETURN (ys,i+1,j) else RETURN (ys,i,j-1))
        else swap_spec ys i (j-1) >>= (\<lambda>zs. RETURN (zs,i+1,j-1)))))
      (xs,lo,hi) >>= (\<lambda>(ys,i,j). RETURN (ys,i))"
lnlref_definition scan_slice (s :: mut_u64_slice ^d, lo :: u64 ^k, hi :: u64 ^k, v :: u64 ^k) is scan_spec

definition partition_spec :: "u64 list \<Rightarrow> u64 \<Rightarrow> u64 \<Rightarrow> (u64 list \<times> u64) nres" where
  "partition_spec xs lo hi = aget xs lo >>= (\<lambda>a. aget xs (lo+(hi-lo) div 2) >>= (\<lambda>b.
    aget xs (hi-1) >>= (\<lambda>c. median_spec a b c >>= (\<lambda>v. scan_spec xs lo hi v))))"
lnlref_definition hoare_partition_slice (s :: mut_u64_slice ^d, lo :: u64 ^k, hi :: u64 ^k) is partition_spec

definition pivot where "pivot xs l h = median (xs!l) (xs!(l+(h-l) div 2)) (xs!(h-1))"
definition split_ok where
  "split_ok xs l h ys p \<longleftrightarrow> frame xs l h ys \<and> l < p \<and> p < h \<and>
    (\<forall>k. l \<le> k \<and> k < p \<longrightarrow> ys!k \<le> pivot xs l h) \<and>
    (\<forall>k. p \<le> k \<and> k < h \<longrightarrow> pivot xs l h \<le> ys!k)"
definition scanning where
  "scanning xs l h v ys i j \<longleftrightarrow> frame xs l h ys \<and> l \<le> i \<and> i \<le> j \<and> j \<le> h \<and>
    (\<forall>k. l \<le> k \<and> k < i \<longrightarrow> ys!k \<le> v) \<and> (\<forall>k. j \<le> k \<and> k < h \<longrightarrow> v \<le> ys!k) \<and>
    (i=l \<longrightarrow> (\<exists>k. i \<le> k \<and> k < j \<and> ys!k \<le> v)) \<and>
    (j=h \<longrightarrow> (\<exists>k. i \<le> k \<and> k < j \<and> v \<le> ys!k))"

lemma scan_begin: "l+2 \<le> h \<Longrightarrow> scanning xs l h (pivot xs l h) xs l h"
proof -
  assume a: "l+2 \<le> h"
  have "l \<le> l+(h-l) div 2" "l+(h-l) div 2 < h" "l \<le> h-1" "h-1 < h"
    using a by presburger+
  moreover have "pivot xs l h = xs!l \<or> pivot xs l h = xs!(l+(h-l) div 2) \<or> pivot xs l h = xs!(h-1)"
    by (auto simp: pivot_def median_def)
  moreover have "l < h" using a by arith
  ultimately have k: "\<exists>k. l \<le> k \<and> k < h \<and> xs!k = pivot xs l h"
    apply (elim disjE)
      apply (rule exI[of _ l], simp)
     apply (rule exI[of _ "l+(h-l) div 2"], simp)
    by (rule exI[of _ "h-1"], simp)
  then obtain k where k: "l \<le> k" "k < h" "xs!k = pivot xs l h" by auto
  show ?thesis using a k by (auto simp: scanning_def intro!: exI[of _ k])
qed

lemma scan_left:
  assumes s: "scanning xs l h v ys i j" and g: "i < j" and a: "ys!i \<le> v"
    and b: "ys!i < v \<or> j < h"
  shows "scanning xs l h v ys (Suc i) j"
proof -
  have r: "\<exists>k. Suc i \<le> k \<and> k < j \<and> v \<le> ys!k" if "j=h"
  proof -
    obtain k where k: "i \<le> k" "k < j" "v \<le> ys!k" using s \<open>j=h\<close> unfolding scanning_def by auto
    have "i \<noteq> k" using b that k by auto
    thus ?thesis using k by (intro exI[of _ k]) auto
  qed
  show ?thesis using s a g r by (auto simp: scanning_def less_Suc_eq)
qed

lemma scan_right:
  assumes s: "scanning xs l h v ys i j" and g: "i < j" and a: "v \<le> ys!(j-1)"
    and b: "v < ys!(j-1) \<or> l < i"
  shows "scanning xs l h v ys i (j-1)"
proof -
  have r: "\<exists>k. i \<le> k \<and> k < j-1 \<and> ys!k \<le> v" if "i=l"
  proof -
    obtain k where k: "i \<le> k" "k < j" "ys!k \<le> v" using s \<open>i=l\<close> unfolding scanning_def by auto
    have "j-1 \<noteq> k" using b that k by auto
    thus ?thesis using k by (intro exI[of _ k]) auto
  qed
  have "\<And>k. j-1 \<le> k \<Longrightarrow> k=j-1 \<or> j \<le> k" by arith
  thus ?thesis using s a g r by (auto simp: scanning_def; blast)
qed

lemma scan_swap:
  assumes s: "scanning xs l h v ys i j" and g: "Suc i < j" and len: "h \<le> length xs"
    and a: "v \<le> ys!i" and b: "ys!(j-1) \<le> v"
  shows "scanning xs l h v (exchange ys i (j-1)) (Suc i) (j-1)"
proof -
  have f: "frame xs l h ys" and li: "l \<le> i" and jh: "j \<le> h"
    and left: "\<And>k. l \<le> k \<Longrightarrow> k < i \<Longrightarrow> ys!k \<le> v" and right: "\<And>k. j \<le> k \<Longrightarrow> k < h \<Longrightarrow> v \<le> ys!k"
    using s unfolding scanning_def by blast+
  have y: "h \<le> length ys" using len frame_len[OF f] by simp
  have t: "frame xs l h (exchange ys i (j-1))"
    by (rule frame_trans[OF f], rule frame_swap) (use li g jh y in arith)+
  have r: "\<And>k. j-1 \<le> k \<Longrightarrow> k \<noteq> j-1 \<Longrightarrow> j \<le> k" by arith
  show ?thesis using t li g jh y a b by (auto simp: scanning_def exchange_nth less_Suc_eq
    intro: left right r split: if_splits; arith)
qed

lemma scan_end: "scanning xs l h (pivot xs l h) ys i j \<Longrightarrow> j \<le> i \<Longrightarrow> split_ok xs l h ys i"
  by (auto simp: scanning_def split_ok_def; fastforce)

lemma scan_ok:
  assumes len: "unat hi \<le> length xs" and size: "unat lo+2 \<le> unat hi"
  shows "scan_spec xs lo hi (pivot xs (unat lo) (unat hi)) \<le>
    SPEC (\<lambda>(ys,p). split_ok xs (unat lo) (unat hi) ys (unat p))"
  unfolding scan_spec_def
  apply (rule bind_le[where P="\<lambda>(ys,i,j). split_ok xs (unat lo) (unat hi) ys (unat i)"])
   apply (rule loop_rule[where I="\<lambda>(ys,i,j). scanning xs (unat lo) (unat hi)
      (pivot xs (unat lo) (unat hi)) ys (unat i) (unat j)" and m="\<lambda>(ys,i,j). unat j - unat i"])
     apply (simp add: scan_begin[OF size])
    apply (simp only: split_paired_all split_conv)
    subgoal for ys i j
    proof -
      let ?l = "unat lo" and ?h = "unat hi" and ?i = "unat i" and ?j = "unat j"
      let ?v = "pivot xs ?l ?h"
      assume s: "scanning xs ?l ?h ?v ys ?i ?j" and g: "i < j"
      have a: "?i < ?j" using g by (simp add: word_less_nat_alt)
      have li: "?l \<le> ?i" and jh: "?j \<le> ?h" and y: "length ys = length xs"
        using s by (auto simp: scanning_def frame_def)
      have inc: "unat (i+1) = Suc ?i" by (rule next_nat[OF a])
      have d: "unat (j-1) = ?j-1" by (rule dec_nat) (use a in arith)
      have x: "?i < length ys" and z: "unat (j-1) < length ys" using a jh d len y by arith+
      have eq: "(i=j-1) = (?i=?j-1)" "(i=lo) = (?i=?l)" by (simp_all only: word_eq_iff_unsigned[where 'a=nat] d)
      show ?thesis
        unfolding get_bind[OF x] get_bind[OF z] swap_spec_eq[OF x z] return_bind eq inc d
        apply (rule if_le)
         apply (simp (no_asm_use) only: RETURN_le_SPEC split_conv inc d)
         apply (rule conjI, rule scan_left[OF s a], simp, simp, use a in arith)
        apply (rule if_le)
         apply (simp (no_asm_use) only: RETURN_le_SPEC split_conv inc d)
         apply (rule conjI, rule scan_right[OF s a], simp, simp, use a in arith)
        apply (rule if_le)
         apply (rule if_le)
          apply (simp (no_asm_use) only: RETURN_le_SPEC split_conv inc d)
          apply (rule conjI, rule scan_left[OF s a], simp, use a size in arith, use a in arith)
         apply (simp (no_asm_use) only: RETURN_le_SPEC split_conv inc d)
         apply (rule conjI, rule scan_right[OF s a], simp, use li in arith, use a in arith)
        apply (simp (no_asm_use) only: RETURN_le_SPEC split_conv inc d)
        apply (rule conjI, rule scan_swap[OF s _ len], use a in arith, simp, simp, use a in arith)
        done
    qed
   apply (auto simp: word_less_nat_alt intro: scan_end split: prod.splits)[1]
  by (auto split: prod.splits)

lemma partition_ok:
  assumes len: "unat hi \<le> length xs" and size: "unat lo+2 \<le> unat hi"
  shows "partition_spec xs lo hi \<le> SPEC (\<lambda>(ys,p). split_ok xs (unat lo) (unat hi) ys (unat p))"
proof -
  have a: "unat lo < unat hi" using size by arith
  have b: "unat ((hi-lo) div 2) = (unat hi - unat lo) div 2"
    by (simp add: unat_div sub_nat[OF less_imp_le[OF a]])
  have c: "unat lo + unat ((hi-lo) div 2) < unat hi" using a b by presburger
  have d: "unat (lo+(hi-lo) div 2) = unat lo + unat ((hi-lo) div 2)"
    by (rule plus_nat) (use c word_bound[of hi] in arith)
  have e: "unat (hi-1) = unat hi-1" by (rule dec_nat) (use a in arith)
  have x: "unat lo < length xs" and y: "unat (lo+(hi-lo) div 2) < length xs"
    and z: "unat (hi-1) < length xs" using a c d e len by arith+
  have m: "\<And>a b c. median_spec a b c = RETURN (median a b c)"
    by (simp add: median_spec_def median_def)
  show ?thesis unfolding partition_spec_def get_bind[OF x] get_bind[OF y] get_bind[OF z]
    d b e m return_bind by (rule scan_ok[OF len size, unfolded pivot_def])
qed

theorem hoare_partition_slice_correct:
  assumes "unat hi \<le> length (slice_data s)" "unat lo+2 \<le> unat hi"
    "hoare_partition_slice s lo hi = (t,p)"
  shows "split_ok (slice_data s) (unat lo) (unat hi) (slice_data t) (unat p)"
  using refinesD[OF hoare_partition_slice_refine[of s lo hi] partition_ok]
    assms by (simp add: slice_list_def)

section \<open>Sequential introsort\<close>

lemma segment_cong:
  assumes "\<And>k. l \<le> k \<Longrightarrow> k < h \<Longrightarrow> ys!k = xs!k" "length ys = length xs"
  shows "segment ys l h = segment xs l h"
  by (rule nth_equalityI) (auto simp: segment_def assms)

lemma split_order:
  assumes sp: "split_ok xs l h ts p" and len: "h \<le> length xs"
    and a: "x \<in> set (segment ts l p)" and b: "y \<in> set (segment ts p h)"
  shows "x \<le> y"
proof -
  have "p \<le> length ts" "h \<le> length ts" using sp len by (auto simp: split_ok_def frame_def)
  obtain i where i: "l \<le> i" "i < p" "x = ts ! i" by (rule segment_set[OF \<open>p \<le> length ts\<close> a])
  obtain j where j: "p \<le> j" "j < h" "y = ts ! j" by (rule segment_set[OF \<open>h \<le> length ts\<close> b])
  show ?thesis by (rule order_trans[of _ "pivot xs l h"]) (use i j sp in \<open>auto simp: split_ok_def\<close>)
qed

lemma sorted_join:
  assumes sp: "split_ok xs l h ts p" and len: "h \<le> length xs"
    and a: "sorted as" "set as = set (segment ts l p)"
    and b: "sorted bs" "set bs = set (segment ts p h)"
  shows "sorted (as @ bs)"
  using a b by (auto simp: sorted_append intro: split_order[OF sp len])

lemma combine_lr:
  assumes sp: "split_ok xs l h ts p" and len: "h \<le> length xs"
    and a: "sorts ts l p as" and b: "sorts as p h zs"
  shows "sorts xs l h zs"
proof -
  have fa: "frame ts l p as" and fb: "frame as p h zs"
    and lp: "l \<le> p" and ph: "p \<le> h" using a b sp by (auto simp: sorts_def split_ok_def)
  have e: "segment zs l p = segment as l p" by (rule segment_cong) (use fb in \<open>auto simp: frame_def\<close>)
  have t: "frame ts l h zs" by (rule frame_trans[OF frame_widen[OF fa] frame_widen[OF fb]])
    (use lp ph in simp_all)
  have s: "segment as p h = segment ts p h" by (rule segment_cong) (use fa in \<open>auto simp: frame_def\<close>)
  have z: "segment zs l h = segment zs l p @ segment zs p h"
    unfolding segment_def using lp ph
    by (subst append_take_drop_id[symmetric, of "take (h-l) (drop l zs)" "p-l"])
       (simp add: drop_take min_def)
  have u: "frame xs l h ts" using sp by (simp add: split_ok_def)
  have pl: "p \<le> length ts" and hl: "h \<le> length as" using ph len frame_len[OF u] frame_len[OF fa] by simp_all
  show ?thesis unfolding sorts_def z e
    by (intro conjI frame_trans[OF u t] sorted_join[OF sp len])
      (use a b same_set[OF frame_segment[OF fa lp pl]] same_set[OF frame_segment[OF fb ph hl]]
        in \<open>auto simp: sorts_def s\<close>)
qed

lemma combine_rl:
  assumes sp: "split_ok xs l h ts p" and len: "h \<le> length xs"
    and a: "sorts ts p h as" and b: "sorts as l p zs"
  shows "sorts xs l h zs"
proof -
  have fa: "frame ts p h as" and fb: "frame as l p zs"
    and lp: "l \<le> p" and ph: "p \<le> h" using a b sp by (auto simp: sorts_def split_ok_def)
  have e: "segment zs p h = segment as p h" by (rule segment_cong) (use fb in \<open>auto simp: frame_def\<close>)
  have t: "frame ts l h zs" by (rule frame_trans[OF frame_widen[OF fa] frame_widen[OF fb]])
    (use lp ph in simp_all)
  have s: "segment as l p = segment ts l p" by (rule segment_cong) (use fa in \<open>auto simp: frame_def\<close>)
  have z: "segment zs l h = segment zs l p @ segment zs p h"
    unfolding segment_def using lp ph
    by (subst append_take_drop_id[symmetric, of "take (h-l) (drop l zs)" "p-l"])
       (simp add: drop_take min_def)
  have u: "frame xs l h ts" using sp by (simp add: split_ok_def)
  have pl: "p \<le> length as" and hl: "h \<le> length ts" using ph len frame_len[OF u] frame_len[OF fa] by simp_all
  show ?thesis unfolding sorts_def z e
    by (intro conjI frame_trans[OF u t] sorted_join[OF sp len])
      (use a b same_set[OF frame_segment[OF fa ph hl]] same_set[OF frame_segment[OF fb lp pl]]
        in \<open>auto simp: sorts_def s\<close>)
qed

definition introsort_max_depth :: "u64 \<Rightarrow> u64" where
  "introsort_max_depth n = (if u64_eq n 0 then 0 else u64_mul 2 (u64_sub 63 (clz64 n)))"

lemma depth_less: "\<not> u64_eq d 0 \<Longrightarrow> unat (u64_sub d 1) < unat d"
  unfolding u64_eq_def u64_sub_def
proof -
  assume "d \<noteq> 0"
  hence "0 < unat d" by (simp add: word_eq_iff_unsigned[where 'a=nat])
  thus "unat (d-1) < unat d" by (simp add: dec_nat)
qed

function introsort_seq_slice :: "mut_u64_slice \<Rightarrow> u64 \<Rightarrow> u64 \<Rightarrow> u64 \<Rightarrow> mut_u64_slice" where
  "introsort_seq_slice s lo hi d =
   (if u64_le (u64_sub hi lo) 16 then insertion_sort_slice s lo hi
    else if u64_eq d 0 then heapsort_slice s lo hi
    else case hoare_partition_slice s lo hi of (t,p) \<Rightarrow>
      let k = u64_sub d 1 in
      if u64_lt (u64_sub p lo) (u64_sub hi p)
      then introsort_seq_slice (introsort_seq_slice t lo p k) p hi k
      else introsort_seq_slice (introsort_seq_slice t p hi k) lo p k)"
  by pat_completeness auto
termination by (relation "measure (\<lambda>(s,l,h,d). unat d)") (auto simp: depth_less)
declare introsort_seq_slice.simps[simp del]

lemma sorts_length: "sorts xs l h ys \<Longrightarrow> length ys = length xs"
  by (simp add: sorts_def frame_def)

lemma seq_range:
  assumes "unat lo \<le> unat hi" "unat hi \<le> length (slice_data s)"
  shows "sorts (slice_data s) (unat lo) (unat hi) (slice_data (introsort_seq_slice s lo hi d))"
  using assms
proof (induct d arbitrary: s lo hi rule: measure_induct_rule[where f=unat])
  case (less d)
  let ?l = "unat lo" and ?h = "unat hi" and ?k = "u64_sub d 1"
  show ?case
  proof (cases "u64_le (u64_sub hi lo) 16 \<or> u64_eq d 0")
    case True
    then show ?thesis by (subst introsort_seq_slice.simps)
      (use less.prems in \<open>auto intro: insertion_sort_slice_correct heapsort_slice_correct\<close>)
  next
    case False
    have sz: "?l+2 \<le> ?h" using False less.prems
      by (simp add: u64_le_def u64_sub_def word_le_nat_alt sub_nat; arith)
    have dk: "unat ?k < unat d" by (rule depth_less) (use False in simp)
    obtain t p where eq: "hoare_partition_slice s lo hi = (t,p)" by (cases "hoare_partition_slice s lo hi")
    have sp: "split_ok (slice_data s) ?l ?h (slice_data t) (unat p)"
      by (rule hoare_partition_slice_correct[OF less.prems(2) sz eq])
    have lp: "?l \<le> unat p" and ph: "unat p \<le> ?h" and ht: "?h \<le> length (slice_data t)"
      using sp less.prems by (auto simp: split_ok_def frame_def)
    have pt: "unat p \<le> length (slice_data t)" using ph ht by simp
    note left = less.hyps[OF dk lp pt] and right = less.hyps[OF dk ph ht]
    have lr: "sorts (slice_data s) ?l ?h
      (slice_data (introsort_seq_slice (introsort_seq_slice t lo p ?k) p hi ?k))"
      by (rule combine_lr[OF sp less.prems(2) left], rule less.hyps[OF dk ph])
         (simp add: sorts_length[OF left] ht)
    have rl: "sorts (slice_data s) ?l ?h
      (slice_data (introsort_seq_slice (introsort_seq_slice t p hi ?k) lo p ?k))"
      by (rule combine_rl[OF sp less.prems(2) right], rule less.hyps[OF dk lp])
         (simp add: sorts_length[OF right] pt)
    show ?thesis by (subst introsort_seq_slice.simps) (use False in \<open>auto simp: eq Let_def lr rl\<close>)
  qed
qed

theorem introsort_seq_slice_correct:
  fixes d :: u64
  assumes "unat lo \<le> unat hi" "unat hi \<le> length (slice_data s)" "length (slice_data s) < 2^64"
  defines "ys \<equiv> slice_data (introsort_seq_slice s lo hi d)"
  shows "sorted (take (unat hi-unat lo) (drop (unat lo) ys)) \<and>
    (\<forall>k. k < unat lo \<or> unat hi \<le> k \<longrightarrow> ys!k = slice_data s!k) \<and>
    length ys = length (slice_data s) \<and> mset_eq ys (slice_data s)"
  using seq_range[OF assms(1,2), of d] by (simp add: ys_def sorts_def frame_def segment_def)

section \<open>Parallel sorting of disjoint slices\<close>

definition introsort_seq_worker :: "mut_u64_slice \<Rightarrow> u64 \<Rightarrow> mut_u64_slice" where
  "introsort_seq_worker s d = (let n = mut_u64_slice_len s in
     introsort_seq_slice s 0 n (introsort_max_depth n))"

text \<open>Depth indexes the logical recursion. The code equations below use
  the worker itself at both ends of a fork, with a single word of fuel.\<close>

primrec par_aux :: "nat \<Rightarrow> u64 \<Rightarrow> mut_u64_slice \<Rightarrow> u64 \<Rightarrow> mut_u64_slice" where
  "par_aux 0 c s d = introsort_seq_worker s d"
| "par_aux (Suc m) c s d =
   (let n = mut_u64_slice_len s in if u64_lt n c then introsort_seq_worker s d
    else case hoare_partition_slice s 0 n of (t,p) \<Rightarrow>
      fork_join2_mut (par_aux m c) t p (u64_sub d 1) (u64_sub d 1))"

definition par_sort where "par_sort c s d = par_aux (unat d) c s d"
definition introsort_par_slice where "introsort_par_slice = par_sort 4096"
definition introsort_par_small_slice where "introsort_par_small_slice = par_sort 16"

lemma fork_cong:
  "(\<And>s. f s d = g s d) \<Longrightarrow> fork_join2_mut f s p d d = fork_join2_mut g s p d d"
  by (simp add: fork_join2_mut_def Let_def)
lemma par_eq:
  "par_sort c s d = (let n = mut_u64_slice_len s in
     if u64_lt n c then introsort_seq_worker s d
     else if u64_eq d 0 then introsort_seq_worker s d
     else case hoare_partition_slice s 0 n of (t,p) \<Rightarrow>
       fork_join2_mut (par_sort c) t p (u64_sub d 1) (u64_sub d 1))"
proof (cases "unat d")
  case 0
  thus ?thesis by (simp add: par_sort_def Let_def u64_eq_def word_eq_iff_unsigned[where 'a=nat])
next
  case (Suc m)
  have nz: "\<not> u64_eq d 0" using Suc by (simp add: u64_eq_def word_eq_iff_unsigned[where 'a=nat])
  have d: "unat (u64_sub d 1) = m" using Suc by (simp add: u64_sub_def dec_nat)
  have eq: "\<And>s p. fork_join2_mut (par_aux m c) s p (u64_sub d 1) (u64_sub d 1) =
       fork_join2_mut (par_sort c) s p (u64_sub d 1) (u64_sub d 1)"
    by (rule fork_cong) (simp add: par_sort_def d)
  show ?thesis by (subst par_sort_def) (simp add: Let_def Suc nz eq split: prod.splits)
qed

lemma introsort_par_slice_code [code]:
  "introsort_par_slice s d = (let n = mut_u64_slice_len s in
     if u64_lt n 4096 then introsort_seq_worker s d
     else if u64_eq d 0 then introsort_seq_worker s d
     else case hoare_partition_slice s 0 n of (t,p) \<Rightarrow>
       fork_join2_mut introsort_par_slice t p (u64_sub d 1) (u64_sub d 1))"
  unfolding introsort_par_slice_def by (rule par_eq)
lemma introsort_par_small_slice_code [code]:
  "introsort_par_small_slice s d = (let n = mut_u64_slice_len s in
     if u64_lt n 16 then introsort_seq_worker s d
     else if u64_eq d 0 then introsort_seq_worker s d
     else case hoare_partition_slice s 0 n of (t,p) \<Rightarrow>
       fork_join2_mut introsort_par_small_slice t p (u64_sub d 1) (u64_sub d 1))"
  unfolding introsort_par_small_slice_def by (rule par_eq)

definition introsort_seq_vec where
  "introsort_seq_vec v = lin_u64_vec_with_mut_slice introsort_seq_worker v 0"
definition introsort_par_vec where
  "introsort_par_vec v d = lin_u64_vec_with_mut_slice introsort_par_slice v d"
definition introsort_par_small_vec where
  "introsort_par_small_vec v d = lin_u64_vec_with_mut_slice introsort_par_small_slice v d"

lemma mset_eq_append: "mset_eq xs as \<Longrightarrow> mset_eq ys bs \<Longrightarrow> mset_eq (xs@ys) (as@bs)"
  by (simp add: mset_eq_def)

abbreviation visible where "visible xs \<equiv> length xs mod (2^64::nat)"
definition prefix_ok where
  "prefix_ok xs ys \<longleftrightarrow> length ys = length xs \<and> sorted (take (visible xs) ys) \<and>
     mset_eq (take (visible xs) ys) (take (visible xs) xs)"

lemma visible_len: "visible xs \<le> length xs" by simp
lemma visible_slice: "unat (mut_u64_slice_len s) = visible (slice_data s)"
  by (simp add: mut_u64_slice_len_def unat_of_nat)
lemma worker_ok: "prefix_ok (slice_data s) (slice_data (introsort_seq_worker s d))"
proof -
  let ?xs = "slice_data s" and ?ys = "slice_data (introsort_seq_worker s d)"
  have r: "sorts ?xs 0 (visible ?xs) ?ys"
    unfolding introsort_seq_worker_def Let_def
    using seq_range[of 0 "mut_u64_slice_len s" s "introsort_max_depth (mut_u64_slice_len s)"]
    by (simp add: visible_slice)
  have f: "frame ?xs 0 (visible ?xs) ?ys" using r by (simp add: sorts_def)
  show ?thesis using frame_segment[OF f le0 visible_len] sorts_length[OF r] r
    by (simp add: prefix_ok_def sorts_def segment_def)
qed

lemma prefix_join:
  assumes sp: "split_ok xs 0 (visible xs) ts p"
    and a: "prefix_ok (take p ts) as" and b: "prefix_ok (drop p ts) bs"
  shows "prefix_ok xs (as@bs)"
proof -
  let ?n = "visible xs"
  have f: "frame xs 0 ?n ts" and pn: "p < ?n" using sp by (auto simp: split_ok_def)
  have len: "length ts = length xs" by (rule frame_len[OF f])
  have pt: "p \<le> length ts" using len pn visible_len[of xs] by arith
  have pm: "p < 2^64" using pn by (rule less_trans) simp
  have va: "visible (take p ts) = p" using pt pm by simp
  have vb: "visible (drop p ts) = ?n-p"
  proof -
    have eq: "length xs - p = (?n-p) + length xs div 2^64 * 2^64"
      using div_mult_mod_eq[of "length xs" "2^64"] pn by arith
    have bd: "?n-p < 2^64" by (rule le_less_trans[OF diff_le_self]) simp
    show ?thesis by (simp add: len eq mod_less[OF bd])
  qed
  have la: "length as = p" and lb: "length bs = length ts - p" using a b pt by (auto simp: prefix_ok_def)
  have sa: "sorted as" and ma: "mset_eq as (take p ts)" using a la va
    by (auto simp: prefix_ok_def va)
  have sb: "sorted (take (?n-p) bs)" and mb: "mset_eq (take (?n-p) bs) (take (?n-p) (drop p ts))"
    using b unfolding prefix_ok_def vb by auto
  have cut: "take ?n (as@bs) = as @ take (?n-p) bs" using la pn by simp
  have old: "take p ts @ take (?n-p) (drop p ts) = take ?n ts"
    using append_take_drop_id[of p "take ?n ts"] pn by (simp add: drop_take)
  have m: "mset_eq (take ?n ts) (take ?n xs)"
    using frame_segment[OF f le0 visible_len] by (simp add: segment_def)
  have sorted: "sorted (as @ take (?n-p) bs)"
    by (rule sorted_join[OF sp visible_len sa _ sb]) (use same_set[OF ma] same_set[OF mb] in \<open>simp_all add: segment_def\<close>)
  have ms: "mset_eq (as @ take (?n-p) bs) (take ?n xs)"
    by (rule mset_eq_trans[OF mset_eq_append[OF ma mb]]) (simp only: old m)
  show ?thesis unfolding prefix_ok_def cut using sorted ms len la lb pt by simp
qed

lemma par_ok:
  assumes c: "2 \<le> unat c"
  shows "prefix_ok (slice_data s) (slice_data (par_sort c s d))"
proof (induct d arbitrary: s rule: measure_induct_rule[where f=unat])
  case (less d)
  let ?n = "mut_u64_slice_len s" and ?xs = "slice_data s" and ?k = "u64_sub d 1"
  show ?case
  proof (cases "u64_lt ?n c \<or> u64_eq d 0")
    case True thus ?thesis by (subst par_eq) (auto simp: Let_def worker_ok)
  next
    case False
    have dk: "unat ?k < unat d" by (rule depth_less) (use False in auto)
    have h: "unat ?n \<le> length ?xs" by (simp add: visible_slice)
    have size: "unat (0::u64)+2 \<le> unat ?n" using False c by (simp add: u64_lt_def word_less_nat_alt)
    obtain t p where eq: "hoare_partition_slice s 0 ?n = (t,p)" by (cases "hoare_partition_slice s 0 ?n")
    have sp: "split_ok ?xs 0 (visible ?xs) (slice_data t) (unat p)"
      using hoare_partition_slice_correct[OF h size eq] by (simp add: visible_slice)
    have b: "unat p \<le> length (slice_data t)" using sp by (auto simp: split_ok_def frame_def)
    have ih: "\<And>xs. prefix_ok xs (slice_data (par_sort c (MutU64Slice xs) ?k))"
      using less.hyps[OF dk, of "MutU64Slice _"] by simp
    have fork: "prefix_ok ?xs (slice_data (fork_join2_mut (par_sort c) t p ?k ?k))"
      by (simp only: fork_join2_mut_def Let_def min.absorb1[OF b] mut_u64_slice.sel prefix_join[OF sp ih ih])
    show ?thesis by (subst par_eq) (use False in \<open>auto simp: Let_def eq fork\<close>)
  qed
qed

lemma full_prefix: "prefix_ok xs ys \<Longrightarrow> length xs < 2^64 \<Longrightarrow>
    sorted ys \<and> mset_eq ys xs \<and> length ys = length xs"
  by (auto simp: prefix_ok_def)

lemma par_worker: "prefix_ok (slice_data s) (slice_data (introsort_par_slice s d))"
  unfolding introsort_par_slice_def by (rule par_ok) simp
lemma small_worker: "prefix_ok (slice_data s) (slice_data (introsort_par_small_slice s d))"
  unfolding introsort_par_small_slice_def by (rule par_ok) simp

theorem introsort_par_slice_correct:
  "length (slice_data s) < 2^64 \<Longrightarrow> sorted (slice_data (introsort_par_slice s d)) \<and>
   mset_eq (slice_data (introsort_par_slice s d)) (slice_data s) \<and>
   length (slice_data (introsort_par_slice s d)) = length (slice_data s)"
  by (rule full_prefix[OF par_worker])

lemma with_slice_ok:
  assumes "\<And>s. prefix_ok (slice_data s) (slice_data (f s d))"
  shows "prefix_ok (lin_u64_vec_data v) (lin_u64_vec_data (lin_u64_vec_with_mut_slice f v d))"
  using assms[of "MutU64Slice (lin_u64_vec_data v)"]
  by (simp add: lin_u64_vec_with_mut_slice_def Let_def prefix_ok_def)
lemma visible_vec:
  "prefix_ok (lin_u64_vec_data v) (lin_u64_vec_data w) \<Longrightarrow>
   sorted (lv_list w) \<and> mset_eq (lv_list w) (lv_list v)"
  by (simp add: prefix_ok_def lv_list_def lin_u64_vec_len_def unat_of_nat)

lemma seq_vec_ok: "prefix_ok (lin_u64_vec_data v) (lin_u64_vec_data (introsort_seq_vec v))"
  unfolding introsort_seq_vec_def by (rule with_slice_ok[OF worker_ok])
theorem introsort_seq_vec_correct:
  "length (lin_u64_vec_data v) < 2^64 \<Longrightarrow>
   sorted (lin_u64_vec_data (introsort_seq_vec v)) \<and>
   mset_eq (lin_u64_vec_data (introsort_seq_vec v)) (lin_u64_vec_data v) \<and>
   length (lin_u64_vec_data (introsort_seq_vec v)) = length (lin_u64_vec_data v)"
  by (rule full_prefix[OF seq_vec_ok])
theorem introsort_seq_vec_lv:
  "sorted (lv_list (introsort_seq_vec v)) \<and> mset_eq (lv_list (introsort_seq_vec v)) (lv_list v)"
  by (rule visible_vec[OF seq_vec_ok])

lemma par_vec_ok: "prefix_ok (lin_u64_vec_data v) (lin_u64_vec_data (introsort_par_vec v d))"
  unfolding introsort_par_vec_def by (rule with_slice_ok[OF par_worker])
theorem introsort_par_vec_correct:
  "length (lin_u64_vec_data v) < 2^64 \<Longrightarrow>
   sorted (lin_u64_vec_data (introsort_par_vec v d)) \<and>
   mset_eq (lin_u64_vec_data (introsort_par_vec v d)) (lin_u64_vec_data v) \<and>
   length (lin_u64_vec_data (introsort_par_vec v d)) = length (lin_u64_vec_data v)"
  by (rule full_prefix[OF par_vec_ok])
theorem introsort_par_vec_lv:
  "sorted (lv_list (introsort_par_vec v d)) \<and> mset_eq (lv_list (introsort_par_vec v d)) (lv_list v)"
  by (rule visible_vec[OF par_vec_ok])

lemma par_small_vec_ok: "prefix_ok (lin_u64_vec_data v) (lin_u64_vec_data (introsort_par_small_vec v d))"
  unfolding introsort_par_small_vec_def by (rule with_slice_ok[OF small_worker])
theorem introsort_par_small_vec_correct:
  "length (lin_u64_vec_data v) < 2^64 \<Longrightarrow>
   sorted (lin_u64_vec_data (introsort_par_small_vec v d)) \<and>
   mset_eq (lin_u64_vec_data (introsort_par_small_vec v d)) (lin_u64_vec_data v) \<and>
   length (lin_u64_vec_data (introsort_par_small_vec v d)) = length (lin_u64_vec_data v)"
  by (rule full_prefix[OF par_small_vec_ok])
theorem introsort_par_small_vec_lv:
  "sorted (lv_list (introsort_par_small_vec v d)) \<and> mset_eq (lv_list (introsort_par_small_vec v d)) (lv_list v)"
  by (rule visible_vec[OF par_small_vec_ok])

section \<open>Executable checks and benchmarks\<close>

lemma advance_less: "u64_lt i n \<Longrightarrow> unat n - unat (u64_add i 1) < unat n - unat i"
  unfolding u64_lt_def u64_add_def word_less_nat_alt
  by (subst next_nat[where j=n]) arith+

definition positive_capacity :: "u64 \<Rightarrow> u64" where
  "positive_capacity n = (if u64_eq n 0 then 1 else n)"

definition splitmix64 :: "u64 \<Rightarrow> u64" where
  "splitmix64 i =
    (let x = u64_add 0x9E3779B97F4A7C15 (u64_mul (u64_add i 1) 0x9E3779B97F4A7C15);
         y = u64_mul (u64_xor x (u64_shr x 30)) 0xBF58476D1CE4E5B9;
         z = u64_mul (u64_xor y (u64_shr y 27)) 0x94D049BB133111EB
     in u64_xor z (u64_shr z 31))"

definition sample_word :: "u64 \<Rightarrow> u64 \<Rightarrow> u64 \<Rightarrow> u64" where
  "sample_word n pat i =
    (if u64_eq pat 0 then splitmix64 i else
     if u64_eq pat 1 then u64_sub (u64_sub n 1) i else
     if u64_eq pat 2 then i else
     if u64_eq pat 3 then (if u64_lt i (u64_div n 2) then i else u64_sub (u64_sub n 1) i) else
     if u64_eq pat 4 then u64_mod (splitmix64 i) 16 else
     if u64_eq pat 5 then u64_mod i 37 else 42)"

function fill_sample :: "lin_u64_vec \<Rightarrow> u64 \<Rightarrow> u64 \<Rightarrow> u64 \<Rightarrow> lin_u64_vec" where
  "fill_sample v n pat i =
    (if u64_lt i n then
       fill_sample (lin_u64_vec_push v (sample_word n pat i)) n pat (u64_add i 1)
     else v)"
  by pat_completeness auto
termination by (relation "measure (\<lambda>(v,n,pat,i). unat n - unat i)") (auto intro: advance_less)
declare fill_sample.simps[simp del]

function check_sample :: "lin_u64_vec \<Rightarrow> u64 \<Rightarrow> u64 \<Rightarrow> u64 \<Rightarrow> u64 \<Rightarrow> u64 \<Rightarrow> u64 \<Rightarrow> u64" where
  "check_sample v n pat i prev acc xor_acc =
    (if u64_lt i n then
       let x = lin_u64_vec_get v i; y = sample_word n pat i in
       if u64_lt x prev then lin_u64_vec_free_then v 1
       else check_sample v n pat (u64_add i 1) x (u64_add acc (u64_sub x y)) (u64_xor xor_acc (u64_xor x y))
     else lin_u64_vec_free_then v
       (if u64_eq (lin_u64_vec_len v) n then u64_or acc xor_acc else 1))"
  by pat_completeness auto
termination by (relation "measure (\<lambda>(v,n,pat,i,prev,acc,xor_acc). unat n - unat i)") (auto intro: advance_less)
declare check_sample.simps[simp del]

definition smoke_case :: "u64 \<Rightarrow> u64 \<Rightarrow> u64" where
  "smoke_case n pat =
    (case lin_u64_vec_alloc (positive_capacity n) of None \<Rightarrow> 1 | Some a \<Rightarrow>
       let r = check_sample (introsort_seq_vec (fill_sample a n pat 0)) n pat 0 0 0 0 in
       if u64_eq r 0 then
         (case lin_u64_vec_alloc (positive_capacity n) of None \<Rightarrow> 1 | Some b \<Rightarrow>
           check_sample (introsort_par_small_vec (fill_sample b n pat 0) 3) n pat 0 0 0 0)
       else 1)"

definition entry_introsort_smoke :: "unit \<Rightarrow> u64" where
  "entry_introsort_smoke u =
    (if u64_eq (smoke_case 0 0) 0 then
     if u64_eq (smoke_case 1 0) 0 then
     if u64_eq (smoke_case 17 2) 0 then
     if u64_eq (smoke_case 17 1) 0 then
     if u64_eq (smoke_case 32 6) 0 then
     if u64_eq (smoke_case 21 4) 0 then smoke_case 64 0
     else 6 else 5 else 4 else 3 else 2 else 1)"

function decode_words :: "lin_buf \<Rightarrow> lin_u64_vec \<Rightarrow> u64 \<Rightarrow> u64 \<Rightarrow> lin_u64_vec" where
  "decode_words b v n i =
    (if u64_lt i n then
       let x = lin_buf_read_u64le b (u64_mul (u64_add i 1) 8)
       in decode_words b (lin_u64_vec_push v x) n (u64_add i 1)
     else lin_buf_free_then b v)"
  by pat_completeness auto
termination by (relation "measure (\<lambda>(b,v,n,i). unat n - unat i)") (auto intro: advance_less)
declare decode_words.simps[simp del]

function encode_words :: "lin_u64_vec \<Rightarrow> lin_buf \<Rightarrow> u64 \<Rightarrow> u64 \<Rightarrow> lin_buf" where
  "encode_words v b n i =
    (if u64_lt i n then
       let x = lin_u64_vec_get v i
       in encode_words v (lin_buf_write_u64le b x) n (u64_add i 1)
     else lin_u64_vec_free_then v b)"
  by pat_completeness auto
termination by (relation "measure (\<lambda>(v,b,n,i). unat n - unat i)") (auto intro: advance_less)
declare encode_words.simps[simp del]

definition output_words :: "lin_u64_vec \<Rightarrow> io_token \<Rightarrow> u64 io_res" where
  "output_words v t =
    (let n = lin_u64_vec_len v in
     case lin_buf_alloc (positive_capacity (u64_mul n 8)) of
       None \<Rightarrow> IoRes (lin_u64_vec_free_then v 1) t
     | Some b \<Rightarrow> (case io_write_all_stdout (encode_words v b n 0) t of IoRes pair t1 \<Rightarrow>
        case pair of (out,ok) \<Rightarrow> IoRes (lin_buf_free_then out (if ok then 0 else 1)) t1))"

definition input_words :: "lin_buf \<Rightarrow> (lin_u64_vec \<times> u64) option" where
  "input_words b = (let bytes = lin_buf_len b in
    if u64_lt bytes 8 then lin_buf_free_then b None
    else if u64_eq (u64_mod bytes 8) 0 then
      (let n = u64_sub (u64_div bytes 8) 1; d = lin_buf_read_u64le b 0 in
       case lin_u64_vec_alloc (positive_capacity n) of None \<Rightarrow> lin_buf_free_then b None
       | Some v \<Rightarrow> Some (decode_words b v n 0,d))
    else lin_buf_free_then b None)"

definition entry_introsort_check_seq :: "io_token \<Rightarrow> u64 io_res" where
  "entry_introsort_check_seq t =
    (case io_read_all_stdin 4294967296 t of IoRes opt t1 \<Rightarrow>
       (case opt of None \<Rightarrow> IoRes 1 t1 | Some b \<Rightarrow>
       (case input_words b of None \<Rightarrow> IoRes 1 t1 | Some pair \<Rightarrow>
       case pair of (v,d) \<Rightarrow> output_words (introsort_seq_vec v) t1)))"

definition entry_introsort_check_par :: "io_token \<Rightarrow> u64 io_res" where
  "entry_introsort_check_par t =
    (case io_read_all_stdin 4294967296 t of IoRes opt t1 \<Rightarrow>
       (case opt of None \<Rightarrow> IoRes 1 t1 | Some b \<Rightarrow>
       (case input_words b of None \<Rightarrow> IoRes 1 t1 | Some pair \<Rightarrow>
       case pair of (v,d) \<Rightarrow> output_words (introsort_par_vec v d) t1)))"

function sorted_hash :: "lin_u64_vec \<Rightarrow> u64 \<Rightarrow> u64 \<Rightarrow> u64 \<Rightarrow> u64 \<Rightarrow> u64 \<Rightarrow> u64 \<times> u64" where
  "sorted_hash v n i prev ok h =
    (if u64_lt i n then
       let x = lin_u64_vec_get v i; flag = (if u64_lt x prev then 0 else ok);
           next = u64_mul (u64_xor h x) 0x100000001B3
       in sorted_hash v n (u64_add i 1) x flag next
     else lin_u64_vec_free_then v (ok,h))"
  by pat_completeness auto
termination by (relation "measure (\<lambda>(v,n,i,prev,ok,h). unat n - unat i)") (auto intro: advance_less)
declare sorted_hash.simps[simp del]

definition bench_result :: "lin_u64_vec \<Rightarrow> u64 \<Rightarrow> io_token \<Rightarrow> u64 io_res" where
  "bench_result v elapsed t = (let n = lin_u64_vec_len v in
    case sorted_hash v n 0 0 1 0xCBF29CE484222325 of (ok,h) \<Rightarrow>
    case io_emit_u64 elapsed t of IoRes u t1 \<Rightarrow>
    case io_emit_u64 ok t1 of IoRes u1 t2 \<Rightarrow>
    case io_emit_u64 h t2 of IoRes u2 t3 \<Rightarrow>
      IoRes (if u64_eq ok 1 then 0 else 1) t3)"

definition bench_input :: "lin_buf \<Rightarrow> (lin_u64_vec \<times> u64) option" where
  "bench_input b = (if u64_eq (lin_buf_len b) 24 then
     let n = lin_buf_read_u64le b 0; pat = lin_buf_read_u64le b 8;
         d = lin_buf_free_then b (lin_buf_read_u64le b 16) in
     if u64_lt pat 6 then
       (case lin_u64_vec_alloc (positive_capacity n) of None \<Rightarrow> None
        | Some v \<Rightarrow> Some (fill_sample v n pat 0,d)) else None
     else lin_buf_free_then b None)"

definition entry_introsort_bench_seq :: "io_token \<Rightarrow> u64 io_res" where
  "entry_introsort_bench_seq t =
    (case io_read_all_stdin 25 t of IoRes opt t1 \<Rightarrow>
       (case opt of None \<Rightarrow> IoRes 1 t1 | Some b \<Rightarrow>
       (case bench_input b of None \<Rightarrow> IoRes 1 t1 | Some pair \<Rightarrow>
       case pair of (v,d) \<Rightarrow>
       case io_mono_nanos t1 of IoRes start t2 \<Rightarrow>
       let w = introsort_seq_vec v in
       case io_mono_nanos t2 of IoRes finish t3 \<Rightarrow>
         bench_result w (u64_sub finish start) t3)))"

definition entry_introsort_bench_par :: "io_token \<Rightarrow> u64 io_res" where
  "entry_introsort_bench_par t =
    (case io_read_all_stdin 25 t of IoRes opt t1 \<Rightarrow>
       (case opt of None \<Rightarrow> IoRes 1 t1 | Some b \<Rightarrow>
       (case bench_input b of None \<Rightarrow> IoRes 1 t1 | Some pair \<Rightarrow>
       case pair of (v,d) \<Rightarrow>
       case io_mono_nanos t1 of IoRes start t2 \<Rightarrow>
       let w = introsort_par_vec v d in
       case io_mono_nanos t2 of IoRes finish t3 \<Rightarrow>
         bench_result w (u64_sub finish start) t3)))"

ML \<open>
  local
    val results = @{thms swap_slice_refine shift_slice_refine insertion_sort_slice_refine
      child_slice_refine sift_down_slice_refine heapsort_slice_refine median3_pivot_refine
      scan_slice_refine hoare_partition_slice_refine insertion_sort_slice_correct sift_ok
      heapsort_slice_correct hoare_partition_slice_correct introsort_seq_slice_correct
      introsort_par_slice_correct introsort_seq_vec_correct introsort_par_vec_correct
      introsort_par_small_vec_correct introsort_seq_vec_lv introsort_par_vec_lv
      introsort_par_small_vec_lv}
  in
    val _ = Thm.consolidate results
    val _ = if null (Thm_Deps.all_oracles results) then () else error "Untrusted proof dependency"
  end
\<close>

export_code entry_introsort_smoke entry_introsort_check_seq entry_introsort_check_par
  entry_introsort_bench_seq entry_introsort_bench_par
  in LambekIR module_name Introsort file_prefix Introsort

end
