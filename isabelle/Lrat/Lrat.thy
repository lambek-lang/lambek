theory Lrat
  imports "LambekStd.LambekStd"
begin

section \<open>Models, propagation and pivot repair\<close>

type_synonym valuation = "nat \<Rightarrow> bool"
type_synonym clause = "u32 list"
type_synonym cnf = "clause set"

definition neg :: "u32 \<Rightarrow> u32" where "neg l = u32_xor l 1"
definition var_of :: "u32 \<Rightarrow> nat" where "var_of l = unat (drop_bit 1 l)"
definition lit :: "valuation \<Rightarrow> u32 \<Rightarrow> bool" where
  "lit v l = (v (var_of l) \<noteq> bit l 0)"
definition holds :: "valuation \<Rightarrow> clause \<Rightarrow> bool" where
  "holds v C = (\<exists>l\<in>set C. lit v l)"
definition model :: "valuation \<Rightarrow> cnf \<Rightarrow> bool" where
  "model v F = (\<forall>C\<in>F. holds v C)"
definition sat_cnf :: "cnf \<Rightarrow> bool" where
  "sat_cnf F = (\<exists>v. model v F)"
definition entails :: "cnf \<Rightarrow> clause \<Rightarrow> bool" where
  "entails F C = (\<forall>v. model v F \<longrightarrow> holds v C)"
definition equisat :: "cnf \<Rightarrow> cnf \<Rightarrow> bool" where
  "equisat F G = (sat_cnf F = sat_cnf G)"

lemma var_neg [simp]: "var_of (neg l) = var_of l"
  by (simp add: var_of_def neg_def u32_xor_def drop_bit_xor)
lemma lit_neg [simp]: "lit v (neg l) = (\<not> lit v l)"
  by (simp add: lit_def neg_def u32_xor_def var_of_def drop_bit_xor bit_xor_iff)
lemma same_var: "var_of a = var_of b \<Longrightarrow> a = b \<or> a = neg b"
proof -
  assume "var_of a = var_of b"
  then have h: "drop_bit 1 a = drop_bit 1 b"
    unfolding var_of_def by (rule word_unat_eq_iff[THEN iffD2])
  have high: "bit a (Suc n) = bit b (Suc n)" for n
    using arg_cong[OF h, of "\<lambda>x. bit x n"] by (simp add: bit_drop_bit_eq)
  have pos: "bit a n = bit b n" if "bit a 0 = bit b 0" for n
    using that by (cases n) (simp_all add: high)
  have opp: "bit a n = bit (neg b) n" if "bit a 0 \<noteq> bit b 0" for n
    using that by (cases n) (simp_all add: neg_def u32_xor_def bit_xor_iff high)
  show ?thesis by (cases "bit a 0 = bit b 0") (rule disjI1, rule bit_eqI, erule pos,
      rule disjI2, rule bit_eqI, erule opp)
qed

lemma deletion_sound: "G \<subseteq> F \<Longrightarrow> sat_cnf F \<Longrightarrow> sat_cnf G"
  unfolding sat_cnf_def model_def by blast
lemma empty_unsat: "[] \<in> F \<Longrightarrow> \<not> sat_cnf F"
  unfolding sat_cnf_def model_def holds_def by (metis empty_iff list.set(1))
lemma model_insert [simp]: "model v (insert C F) = (holds v C \<and> model v F)"
  by (simp add: model_def)
lemma rup_sound: "entails F C \<Longrightarrow> sat_cnf F \<Longrightarrow> sat_cnf (insert C F)"
  unfolding sat_cnf_def entails_def by auto

text \<open>The pivot remains in the asymmetric resolvent. For a model missing C,
  only a literal distinct from the complementary pivot can witness it.\<close>
definition resolvent :: "clause \<Rightarrow> u32 \<Rightarrow> clause \<Rightarrow> clause" where
  "resolvent C p D = C @ filter (\<lambda>x. x \<noteq> neg p) D"

lemma rat_sound:
  assumes p: "p \<in> set C"
    and rat: "\<And>D. D \<in> F \<Longrightarrow> neg p \<in> set D \<Longrightarrow> entails F (resolvent C p D)"
    and sat: "sat_cnf F"
  shows "sat_cnf (insert C F)"
proof -
  obtain v where m: "model v F" using sat unfolding sat_cnf_def by blast
  show ?thesis
  proof (cases "holds v C")
    case True
    with m show ?thesis by (auto simp: sat_cnf_def)
  next
    case False
    let ?w = "v(var_of p := \<not> v (var_of p))"
    have f: "\<not> lit v p" using False p unfolding holds_def by blast
    have t: "lit ?w p" using f by (simp add: lit_def)
    have keep: "lit ?w l" if "lit v l" "l \<noteq> neg p" for l
    proof -
      have "var_of l \<noteq> var_of p" using same_var[of l p] that f by auto
      with that show ?thesis by (simp add: lit_def)
    qed
    have "model ?w F"
    proof (unfold model_def, intro ballI)
      fix D assume d: "D \<in> F"
      have "\<exists>l\<in>set D. lit v l \<and> l \<noteq> neg p"
      proof (cases "neg p \<in> set D")
        case True
        from rat[OF d True] m False show ?thesis
          by (auto simp: entails_def resolvent_def holds_def)
      next
        case False
        with m d show ?thesis unfolding model_def holds_def by blast
      qed
      then show "holds ?w D" unfolding holds_def using keep by blast
    qed
    moreover have "holds ?w C" using t p unfolding holds_def by blast
    ultimately show ?thesis unfolding sat_cnf_def by auto
  qed
qed

lemma extension_equisat:
  "(sat_cnf F \<Longrightarrow> sat_cnf (insert C F)) \<Longrightarrow> equisat F (insert C F)"
  unfolding equisat_def using deletion_sound[of F "insert C F"] by auto


section \<open>The clause database\<close>

abbreviation dec :: "u64 \<Rightarrow> u64" where "dec n \<equiv> u64_sub n 1"
abbreviation inc :: "u64 \<Rightarrow> u64" where "inc n \<equiv> u64_add n 1"

lemma dec_less: "\<not> u64_eq n 0 \<Longrightarrow> unat (dec n) < unat n"
  by (simp add: u64_eq_def u64_sub_def measure_unat)

definition pack :: "u64 \<Rightarrow> u64 \<Rightarrow> u64" where
  "pack start n = u64_or (u64_shl start 32) n"
definition offset :: "u64 \<Rightarrow> u64" where "offset e = u64_shr e 32"
definition count_of :: "u64 \<Rightarrow> u64" where "count_of e = u64_and e 4294967295"

text \<open>Only positive codes denote literals in the pool. Reading outside its
  current extent returns zero, so appending can only extend a slice.
  This permits proving preservation even for arbitrary initial tables.\<close>
function segment :: "lin_u32_vec \<Rightarrow> u64 \<Rightarrow> u64 \<Rightarrow> clause" where
  "segment a i n = (if u64_eq n 0 then [] else
    (let x = lin_u32_vec_get a i in
     (if x = 0 then [] else [x]) @ segment a (inc i) (dec n)))"
  by pat_completeness auto
termination by (relation "measure (\<lambda>(a,i,n). unat n)") (auto intro: dec_less)
declare segment.simps [simp del]

definition view :: "lin_u32_vec \<Rightarrow> u64 \<Rightarrow> clause" where
  "view a e = segment a (offset e) (count_of e)"
definition active :: "lin_u64_vec \<Rightarrow> u64 \<Rightarrow> bool" where
  "active t j = (u64_lt j (lin_u64_vec_len t) \<and> \<not> u64_eq (lin_u64_vec_get t j) 0)"
definition db :: "lin_u32_vec \<Rightarrow> lin_u64_vec \<Rightarrow> cnf" where
  "db a t = (\<lambda>i. view a (lin_u64_vec_get t i)) ` {i. active t i}"

lemma model_db: "model v (db a t) = (\<forall>i. active t i \<longrightarrow> holds v (view a (lin_u64_vec_get t i)))"
  by (simp add: db_def model_def)

lemma view_zero [simp]: "view a 0 = []"
  unfolding view_def by (subst segment.simps) (simp add: count_of_def u64_and_def u64_eq_def)
lemma view_head:
  "\<not> u64_eq (count_of e) 0 \<Longrightarrow> \<not> u32_eq (lin_u32_vec_get a (offset e)) 0 \<Longrightarrow>
    lin_u32_vec_get a (offset e) \<in> set (view a e)"
  unfolding view_def by (subst segment.simps) (simp add: Let_def u32_eq_def)

lemma segment_push:
  "set (segment a i n) \<subseteq> set (segment (lin_u32_vec_push a x) i n)"
proof (induction a i n rule: segment.induct)
  case (1 a i n)
  have old: "lin_u32_vec_get a i \<noteq> 0 \<Longrightarrow>
      lin_u32_vec_get (lin_u32_vec_push a x) i = lin_u32_vec_get a i"
    by (auto simp: lin_u32_vec_push_def lin_u32_vec_get_def read_at_def
          nth_append split: if_splits)
  show ?case
    apply (subst segment.simps, subst (2) segment.simps)
    using old 1 by (auto simp: Let_def split: if_splits)
qed

lemma db_pool_push: "sat_cnf (db a t) \<Longrightarrow> sat_cnf (db (lin_u32_vec_push a x) t)"
proof -
  assume "sat_cnf (db a t)"
  then obtain v where m: "model v (db a t)" unfolding sat_cnf_def by auto
  show ?thesis unfolding sat_cnf_def
    apply (intro exI[of _ v])
    unfolding model_db
    apply (intro allI impI)
    subgoal for i
      using m[unfolded model_db, rule_format, of i]
        segment_push[where a=a and x=x and i="offset (lin_u64_vec_get t i)"
          and n="count_of (lin_u64_vec_get t i)"]
      unfolding view_def holds_def by blast
    done
qed

lemma db_delete: "db a (lin_u64_vec_set t j 0) \<subseteq> db a t"
proof -
  have drop: "active (lin_u64_vec_set t j 0) i \<Longrightarrow>
      active t i \<and> lin_u64_vec_get (lin_u64_vec_set t j 0) i = lin_u64_vec_get t i" for i
    by (cases "unat j = unat i") (auto simp: active_def lin_u64_vec_len_def lin_u64_vec_set_def u64_eq_def
          lin_u64_vec_get_def read_at_def nth_list_update split: if_splits)
  show ?thesis unfolding db_def
    apply (rule image_subsetI)
    subgoal for i using drop[of i] by (auto intro!: image_eqI[where x=i])
    done
qed


section \<open>Generation-stamped falsified literals\<close>

definition marked :: "lin_u32_buf \<Rightarrow> u32 \<Rightarrow> u32 \<Rightarrow> bool" where
  "marked m g x = u32_eq (lin_u32_buf_get m (u64_of_u32 x)) g"
text \<open>The read is a borrow. Expose the primitive directly to the
  linearity checker, which treats ordinary function arguments as moves.\<close>
declare marked_def [code_unfold]

definition stamp :: "lin_u32_buf \<Rightarrow> u32 \<Rightarrow> u32 \<Rightarrow> lin_u32_buf" where
  "stamp m g x = lin_u32_buf_set m (u64_of_u32 x) g"

definition bounded :: "lin_u32_buf \<Rightarrow> u32 \<Rightarrow> bool" where
  "bounded m g = (\<forall>x. lin_u32_buf_get m (u64_of_u32 x) \<le> g)"
definition agrees :: "lin_u32_buf \<Rightarrow> u32 \<Rightarrow> valuation \<Rightarrow> bool" where
  "agrees m g v = (\<forall>x. marked m g x \<longrightarrow> \<not> lit v x)"

lemma addr_inj: "unat (u64_of_u32 x) = unat (u64_of_u32 y) \<Longrightarrow> x = y"
proof -
  assume h: "unat (u64_of_u32 x) = unat (u64_of_u32 y)"
  have "u64_of_u32 x = u64_of_u32 y" using h by (simp add: word_unat_eq_iff)
  then have "u32_of_u64 (u64_of_u32 x) = u32_of_u64 (u64_of_u32 y)" by simp
  then show ?thesis
    by (simp add: u32_of_u64_def u64_of_u32_def ucast_up_ucast_id is_up)
qed

lemma get_stamp:
  "lin_u32_buf_get (stamp m g x) (u64_of_u32 y) = lin_u32_buf_get m (u64_of_u32 y) \<or>
    (x = y \<and> lin_u32_buf_get (stamp m g x) (u64_of_u32 y) = g)"
  by (cases "unat (u64_of_u32 x) = unat (u64_of_u32 y)")
     (auto simp: stamp_def lin_u32_buf_set_def lin_u32_buf_get_def read_at_def
       dest: addr_inj split: if_splits)

lemma stamp_bound: "bounded m g \<Longrightarrow> bounded (stamp m g x) g"
  unfolding bounded_def
  apply (intro allI)
  subgoal for y using get_stamp[of m g x y] by auto
  done
lemma stamp_agree: "agrees m g v \<Longrightarrow> \<not> lit v x \<Longrightarrow> agrees (stamp m g x) g v"
  unfolding agrees_def marked_def u32_eq_def
  apply (intro allI impI)
  subgoal for y using get_stamp[of m g x y] by auto
  done

lemma next_gen: "bounded m g \<Longrightarrow> u32_lt g h \<Longrightarrow> bounded m h \<and> agrees m h v"
  unfolding bounded_def agrees_def marked_def u32_eq_def u32_lt_def
  by (auto intro: order_trans[OF _ less_imp_le] dest: le_less_trans)

datatype seeded = Seeded lin_u32_vec lin_u32_buf bool

function seed :: "lin_u32_vec \<Rightarrow> lin_u32_buf \<Rightarrow> u32 \<Rightarrow> u64 \<Rightarrow> u64 \<Rightarrow> u32 \<Rightarrow> bool \<Rightarrow> seeded" where
  "seed a m g i n skip clash =
    (if u64_eq n 0 then Seeded a m clash else
     (let x = lin_u32_vec_get a i in
       if u32_eq x 0 \<or> u32_eq x skip then seed a m g (inc i) (dec n) skip clash
       else let hit = marked m g (neg x)
            in seed a (stamp m g x) g (inc i) (dec n) skip (clash \<or> hit)))"
  by pat_completeness auto
termination by (relation "measure (\<lambda>(a,m,g,i,n,s,c). unat n)") (auto intro: dec_less)
declare seed.simps [simp del]

definition misses :: "valuation \<Rightarrow> clause \<Rightarrow> u32 \<Rightarrow> bool" where
  "misses v C skip = (\<forall>x\<in>set C. x \<noteq> skip \<longrightarrow> \<not> lit v x)"

lemma seed_refines:
  assumes "seed a m g i n s c = Seeded b k d" "bounded m g"
  shows "b = a \<and> bounded k g \<and>
    (\<forall>v. agrees m g v \<longrightarrow> \<not> c \<longrightarrow> misses v (segment a i n) s \<longrightarrow> agrees k g v \<and> \<not> d)"
  using assms
proof (induction n arbitrary: m i c rule: measure_induct_rule[of unat])
  case (less n)
  let ?x = "lin_u32_vec_get a i"
  have tail: "misses v (segment a (inc i) (dec n)) s"
    if "\<not> u64_eq n 0" "misses v (segment a i n) s" for v
    using that(2) unfolding misses_def by (subst (asm) segment.simps)
      (simp add: that(1) Let_def split: if_splits)
  have step: "agrees (stamp m g ?x) g v \<and> \<not> marked m g (neg ?x)"
    if "\<not> u64_eq n 0" "\<not> (u32_eq ?x 0 \<or> u32_eq ?x s)" "agrees m g v"
       "misses v (segment a i n) s" for v
  proof -
    have "\<not> lit v ?x" using that(4) unfolding misses_def
      by (subst (asm) segment.simps) (use that in \<open>simp add: Let_def u32_eq_def\<close>)
    with that(3) show ?thesis using stamp_agree[of m g v ?x] unfolding agrees_def by auto
  qed
  show ?case
  proof (cases "u64_eq n 0")
    case True
    then show ?thesis using less.prems by (subst (asm) seed.simps) auto
  next
    case False
    note nz = False
    note ih = less.IH[OF dec_less[OF False]]
    show ?thesis
    proof (cases "u32_eq ?x 0 \<or> u32_eq ?x s")
      case True
      have h: "seed a m g (inc i) (dec n) s c = Seeded b k d"
        using less.prems(1) by (subst (asm) seed.simps) (simp add: False True Let_def)
      show ?thesis using ih[OF h less.prems(2)] tail[OF False] by auto
    next
      case False
      have h: "seed a (stamp m g ?x) g (inc i) (dec n) s (c \<or> marked m g (neg ?x)) = Seeded b k d"
        using less.prems(1) by (subst (asm) seed.simps) (simp add: nz False Let_def)
      show ?thesis using ih[OF h stamp_bound[OF less.prems(2)]] tail[OF nz] step[OF nz False]
        by auto
    qed
  qed
qed

text \<open>Zero denotes conflict. One denotes a non-unit clause. Repeated
  occurrences of the same unmarked literal count only once.\<close>
datatype probed = Probed lin_u32_vec lin_u32_buf u32

function probe :: "lin_u32_vec \<Rightarrow> lin_u32_buf \<Rightarrow> u32 \<Rightarrow> u64 \<Rightarrow> u64 \<Rightarrow> u32 \<Rightarrow> probed" where
  "probe a m g i n y =
    (if u64_eq n 0 then Probed a m y else
      (let x = lin_u32_vec_get a i in
       if u32_eq x 0 \<or> marked m g x \<or> u32_eq x y then probe a m g (inc i) (dec n) y
       else if u32_eq y 0 then probe a m g (inc i) (dec n) x
       else Probed a m 1))"
  by pat_completeness auto
termination by (relation "measure (\<lambda>(a,m,g,i,n,y). unat n)") (auto intro: dec_less)
declare probe.simps [simp del]

lemma probe_refines:
  assumes "probe a m g i n y = Probed b k z"
  shows "b = a \<and> k = m \<and>
    (\<forall>v. agrees m g v \<longrightarrow> (holds v (segment a i n) \<or> (y \<noteq> 0 \<and> lit v y)) \<longrightarrow>
      z = 1 \<or> (z \<noteq> 0 \<and> lit v z))"
  using assms
proof (induction a m g i n y rule: probe.induct)
  case (1 a m g i n y)
  have unmarked: "agrees m g v \<Longrightarrow> marked m g x \<Longrightarrow> \<not> lit v x" for v x
    unfolding agrees_def by simp
  from "1.prems" show ?case
    apply (subst (asm) probe.simps, subst segment.simps)
    using "1.IH" unmarked[where x="lin_u32_vec_get a i"]
    by (auto simp: Let_def u32_eq_def holds_def split: if_splits)
qed


section \<open>Binary LRAT and reverse unit propagation\<close>

text \<open>Unsigned LEB128, bounded to five bytes. The reserved negative zero
  code 1 signals malformed input, including a non-minimal encoding.\<close>
function leb :: "ro_bytes \<Rightarrow> u64 \<Rightarrow> u64 \<Rightarrow> u64 \<Rightarrow> u64 \<Rightarrow> u64 \<times> u64" where
  "leb r i k x n =
    (if u64_eq n 0 \<or> \<not> u64_lt i (ro_len r) then (1,i) else
     (let b = u64_of_u8 (ro_get_byte r i);
          y = u64_or x (u64_shl (u64_and b 127) k)
      in if (u64_eq k 28 \<and> u64_lt 15 b) \<or> (u64_eq b 0 \<and> \<not> u64_eq k 0) then (1,i)
         else if u64_lt b 128 then (y,inc i)
         else leb r (inc i) (u64_add k 7) y (dec n)))"
  by pat_completeness auto
termination by (relation "measure (\<lambda>(r,i,k,x,n). unat n)") (auto intro: dec_less)
declare leb.simps [simp del]

abbreviation token_at :: "ro_bytes \<Rightarrow> u64 \<Rightarrow> u64 \<times> u64" where
  "token_at r i \<equiv> leb r i 0 0 5"
definition negative :: "u64 \<Rightarrow> bool" where
  "negative x = u64_eq (u64_and x 1) 1"
definition ident :: "u64 \<Rightarrow> u64" where
  "ident x = u64_shr x 1"

definition release :: "lin_u32_vec \<Rightarrow> lin_u64_vec \<Rightarrow> lin_u32_buf \<Rightarrow> 'a \<Rightarrow> 'a" where
  "release a t m x = lin_u32_vec_free_then a (lin_u64_vec_free_then t (lin_u32_buf_free_then m x))"
lemma release_eq [simp]: "release a t m x = x" by (simp add: release_def)

datatype propagation = Invalid | Stop lin_u32_vec lin_u64_vec lin_u32_buf bool u64 u64

definition infer :: "lin_u32_vec \<Rightarrow> lin_u64_vec \<Rightarrow> lin_u32_buf \<Rightarrow> u32 \<Rightarrow> u64 \<Rightarrow> propagation" where
  "infer a t m g j =
    (let e = lin_u64_vec_get t j in
     if \<not> u64_lt j (lin_u64_vec_len t) \<or> u64_eq e 0 then release a t m Invalid
     else case probe a m g (offset e) (count_of e) 0 of Probed b k x \<Rightarrow>
       if u32_eq x 1 then release b t k Invalid
       else if u32_eq x 0 then Stop b t k True 0 0
       else Stop b t (stamp k g (neg x)) False 0 0)"

lemma infer_refines:
  assumes run: "infer a t m g j = Stop b u k d z l" and bd: "bounded m g"
  shows "b = a \<and> u = t \<and> bounded k g \<and>
     (\<forall>v. model v (db a t) \<longrightarrow> agrees m g v \<longrightarrow> agrees k g v \<and> \<not> d)"
proof -
  let ?e = "lin_u64_vec_get t j"
  obtain a' m' x where h: "probe a m g (offset ?e) (count_of ?e) 0 = Probed a' m' x"
    by (cases "probe a m g (offset ?e) (count_of ?e) 0") auto
  have act: "active t j" using run by (auto simp: infer_def active_def Let_def split: if_splits)
  have eq: "a' = a" "m' = m" using probe_refines[OF h] by auto
  have val: "x = 1 \<or> (x \<noteq> 0 \<and> lit v x)" if "model v (db a t)" "agrees m g v" for v
    using probe_refines[OF h] that(1)[unfolded model_db, rule_format, OF act] that(2)
    unfolding view_def by auto
  show ?thesis using run bd val
    by (auto simp: infer_def Let_def h eq u32_eq_def split: if_splits
          intro: stamp_bound stamp_agree)
qed

function chain :: "ro_bytes \<Rightarrow> u64 \<Rightarrow> u64 \<Rightarrow> lin_u32_vec \<Rightarrow> lin_u64_vec \<Rightarrow> lin_u32_buf \<Rightarrow>
    u32 \<Rightarrow> bool \<Rightarrow> propagation" where
  "chain r i n a t m g c =
    (if u64_eq n 0 then release a t m Invalid else
     case token_at r i of (x,j) \<Rightarrow>
       if u64_eq x 1 then release a t m Invalid
       else if u64_eq x 0 \<or> negative x then Stop a t m c (ident x) j
       else if c then release a t m Invalid
       else case infer a t m g (ident x) of Invalid \<Rightarrow> Invalid
         | Stop b u k d z l \<Rightarrow> chain r j (dec n) b u k g d)"
  by pat_completeness auto
termination by (relation "measure (\<lambda>(r,i,n,a,t,m,g,c). unat n)") (auto intro: dec_less)
declare chain.simps [simp del]

lemma chain_refines:
  assumes "chain r i n a t m g c = Stop b u k d z l" "bounded m g"
  shows "b = a \<and> u = t \<and> bounded k g \<and>
     (\<forall>v. model v (db a t) \<longrightarrow> agrees m g v \<longrightarrow> \<not> c \<longrightarrow> agrees k g v \<and> \<not> d)"
  using assms
proof (induction n arbitrary: i a t m c rule: measure_induct_rule[of unat])
  case (less n)
  from less.prems show ?case
    apply (subst (asm) chain.simps)
    apply (clarsimp split: prod.splits if_splits propagation.splits)
    subgoal premises prems for x j a' t' m' d' z' l'
    proof -
      have h: "infer a t m g (ident x) = Stop a' t' m' d' z' l'" using prems by simp
      note step = infer_refines[OF h less.prems(2)]
      have b1: "bounded m' g" using step by simp
      have ch: "chain r j (dec n) a' t' m' g d' = Stop b u k d z l" using prems by simp
      have nz: "\<not> u64_eq n 0" using prems by simp
      show ?thesis using less.IH[OF dec_less[OF nz] ch b1] step prems by auto
    qed
    done
qed

definition start_rup :: "ro_bytes \<Rightarrow> u64 \<Rightarrow> lin_u32_vec \<Rightarrow> lin_u64_vec \<Rightarrow> lin_u32_buf \<Rightarrow>
    u32 \<Rightarrow> u64 \<Rightarrow> propagation" where
  "start_rup r i a t m g e =
    (case seed a m g (offset e) (count_of e) 0 False of
       Seeded b k c \<Rightarrow> chain r i (ro_len r) b t k g c)"

lemma start_refines:
  assumes run: "start_rup r i a t m h e = Stop b u k d z l"
    and bd: "bounded m g" and lt: "u32_lt g h"
  shows "b = a \<and> u = t \<and> bounded k h \<and>
     (\<forall>v. model v (db a t) \<longrightarrow> \<not> holds v (view a e) \<longrightarrow> agrees k h v \<and> \<not> d)"
proof -
  obtain a' m' c where s: "seed a m h (offset e) (count_of e) 0 False = Seeded a' m' c"
    by (cases "seed a m h (offset e) (count_of e) 0 False") auto
  have b0: "bounded m h" using next_gen[OF bd lt] by simp
  have b1: "bounded m' h" using seed_refines[OF s b0] by simp
  have ch: "chain r i (ro_len r) a' t m' h c = Stop b u k d z l"
    using run by (simp add: start_rup_def s)
  have miss: "\<not> holds v (view a e) \<Longrightarrow> misses v (segment a (offset e) (count_of e)) 0" for v
    by (auto simp: holds_def misses_def view_def)
  show ?thesis using seed_refines[OF s b0] chain_refines[OF ch b1] next_gen[OF bd lt] miss
    by auto
qed

section \<open>Coverage of resolution candidates\<close>

datatype found = Found lin_u32_vec bool

function contains_lit :: "lin_u32_vec \<Rightarrow> u64 \<Rightarrow> u64 \<Rightarrow> u32 \<Rightarrow> found" where
  "contains_lit a i n p =
    (if u64_eq n 0 then Found a False
     else if u32_eq (lin_u32_vec_get a i) p then Found a True
     else contains_lit a (inc i) (dec n) p)"
  by pat_completeness auto
termination by (relation "measure (\<lambda>(a,i,n,p). unat n)") (auto intro: dec_less)
declare contains_lit.simps [simp del]

lemma contains_refines:
  "contains_lit a i n p = Found b y \<Longrightarrow> b = a \<and> (p \<in> set (segment a i n) \<longrightarrow> y)"
proof (induction a i n p rule: contains_lit.induct)
  case (1 a i n p)
  from "1.prems" show ?case
    apply (subst (asm) contains_lit.simps, subst segment.simps)
    using "1.IH" by (auto simp: Let_def u32_eq_def split: if_splits)
qed

datatype checked = Reject | Checked lin_u32_vec lin_u64_vec lin_u32_buf u32 u64 u64

text \<open>Replay the shared positive prefix under a fresh generation for each
  asymmetric resolvent. The private chain starts just after its negative ID.\<close>
definition resolve_at :: "ro_bytes \<Rightarrow> u64 \<Rightarrow> u64 \<Rightarrow> lin_u32_vec \<Rightarrow> lin_u64_vec \<Rightarrow>
    lin_u32_buf \<Rightarrow> u32 \<Rightarrow> u64 \<Rightarrow> u32 \<Rightarrow> u64 \<Rightarrow> checked" where
  "resolve_at r base i a t m g e p f =
    (let h = u32_add g 1 in
     if \<not> u32_lt g h then release a t m Reject else
     case start_rup r base a t m h e of Invalid \<Rightarrow> Reject
     | Stop a1 t1 m1 c z l \<Rightarrow>
       (case seed a1 m1 h (offset f) (count_of f) (neg p) c of Seeded a2 m2 d \<Rightarrow>
        (case chain r i (ro_len r) a2 t1 m2 h d of Invalid \<Rightarrow> Reject
        | Stop b u k hit y j \<Rightarrow> if hit then Checked b u k h y j else release b u k Reject)))"

lemma resolve_refines:
  assumes run: "resolve_at r base i a t m g e p f = Checked b u k h y j"
    and bd: "bounded m g"
  shows "b = a \<and> u = t \<and> bounded k h \<and> entails (db a t) (resolvent (view a e) p (view a f))"
proof -
  from run obtain a1 t1 m1 c z l a2 m2 d where
    lt: "u32_lt g h" and
    st: "start_rup r base a t m h e = Stop a1 t1 m1 c z l" and
    sd: "seed a1 m1 h (offset f) (count_of f) (neg p) c = Seeded a2 m2 d" and
    ch: "chain r i (ro_len r) a2 t1 m2 h d = Stop b u k True y j"
    by (auto simp: resolve_at_def Let_def split: if_splits propagation.splits seeded.splits)
  note s = start_refines[OF st bd lt]
  have b1: "bounded m1 h" using s by simp
  note ds = seed_refines[OF sd b1]
  have b2: "bounded m2 h" using ds by simp
  note finish = chain_refines[OF ch b2]
  have miss: "\<not> holds v (resolvent (view a e) p (view a f)) \<Longrightarrow>
     \<not> holds v (view a e) \<and> misses v (segment a (offset f) (count_of f)) (neg p)" for v
    by (auto simp: holds_def resolvent_def misses_def view_def)
  show ?thesis using s ds finish miss unfolding entails_def by auto
qed


definition rat_one :: "ro_bytes \<Rightarrow> u64 \<Rightarrow> u64 \<Rightarrow> lin_u32_vec \<Rightarrow> lin_u64_vec \<Rightarrow>
    lin_u32_buf \<Rightarrow> u32 \<Rightarrow> u64 \<Rightarrow> u32 \<Rightarrow> u64 \<Rightarrow> u64 \<Rightarrow> checked" where
  "rat_one r base i a t m g e p cid y =
    (let f = lin_u64_vec_get t cid in
     case contains_lit a (offset f) (count_of f) (neg p) of Found b hit \<Rightarrow>
       if \<not> hit then Checked b t m g y i
       else if u64_eq y cid \<and> \<not> u64_eq y 0 then resolve_at r base i b t m g e p f
       else release b t m Reject)"

definition covered :: "lin_u32_vec \<Rightarrow> lin_u64_vec \<Rightarrow> u64 \<Rightarrow> u32 \<Rightarrow> u64 \<Rightarrow> bool" where
  "covered a t e p cid =
    (let D = view a (lin_u64_vec_get t cid)
     in neg p \<in> set D \<longrightarrow> entails (db a t) (resolvent (view a e) p D))"

lemma rat_one_refines:
  assumes run: "rat_one r base i a t m g e p cid y = Checked b u k h z j"
    and bd: "bounded m g"
  shows "b = a \<and> u = t \<and> bounded k h \<and> covered a t e p cid"
proof -
  let ?f = "lin_u64_vec_get t cid"
  obtain a' hit where c: "contains_lit a (offset ?f) (count_of ?f) (neg p) = Found a' hit"
    by (cases "contains_lit a (offset ?f) (count_of ?f) (neg p)") auto
  have eq: "a' = a" using contains_refines[OF c] by simp
  show ?thesis
  proof (cases hit)
    case True
    have "resolve_at r base i a t m g e p ?f = Checked b u k h z j"
      using run by (auto simp: rat_one_def Let_def c True eq split: if_splits)
    from resolve_refines[OF this bd] show ?thesis by (simp add: covered_def Let_def)
  next
    case False
    with run bd contains_refines[OF c] show ?thesis
      by (simp add: rat_one_def Let_def c covered_def view_def)
  qed
qed

function rat_loop :: "ro_bytes \<Rightarrow> u64 \<Rightarrow> u64 \<Rightarrow> lin_u32_vec \<Rightarrow> lin_u64_vec \<Rightarrow>
    lin_u32_buf \<Rightarrow> u32 \<Rightarrow> u64 \<Rightarrow> u32 \<Rightarrow> u64 \<Rightarrow> u64 \<Rightarrow> u64 \<Rightarrow> checked" where
  "rat_loop r base i a t m g e p cid y n =
    (if \<not> u64_lt cid (lin_u64_vec_len t) then
       (if u64_eq y 0 then Checked a t m g 0 i else release a t m Reject)
     else if u64_eq n 0 then release a t m Reject
     else case rat_one r base i a t m g e p cid y of Reject \<Rightarrow> Reject
       | Checked b u k h z j \<Rightarrow> rat_loop r base j b u k h e p (inc cid) z (dec n))"
  by pat_completeness auto
termination by (relation "measure (\<lambda>(r,base,i,a,t,m,g,e,p,cid,y,n). unat n)") (auto intro: dec_less)
declare rat_loop.simps [simp del]

lemma rat_loop_refines:
  assumes "rat_loop r base i a t m g e p cid y n = Checked b u k h z j" "bounded m g"
  shows "b = a \<and> u = t \<and> bounded k h \<and>
    (\<forall>q. cid \<le> q \<longrightarrow> active t q \<longrightarrow> covered a t e p q)"
  using assms
proof (induction n arbitrary: i a t m g cid y rule: measure_induct_rule[of unat])
  case (less n)
  show ?case
  proof (cases "u64_lt cid (lin_u64_vec_len t)")
    case False
    from less.prems show ?thesis
      apply (subst (asm) rat_loop.simps)
      using False by (auto simp: active_def u64_lt_def split: if_splits)
  next
    case True
    from less.prems(1) obtain b1 u1 k1 h1 z1 j1 where
      nz: "\<not> u64_eq n 0" and
      one: "rat_one r base i a t m g e p cid y = Checked b1 u1 k1 h1 z1 j1" and
      rest: "rat_loop r base j1 b1 u1 k1 h1 e p (inc cid) z1 (dec n) = Checked b u k h z j"
      apply (subst (asm) (2) rat_loop.simps)
      by (auto simp: True split: checked.splits if_splits)
    note step = rat_one_refines[OF one less.prems(2)]
    have bd: "bounded k1 h1" using step by simp
    have idx: "cid \<le> q \<Longrightarrow> cid = q \<or> inc cid \<le> q" for q
      by (auto simp: u64_add_def inc_less_eq_iff)
    show ?thesis using step less.IH[OF dec_less[OF nz] rest bd] idx by auto
  qed
qed

definition verify_add :: "ro_bytes \<Rightarrow> u64 \<Rightarrow> lin_u32_vec \<Rightarrow> lin_u64_vec \<Rightarrow> lin_u32_buf \<Rightarrow>
    u32 \<Rightarrow> u64 \<Rightarrow> checked" where
  "verify_add r i a t m g e =
    (let h = u32_add g 1 in
     if \<not> u32_lt g h then release a t m Reject else
     case start_rup r i a t m h e of Invalid \<Rightarrow> Reject
     | Stop b u k hit y j \<Rightarrow>
       (if hit then (if u64_eq y 0 then Checked b u k h 0 j else release b u k Reject)
        else let p = lin_u32_vec_get b (offset e); n = lin_u64_vec_len u in
          if u64_eq (count_of e) 0 \<or> u32_eq p 0 then release b u k Reject
          else rat_loop r i j b u k h e p 0 y n))"

lemma rup_chain_sound:
  "start_rup r i a t m h e = Stop b u k True z l \<Longrightarrow> bounded m g \<Longrightarrow> u32_lt g h \<Longrightarrow>
    entails (db a t) (view a e)"
  unfolding entails_def by (drule start_refines, assumption, assumption) auto

lemma covered_rat:
  assumes all: "\<forall>q. 0 \<le> q \<longrightarrow> active t q \<longrightarrow> covered a t e p q"
    and pivot: "p \<in> set (view a e)" and sat: "sat_cnf (db a t)"
  shows "sat_cnf (insert (view a e) (db a t))"
proof (rule rat_sound[OF pivot _ sat])
  fix D assume d: "D \<in> db a t" and mem: "neg p \<in> set D"
  obtain q where "active t q" "D = view a (lin_u64_vec_get t q)" using d by (auto simp: db_def)
  with all[rule_format, of q] mem show "entails (db a t) (resolvent (view a e) p D)"
    by (simp add: covered_def Let_def)
qed

lemma verify_add_sound:
  assumes run: "verify_add r i a t m g e = Checked b u k h z l"
    and bd: "bounded m g" and sat: "sat_cnf (db a t)"
  shows "b = a \<and> u = t \<and> bounded k h \<and> sat_cnf (insert (view a e) (db a t))"
proof -
  let ?h = "u32_add g 1"
  obtain a1 t1 m1 hit y j where lt: "u32_lt g ?h"
    and st: "start_rup r i a t m ?h e = Stop a1 t1 m1 hit y j"
    using run by (auto simp: verify_add_def Let_def split: propagation.splits if_splits)
  note s = start_refines[OF st bd lt]
  have bd1: "bounded m1 ?h" and eq: "a1 = a" "t1 = t" using s by auto
  show ?thesis
  proof (cases hit)
    case True
    have ent: "entails (db a t) (view a e)" using s True by (auto simp: entails_def)
    with run rup_sound[OF ent sat] bd1 show ?thesis
      by (auto simp: verify_add_def Let_def st lt True eq split: if_splits)
  next
    case False
    let ?p = "lin_u32_vec_get a (offset e)"
    have rl: "rat_loop r i j a t m1 ?h e ?p 0 y (lin_u64_vec_len t) = Checked b u k h z l"
      and pivot: "?p \<in> set (view a e)"
      using run by (auto simp: verify_add_def Let_def st lt False eq split: if_splits intro: view_head)
    from rat_loop_refines[OF rl bd1] show ?thesis using covered_rat[OF _ pivot sat] by auto
  qed
qed

section \<open>Installing a verified clause and deleting clauses\<close>

lemma db_append:
  "db a (lin_u64_vec_push t e) \<subseteq> db a t \<union> (if e = 0 then {} else {view a e})"
proof -
  let ?xs = "lin_u64_vec_data t"
  let ?cap = "lin_u64_vec_capacity t"
  let ?u = "lin_u64_vec_push t e"
  have old: "active t i \<and> lin_u64_vec_get ?u i = lin_u64_vec_get t i"
    if "active ?u i" "lin_u64_vec_get ?u i \<noteq> e" for i
  proof (cases "length ?xs < unat ?cap")
    case False
    with that show ?thesis by (simp add: lin_u64_vec_push_def)
  next
    case True
    have cap: "unat ?cap < 2 ^ LENGTH(64)" by (rule unsigned_less)
    have len: "unat (lin_u64_vec_len t) = length ?xs"
      unfolding lin_u64_vec_len_def unat_of_nat by (rule mod_less[OF less_trans[OF True cap]])
    have eq: "lin_u64_vec_get ?u i = (if unat i < length ?xs then lin_u64_vec_get t i
      else if unat i = length ?xs then e else 0)"
      by (auto simp: lin_u64_vec_get_def lin_u64_vec_push_def True read_at_def nth_append)
    show ?thesis using that unfolding active_def u64_lt_def word_less_nat_alt u64_eq_def
      by (auto simp: len eq split: if_splits)
  qed
  show ?thesis unfolding db_def
    apply (rule image_subsetI)
    subgoal for i using old[of i] by (cases "lin_u64_vec_get ?u i = e")
      (auto simp: active_def u64_eq_def intro!: image_eqI[where x=i])
    done
qed

function install :: "lin_u64_vec \<Rightarrow> u64 \<Rightarrow> u64 \<Rightarrow> u64 \<Rightarrow> lin_u64_vec option" where
  "install t cid e n =
    (if u64_eq (lin_u64_vec_spare t) 0 \<or> u64_lt cid (lin_u64_vec_len t)
     then lin_u64_vec_free_then t None
     else if u64_eq cid (lin_u64_vec_len t) then Some (lin_u64_vec_push t e)
     else if u64_eq n 0 then lin_u64_vec_free_then t None
     else install (lin_u64_vec_push t 0) cid e (dec n))"
  by pat_completeness auto
termination by (relation "measure (\<lambda>(t,cid,e,n). unat n)") (auto intro: dec_less)
declare install.simps [simp del]

lemma install_refines:
  "install t cid e n = Some u \<Longrightarrow> db a u \<subseteq> insert (view a e) (db a t)"
proof (induction t cid e n rule: install.induct)
  case (1 t cid e n)
  from "1.prems" show ?case
    apply (subst (asm) install.simps)
    using "1.IH" db_append[of a t e] db_append[of a t 0]
    by (auto split: if_splits)
qed

text \<open>Clause numbers need not be consecutive. Reserve the complete gap
  before filling it with inactive entries, including the final slot.\<close>
definition extend_table :: "lin_u64_vec \<Rightarrow> u64 \<Rightarrow> u64 \<Rightarrow> lin_u64_vec option" where
  "extend_table t cid e =
    (let gap = u64_sub cid (lin_u64_vec_len t) in
     case lin_u64_vec_reserve t (inc gap) of None \<Rightarrow> None
       | Some u \<Rightarrow> install u cid e gap)"

lemma reserve_db:
  "lin_u64_vec_reserve t n = Some u \<Longrightarrow> db a u = db a t"
  by (auto simp: lin_u64_vec_reserve_def db_def active_def lin_u64_vec_get_def
        lin_u64_vec_len_def split: option.splits)

lemma extend_refines:
  "extend_table t cid e = Some u \<Longrightarrow> db a u \<subseteq> insert (view a e) (db a t)"
proof -
  assume h: "extend_table t cid e = Some u"
  obtain v n where res: "lin_u64_vec_reserve t (inc n) = Some v"
    and run: "install v cid e n = Some u"
    using h by (auto simp: extend_table_def Let_def split: option.splits)
  show ?thesis using install_refines[OF run, where a=a] reserve_db[OF res, where a=a] by simp
qed

datatype deletion = BadDelete | Deleted lin_u64_vec u64

function delete_ids :: "ro_bytes \<Rightarrow> u64 \<Rightarrow> u64 \<Rightarrow> lin_u64_vec \<Rightarrow> deletion" where
  "delete_ids r i n t =
    (if u64_eq n 0 then lin_u64_vec_free_then t BadDelete else
     case token_at r i of (x,j) \<Rightarrow>
       if u64_eq x 0 then Deleted t j
       else if negative x \<or> \<not> u64_lt (ident x) (lin_u64_vec_len t) \<or>
               u64_eq (lin_u64_vec_get t (ident x)) 0 then lin_u64_vec_free_then t BadDelete
       else delete_ids r j (dec n) (lin_u64_vec_set t (ident x) 0))"
  by pat_completeness auto
termination by (relation "measure (\<lambda>(r,i,n,t). unat n)") (auto intro: dec_less)
declare delete_ids.simps [simp del]

lemma delete_refines:
  "delete_ids r i n t = Deleted u j \<Longrightarrow> db a u \<subseteq> db a t"
proof (induction n arbitrary: t i rule: measure_induct_rule[of unat])
  case (less n)
  from less.prems show ?case
    apply (subst (asm) delete_ids.simps)
    apply (clarsimp split: prod.splits if_splits)
    by (drule less.IH[OF dec_less], assumption, drule order_trans[OF _ db_delete], auto)
qed

datatype addition = BadClause | Parsed lin_u32_vec u64 u64 u64

function read_clause :: "ro_bytes \<Rightarrow> u64 \<Rightarrow> u64 \<Rightarrow> lin_u32_vec \<Rightarrow> u64 \<Rightarrow> u64 \<Rightarrow> addition" where
  "read_clause r i n a start limit =
    (if u64_eq n 0 then lin_u32_vec_free_then a BadClause else
     case token_at r i of (x,j) \<Rightarrow>
       if u64_eq x 0 then Parsed a (pack start (u64_sub (lin_u32_vec_len a) start)) j limit
       else if u64_eq x 1 \<or> u64_eq (lin_u32_vec_spare a) 0
         then lin_u32_vec_free_then a BadClause
       else read_clause r j (dec n) (lin_u32_vec_push a (u32_of_u64 x)) start
         (if u64_lt x limit then limit else inc (u64_or x 1)))"
  by pat_completeness auto
termination by (relation "measure (\<lambda>(r,i,n,a,start,limit). unat n)") (auto intro: dec_less)
declare read_clause.simps [simp del]

lemma clause_refines:
  "read_clause r i n a start limit = Parsed b e j need \<Longrightarrow> sat_cnf (db a t) \<Longrightarrow> sat_cnf (db b t)"
proof (induction n arbitrary: i a limit rule: measure_induct_rule[of unat])
  case (less n)
  from less.prems show ?case
    apply (subst (asm) read_clause.simps)
    apply (clarsimp split: prod.splits if_splits)
    by (rule less.IH[OF dec_less _ db_pool_push]; assumption)+
qed

lemma initial_bound: "lin_u32_buf_alloc n = Some m \<Longrightarrow> bounded m 0"
  by (auto simp: lin_u32_buf_alloc_def bounded_def lin_u32_buf_get_def read_at_def
      split: if_splits)

text \<open>RAT can introduce fresh variables. No mark survives a clause
  boundary, so growth needs a zeroed array and no copy.\<close>
definition verify_sized :: "ro_bytes \<Rightarrow> u64 \<Rightarrow> lin_u32_vec \<Rightarrow> lin_u64_vec \<Rightarrow> lin_u32_buf \<Rightarrow>
    u32 \<Rightarrow> u64 \<Rightarrow> u64 \<Rightarrow> checked" where
  "verify_sized r i a t m g e need =
    (let old = lin_u32_buf_len m; twice = u64_mul old 2 in
     if u64_le need old then verify_add r i a t m g e
     else case lin_u32_buf_free_then m (lin_u32_buf_alloc (if u64_lt twice need then need else twice)) of
        None \<Rightarrow> lin_u32_vec_free_then a (lin_u64_vec_free_then t Reject)
      | Some k \<Rightarrow> verify_add r i a t k 0 e)"

lemma verify_sized_sound:
  assumes run: "verify_sized r i a t m g e need = Checked b u k h z l"
    and bd: "bounded m g" and sat: "sat_cnf (db a t)"
  shows "b = a \<and> u = t \<and> bounded k h \<and> sat_cnf (insert (view a e) (db a t))"
proof (cases "u64_le need (lin_u32_buf_len m)")
  case True
  have "verify_add r i a t m g e = Checked b u k h z l"
    using run by (simp add: verify_sized_def Let_def True)
  then show ?thesis by (rule verify_add_sound[OF _ bd sat])
next
  case False
  obtain n m1 where alloc: "lin_u32_buf_alloc n = Some m1"
    and add: "verify_add r i a t m1 0 e = Checked b u k h z l"
    using run by (auto simp: verify_sized_def Let_def False split: option.splits)
  show ?thesis by (rule verify_add_sound[OF add initial_bound[OF alloc] sat])
qed

definition add_record :: "ro_bytes \<Rightarrow> u64 \<Rightarrow> lin_u32_vec \<Rightarrow> lin_u64_vec \<Rightarrow> lin_u32_buf \<Rightarrow>
    u32 \<Rightarrow> checked" where
  "add_record r i a t m g =
    (case token_at r i of (x,j) \<Rightarrow>
      if negative x \<or> u64_lt (ident x) (lin_u64_vec_len t) then release a t m Reject
      else let start = lin_u32_vec_len a; lim = lin_u32_buf_len m in
        case read_clause r j (ro_len r) a start lim of
          BadClause \<Rightarrow> lin_u64_vec_free_then t (lin_u32_buf_free_then m Reject)
        | Parsed a1 e l need \<Rightarrow>
          (case verify_sized r l a1 t m g e need of Reject \<Rightarrow> Reject
           | Checked b u k h z q \<Rightarrow>
             (case extend_table u (ident x) e of
               None \<Rightarrow> lin_u32_vec_free_then b (lin_u32_buf_free_then k Reject)
             | Some u1 \<Rightarrow> Checked b u1 k h (count_of e) q)))"

lemma add_record_sound:
  assumes run: "add_record r i a t m g = Checked b u k h z q"
    and sat: "sat_cnf (db a t)" and bd: "bounded m g"
  shows "sat_cnf (db b u) \<and> bounded k h \<and> \<not> u64_eq z 0"
proof -
  from run obtain x j a1 e l need u1 z1 where
    read: "read_clause r j (ro_len r) a (lin_u32_vec_len a) (lin_u32_buf_len m) = Parsed a1 e l need"
    and step: "verify_sized r l a1 t m g e need = Checked b u1 k h z1 q"
    and ins: "extend_table u1 (ident x) e = Some u"
    and count: "z = count_of e"
    by (auto simp: add_record_def Let_def split: prod.splits if_splits addition.splits checked.splits option.splits)
  note check = verify_sized_sound[OF step bd clause_refines[OF read sat]]
  have ok: "sat_cnf (insert (view b e) (db b u1))" using check by simp
  have nz: "\<not> u64_eq z 0"
  proof
    assume zero: "u64_eq z 0"
    have "view b e = []" unfolding view_def by (subst segment.simps) (simp add: zero[unfolded count])
    with ok empty_unsat[of "insert (view b e) (db b u1)"] show False by simp
  qed
  show ?thesis using deletion_sound[OF extend_refines[OF ins] ok] check nz by simp
qed

function replay :: "ro_bytes \<Rightarrow> u64 \<Rightarrow> u64 \<Rightarrow> lin_u32_vec \<Rightarrow> lin_u64_vec \<Rightarrow> lin_u32_buf \<Rightarrow>
    u32 \<Rightarrow> bool \<Rightarrow> u64" where
  "replay r i n a t m g done =
    (if u64_eq i (ro_len r) then release a t m (if done then 0 else 1)
     else if u64_eq n 0 then release a t m 1
     else if u8_eq (ro_get_byte r i) 100 then
       (case delete_ids r (inc i) (ro_len r) t of
         BadDelete \<Rightarrow> lin_u32_vec_free_then a (lin_u32_buf_free_then m 1)
       | Deleted u j \<Rightarrow> replay r j (dec n) a u m g done)
     else if done \<or> \<not> u8_eq (ro_get_byte r i) 97 then release a t m 1
     else case add_record r (inc i) a t m g of Reject \<Rightarrow> 1
       | Checked b u k h z q \<Rightarrow> replay r q (dec n) b u k h (u64_eq z 0))"
  by pat_completeness auto
termination by (relation "measure (\<lambda>(r,i,n,a,t,m,g,d). unat n)") (auto intro: dec_less)
declare replay.simps [simp del]

theorem replay_sound:
  assumes "replay r i n a t m g False = 0" "bounded m g"
  shows "\<not> sat_cnf (db a t)"
  using assms
proof (induction n arbitrary: i a t m g rule: measure_induct_rule[of unat])
  case (less n)
  show ?case
  proof
    assume sat: "sat_cnf (db a t)"
    from less.prems(1) show False
      apply (subst (asm) replay.simps)
      apply (clarsimp split: if_splits deletion.splits checked.splits)
      subgoal premises prems for u j
      proof -
        have del: "delete_ids r (inc i) (ro_len r) t = Deleted u j" using prems by simp
        have nz: "\<not> u64_eq n 0" using prems by simp
        have rest: "replay r j (dec n) a u m g False = 0" using prems by simp
        show False using less.IH[OF dec_less[OF nz] rest less.prems(2)]
          deletion_sound[OF delete_refines[OF del] sat] by contradiction
      qed
      subgoal premises prems for b u k h z q
      proof -
        have add: "add_record r (inc i) a t m g = Checked b u k h z q" using prems by simp
        have nz: "\<not> u64_eq n 0" using prems by simp
        note ok = add_record_sound[OF add sat less.prems(2)]
        have rest: "replay r q (dec n) b u k h False = 0" using prems ok by auto
        show False using less.IH[OF dec_less[OF nz] rest] ok by simp
      qed
      done
  qed
qed


section \<open>ASCII DIMACS and the little-endian frame\<close>

definition space_byte :: "u8 \<Rightarrow> bool" where
  "space_byte x = (u8_eq x 32 \<or> (u8_le 9 x \<and> u8_le x 13))"
definition digit_byte :: "u8 \<Rightarrow> bool" where
  "digit_byte x = (u8_le 48 x \<and> u8_le x 57)"

function skip_ws :: "ro_bytes \<Rightarrow> u64 \<Rightarrow> u64 \<Rightarrow> bool \<Rightarrow> bool \<Rightarrow> u64" where
  "skip_ws r i n comments line =
    (if u64_eq n 0 \<or> \<not> u64_lt i (ro_len r) then i else
     let x = ro_get_byte r i in
     if line then skip_ws r (inc i) (dec n) comments (\<not> (u8_eq x 10 \<or> u8_eq x 13))
     else if space_byte x then skip_ws r (inc i) (dec n) comments False
     else if comments \<and> u8_eq x 99 then skip_ws r (inc i) (dec n) comments True
     else i)"
  by pat_completeness auto
termination by (relation "measure (\<lambda>(r,i,n,c,l). unat n)") (auto intro: dec_less)
declare skip_ws.simps [simp del]

definition skip_to :: "ro_bytes \<Rightarrow> u64 \<Rightarrow> u64" where
  "skip_to r i = skip_ws r i (ro_len r) True False"

function decimal :: "ro_bytes \<Rightarrow> u64 \<Rightarrow> u64 \<Rightarrow> u64 \<Rightarrow> (u64 \<times> u64) option" where
  "decimal r i n x =
    (if u64_eq i (ro_len r) then Some (x,i) else
     let b = ro_get_byte r i in
     if space_byte b then Some (x,i)
     else if u64_eq n 0 \<or> \<not> digit_byte b then None
     else let y = u64_add (u64_mul x 10) (u64_of_u8 (u8_sub b 48)) in
       if u64_lt 2147483647 y then None else decimal r (inc i) (dec n) y)"
  by pat_completeness auto
termination by (relation "measure (\<lambda>(r,i,n,x). unat n)") (auto intro: dec_less)
declare decimal.simps [simp del]

definition number_at :: "ro_bytes \<Rightarrow> u64 \<Rightarrow> (u64 \<times> u64) option" where
  "number_at r i = (if digit_byte (ro_get_byte r i) then decimal r i (ro_len r) 0 else None)"

datatype header = Header u64 u64 u64

definition read_header :: "ro_bytes \<Rightarrow> header option" where
  "read_header r =
    (let i = skip_to r 0;
         j = skip_ws r (inc i) (ro_len r) False False;
         k = u64_add j 3 in
     if \<not> (u8_eq (ro_get_byte r i) 112 \<and> space_byte (ro_get_byte r (inc i)) \<and>
           u8_eq (ro_get_byte r j) 99 \<and> u8_eq (ro_get_byte r (inc j)) 110 \<and>
           u8_eq (ro_get_byte r (u64_add j 2)) 102 \<and> space_byte (ro_get_byte r k))
     then None else
     case number_at r (skip_to r k) of None \<Rightarrow> None | Some pair \<Rightarrow>
       (case pair of (vars,l) \<Rightarrow>
         (case number_at r (skip_to r l) of None \<Rightarrow> None | Some result \<Rightarrow>
           (case result of (nclauses,q) \<Rightarrow> Some (Header vars nclauses q)))))"

datatype database = Malformed | Database lin_u32_vec lin_u64_vec

definition discard_db :: "lin_u32_vec \<Rightarrow> lin_u64_vec \<Rightarrow> 'a \<Rightarrow> 'a" where
  "discard_db a t x = lin_u32_vec_free_then a (lin_u64_vec_free_then t x)"
lemma discard_eq [simp]: "discard_db a t x = x" by (simp add: discard_db_def)

function dimacs :: "ro_bytes \<Rightarrow> u64 \<Rightarrow> u64 \<Rightarrow> u64 \<Rightarrow> u64 \<Rightarrow> u64 \<Rightarrow> lin_u32_vec \<Rightarrow>
    lin_u64_vec \<Rightarrow> database" where
  "dimacs r i n vars remaining start a t =
    (let j = skip_to r i in
     if u64_eq remaining 0 then
       (if u64_eq j (ro_len r) then Database a t else discard_db a t Malformed)
     else if u64_eq n 0 then discard_db a t Malformed else
       let minus_sign = u8_eq (ro_get_byte r j) 45 in
       case number_at r (if minus_sign then inc j else j) of
         None \<Rightarrow> discard_db a t Malformed
       | Some pair \<Rightarrow> (case pair of (v,q) \<Rightarrow>
           if u64_eq v 0 then
             (if minus_sign \<or> u64_eq (lin_u64_vec_spare t) 0 then discard_db a t Malformed
              else let pool_end = lin_u32_vec_len a; e = pack start (u64_sub pool_end start)
                   in dimacs r q (dec n) vars (dec remaining) pool_end a (lin_u64_vec_push t e))
           else if u64_lt vars v \<or> u64_eq (lin_u32_vec_spare a) 0 then discard_db a t Malformed
           else let x = u32_shl (u32_of_u64 v) 1;
                    y = (if minus_sign then neg x else x)
                in dimacs r q (dec n) vars remaining start (lin_u32_vec_push a y) t))"
  by pat_completeness auto
termination by (relation "measure (\<lambda>(r,i,n,vars,remaining,start,a,t). unat n)") (auto intro: dec_less)
declare dimacs.simps [simp del]

text \<open>Both vectors start with a sentinel so that even an initial empty
  clause has a nonzero packed entry. The frame bounds all pool offsets.\<close>
definition load_cnf :: "ro_bytes \<Rightarrow> u64 \<Rightarrow> u64 \<Rightarrow> u64 \<Rightarrow> u64 \<Rightarrow> database" where
  "load_cnf r cap vars nclauses q =
    (if u64_lt (ro_len r) nclauses then Malformed else
     case lin_u32_vec_alloc cap of None \<Rightarrow> Malformed | Some a \<Rightarrow>
     (case lin_u64_vec_alloc (inc nclauses) of None \<Rightarrow> lin_u32_vec_free_then a Malformed | Some t \<Rightarrow>
        dimacs r q (ro_len r) vars nclauses 1 (lin_u32_vec_push a 0) (lin_u64_vec_push t 0)))"

datatype frame = BadFrame | Frame ro_bytes u64 lin_u32_vec lin_u64_vec

definition parse_frame :: "ro_bytes \<Rightarrow> frame" where
  "parse_frame inp =
    (let frame_len = ro_len inp; len = ro_read_u64le inp 0 in
     if u64_lt frame_len 8 \<or> u64_lt 4294967295 frame_len \<or> u64_lt (u64_sub frame_len 8) len then BadFrame
     else let cnf_ro = ro_slice inp 8 len; off = u64_add 8 len;
              lrat_ro = ro_slice inp off (u64_sub frame_len off) in
       case read_header cnf_ro of None \<Rightarrow> BadFrame | Some hdr \<Rightarrow>
         (case hdr of Header vars nclauses q \<Rightarrow>
           (case load_cnf cnf_ro frame_len vars nclauses q of Malformed \<Rightarrow> BadFrame
            | Database a t \<Rightarrow> Frame lrat_ro vars a t)))"

definition parse_framed_cnf :: "ro_bytes \<Rightarrow> cnf" where
  "parse_framed_cnf inp = (case parse_frame inp of BadFrame \<Rightarrow> {} | Frame r vars a t \<Rightarrow> db a t)"

definition check_lrat_framed :: "ro_bytes \<Rightarrow> u64" where
  "check_lrat_framed inp =
    (case parse_frame inp of BadFrame \<Rightarrow> 1 | Frame r vars a t \<Rightarrow>
     (let room = inc vars in
      case lin_u32_buf_alloc (u64_mul 2 room) of None \<Rightarrow> discard_db a t 1
      | Some m \<Rightarrow> replay r 0 (ro_len r) a t m 0 False))"

theorem check_lrat_framed_sound:
  "check_lrat_framed inp = 0 \<Longrightarrow> \<not> sat_cnf (parse_framed_cnf inp)"
  unfolding check_lrat_framed_def parse_framed_cnf_def
  by (auto simp: Let_def split: frame.splits option.splits dest: replay_sound[OF _ initial_bound])

definition entry_lrat :: "io_token \<Rightarrow> u64 io_res" where
  "entry_lrat t =
    (case io_read_all_stdin 4294967296 t of IoRes opt t1 \<Rightarrow>
      (case opt of None \<Rightarrow> IoRes 1 t1
       | Some buf \<Rightarrow> IoRes (check_lrat_framed (lin_buf_to_ro_bytes buf)) t1))"

section \<open>Embedded framed certificates\<close>

text \<open>The RAT addition of +1 resolves against clause 1, (-1 \<or> 2).
  Clauses 2 and 3 force opposite signs of 3 under the negated resolvent.
  A deletion follows before the final conflict on 4. The satisfiable
  counterexamples omit a pivot occurrence or give an incomplete chain.\<close>

definition sample_rup :: ro_bytes where
  "sample_rup = ro_of_u8_list
    [27,0,0,0,0,0,0,0,
     99,32,117,110,105,116,115,10,112,32,99,110,102,32,49,32,50,10,49,32,48,10,45,49,32,48,10,
     97,6,0,2,4,0]"

definition sample_rat :: ro_bytes where
  "sample_rat = ro_of_u8_list
    [39,0,0,0,0,0,0,0,
     112,32,99,110,102,32,52,32,53,10,45,49,32,50,32,48,10,50,32,51,32,48,10,50,32,45,51,32,48,10,52,32,48,10,45,52,32,48,10,
     97,12,2,0,3,4,6,0,100,2,0,97,14,0,8,10,0]"

definition sample_tampered :: ro_bytes where
  "sample_tampered = ro_of_u8_list
    [19,0,0,0,0,0,0,0,
     112,32,99,110,102,32,49,32,50,10,49,32,48,10,45,49,32,48,10,
     97,6,0,2,2,0]"

definition sample_sat :: ro_bytes where
  "sample_sat = ro_of_u8_list
    [14,0,0,0,0,0,0,0,
     112,32,99,110,102,32,49,32,49,10,49,32,48,10,
     97,4,3,0,0,97,6,0,2,4,0]"

definition sample_bad_rat :: ro_bytes where
  "sample_bad_rat = ro_of_u8_list
    [19,0,0,0,0,0,0,0,
     112,32,99,110,102,32,50,32,50,10,45,49,32,48,10,50,32,48,10,
     97,6,2,0,3,4,0,97,8,0,2,6,0]"

text \<open>Skip to ID 64, introduce fresh pivot 65, then reuse 64 as a unit.\<close>
definition sample_wide :: ro_bytes where
  "sample_wide = ro_of_u8_list
    [22,0,0,0,0,0,0,0,
     112,32,99,110,102,32,54,52,32,50,10,54,52,32,48,10,45,54,52,32,48,10,
     97,128,1,130,1,0,0,97,130,1,128,1,0,2,0,97,132,1,0,130,1,4,0]"

definition entry_lrat_smoke :: "unit \<Rightarrow> u64" where
  "entry_lrat_smoke u =
    (if u64_eq (check_lrat_framed sample_rup) 0 \<and>
        u64_eq (check_lrat_framed sample_rat) 0 \<and>
        u64_eq (check_lrat_framed sample_tampered) 1 \<and>
        u64_eq (check_lrat_framed sample_sat) 1 \<and>
        u64_eq (check_lrat_framed sample_bad_rat) 1 \<and>
        u64_eq (check_lrat_framed sample_wide) 0
     then 0 else 1)"

lemma golden_results:
  "[check_lrat_framed sample_rup,
    check_lrat_framed sample_rat,
    check_lrat_framed sample_tampered,
    check_lrat_framed sample_sat,
    check_lrat_framed sample_bad_rat,
    check_lrat_framed sample_wide] = [0,0,1,1,1,0]"
  by eval

lemma entry_lrat_smoke_result: "entry_lrat_smoke () = 0" by eval

export_code entry_lrat entry_lrat_smoke in LambekIR module_name Lrat file_prefix Lrat

end
