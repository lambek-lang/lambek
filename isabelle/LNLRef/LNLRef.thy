theory LNLRef
  imports LambekStd.LambekStd
  keywords "lnlref_definition" :: thy_decl
    and "^"
begin

section \<open>Total correctness with demonic choice\<close>

datatype 'a nres = FAIL | RES "'a set"

definition RETURN where "RETURN x = RES {x}"
definition SPEC where "SPEC P = RES (Collect P)"
definition ASSERT where "ASSERT P = (if P then RETURN () else FAIL)"

fun bind :: "'a nres \<Rightarrow> ('a \<Rightarrow> 'b nres) \<Rightarrow> 'b nres" (infixl ">>=" 54) where
  "FAIL >>= f = FAIL"
| "RES X >>= f = (if \<exists>x\<in>X. f x = FAIL then FAIL
    else RES (\<Union>x\<in>X. case f x of RES Y \<Rightarrow> Y | FAIL \<Rightarrow> {}))"

instantiation nres :: (type) order
begin
fun less_eq_nres where
  "less_eq_nres m FAIL = True"
| "less_eq_nres FAIL (RES B) = False"
| "less_eq_nres (RES A) (RES B) = (A \<subseteq> B)"
definition less_nres :: "'a nres \<Rightarrow> 'a nres \<Rightarrow> bool" where "less_nres a b \<longleftrightarrow> a \<le> b \<and> \<not> b \<le> a"
instance
proof
  fix a b c :: "'a nres"
  show "a < b \<longleftrightarrow> a \<le> b \<and> \<not> b \<le> a" by (rule less_nres_def)
  show "a \<le> a" by (cases a) simp_all
  show "a \<le> b \<Longrightarrow> b \<le> c \<Longrightarrow> a \<le> c" by (cases a; cases b; cases c) auto
  show "a \<le> b \<Longrightarrow> b \<le> a \<Longrightarrow> a = b" by (cases a; cases b) auto
qed
end

abbreviation le_nres :: "'a nres \<Rightarrow> 'a nres \<Rightarrow> bool" where "le_nres \<equiv> (\<le>)"

lemma RETURN_le_SPEC [simp]: "RETURN x \<le> SPEC P \<longleftrightarrow> P x"
  by (simp add: RETURN_def SPEC_def)
lemma le_SPEC: "m \<le> SPEC P \<longleftrightarrow> (\<exists>X. m = RES X \<and> (\<forall>x\<in>X. P x))"
  by (cases m) (auto simp: SPEC_def)
lemma ASSERT_le: "P \<Longrightarrow> ASSERT P \<le> SPEC (\<lambda>_. True)"
  by (simp add: ASSERT_def)
lemma ASSERT_bind_le: "P \<Longrightarrow> f () \<le> m \<Longrightarrow> ASSERT P >>= f \<le> m"
  by (cases "f ()") (simp_all add: ASSERT_def RETURN_def)
lemma bind_le:
  assumes "m \<le> SPEC P" "\<And>x. P x \<Longrightarrow> f x \<le> SPEC Q"
  shows "m >>= f \<le> SPEC Q"
proof -
  obtain X where X: "m = RES X" "\<forall>x\<in>X. P x" using assms(1) unfolding le_SPEC by auto
  have step: "\<And>x. x \<in> X \<Longrightarrow> \<exists>Y. f x = RES Y \<and> (\<forall>y\<in>Y. Q y)"
    using assms(2) X(2) unfolding le_SPEC by auto
  have ok: "\<not> (\<exists>x\<in>X. f x = FAIL)" using step by fastforce
  show ?thesis unfolding X(1) bind.simps if_not_P[OF ok] SPEC_def less_eq_nres.simps
    using step by (auto split: nres.splits; fastforce)
qed
lemma if_le: "(b \<Longrightarrow> x \<le> m) \<Longrightarrow> (\<not> b \<Longrightarrow> y \<le> m) \<Longrightarrow> (if b then x else y) \<le> m"
  by simp
lemma let_le: "f x \<le> m \<Longrightarrow> (let y = x in f y) \<le> m" by simp
lemma case_option_le:
  "(x = None \<Longrightarrow> n \<le> m) \<Longrightarrow> (\<And>y. x = Some y \<Longrightarrow> s y \<le> m) \<Longrightarrow>
    (case x of None \<Rightarrow> n | Some y \<Rightarrow> s y) \<le> m"
  by (cases x) simp_all
lemma case_prod_le: "(\<And>a b. p = (a,b) \<Longrightarrow> f a b \<le> m) \<Longrightarrow> case_prod f p \<le> m"
  by (cases p) simp

text \<open>The inductive weakest precondition requires every successor to
  terminate, including for infinitely branching bodies. Intersect all valid
  postconditions to recover the result set.\<close>
inductive total :: "('s \<Rightarrow> bool) \<Rightarrow> ('s \<Rightarrow> bool) \<Rightarrow> ('s \<Rightarrow> 's nres) \<Rightarrow>
    ('s \<Rightarrow> bool) \<Rightarrow> 's \<Rightarrow> bool" for I b f P where
  exit_case: "I s \<Longrightarrow> \<not> b s \<Longrightarrow> P s \<Longrightarrow> total I b f P s"
| step: "I s \<Longrightarrow> b s \<Longrightarrow> f s = RES X \<Longrightarrow>
    (\<And>t. t \<in> X \<Longrightarrow> total I b f P t) \<Longrightarrow> total I b f P s"

definition WHILEIT where
  "WHILEIT I b f s = (if \<exists>P. total I b f P s
    then SPEC (\<lambda>t. \<forall>P. total I b f P s \<longrightarrow> P t) else FAIL)"
definition WHILET where "WHILET b f = WHILEIT (\<lambda>_. True) b f"

lemma WHILEIT_rule:
  assumes wf: "wf R" and init: "I s"
    and step: "\<And>s. I s \<Longrightarrow> b s \<Longrightarrow> f s \<le> SPEC (\<lambda>t. I t \<and> (t,s) \<in> R)"
    and exit_case: "\<And>s. I s \<Longrightarrow> \<not> b s \<Longrightarrow> P s"
  shows "WHILEIT I b f s \<le> SPEC P"
proof -
  have valid: "total I b f P s" using init
  proof (induct s rule: wf_induct_rule[OF wf])
    fix s assume ih: "\<And>t. (t,s) \<in> R \<Longrightarrow> I t \<Longrightarrow> total I b f P t" and i: "I s"
    show "total I b f P s"
    proof (cases "b s")
      case True
      obtain X where X: "f s = RES X" "\<forall>t\<in>X. I t \<and> (t,s) \<in> R"
        using step[OF i True] unfolding le_SPEC by auto
      show ?thesis by (rule total.step[where X=X]) (use i True X in \<open>auto intro: ih\<close>)
    next
      case False
      show ?thesis by (rule total.exit_case) (use i False in \<open>auto intro: exit_case\<close>)
    qed
  qed
  have "\<exists>Q. total I b f Q s" using valid by auto
  then show ?thesis using valid by (auto simp: WHILEIT_def SPEC_def)
qed

definition refines where "refines A c m \<longleftrightarrow> RETURN (A c) \<le> m"
lemma refinesD: "refines A c m \<Longrightarrow> m \<le> SPEC P \<Longrightarrow> P (A c)"
  unfolding refines_def by (drule (1) order_trans) simp

lemma WHILEIT_refine_tailrec:
  assumes eq: "\<And>c. loop c = (if bc c then loop (fc c) else c)"
    and guard: "\<And>c. I (A c) \<Longrightarrow> bc c = b (A c)"
    and body: "\<And>c. I (A c) \<Longrightarrow> b (A c) \<Longrightarrow> refines A (fc c) (f (A c))"
  shows "refines A (loop c) (WHILEIT I b f (A c))"
proof -
  have result: "P (A (loop c))" if "total I b f P s" "s = A c" for P s c
    using that
  proof (induction arbitrary: c rule: total.induct)
    case (exit_case s)
    then have "\<not> bc c" using guard[of c] by simp
    then have "loop c = c" using eq[of c] by simp
    with exit_case show ?case by simp
  next
    case (step s X)
    have i: "I (A c)" and g: "b (A c)" using step by simp_all
    have mem: "A (fc c) \<in> X" using body[OF i g] step.hyps(3) step.prems
      by (simp add: refines_def RETURN_def)
    have "loop c = loop (fc c)" using guard[OF i] g eq[of c] by simp
    then show ?case using step.IH[OF mem refl] by simp
  qed
  show ?thesis unfolding refines_def WHILEIT_def
    by (auto intro: result split: if_splits)
qed

section \<open>Structural proof rules\<close>

lemma ref_return: "A c = x \<Longrightarrow> refines A c (RETURN x)"
  by (simp add: refines_def)
lemma ref_assert: "refines B y (f ()) \<Longrightarrow> refines B y (ASSERT P >>= f)"
  by (cases P; cases "f ()") (simp_all add: refines_def ASSERT_def RETURN_def)
lemma ref_bind:
  assumes "refines A x m" "\<And>z. refines B (g z) (f (A z))"
  shows "refines B (Let x g) (m >>= f)"
proof (cases m)
  case FAIL then show ?thesis by (simp add: refines_def)
next
  case (RES X)
  have x: "A x \<in> X" using assms(1) by (simp add: RES refines_def RETURN_def)
  show ?thesis
  proof (cases "f (A x)")
    case FAIL
    hence "\<exists>z\<in>X. f z = FAIL" using x by auto
    then show ?thesis by (simp add: RES refines_def)
  next
    case (RES Y)
    have "B (g x) \<in> Y" using assms(2)[of x] by (simp add: RES refines_def RETURN_def)
    with RES x have "B (g x) \<in> (\<Union>z\<in>X. case f z of RES Z \<Rightarrow> Z | FAIL \<Rightarrow> {})"
      by (intro UN_I[of "A x"]) auto
    then show ?thesis using \<open>m = LNLRef.RES X\<close>
      by (simp add: refines_def RETURN_def Let_def split: if_splits)
  qed
qed
lemma ref_let:
  "A x = a \<Longrightarrow> (\<And>z. refines B (g z) (f (A z))) \<Longrightarrow> refines B (Let x g) (Let a f)"
  by (erule subst, simp add: Let_def)
lemma ref_if:
  "c = b \<Longrightarrow> refines A x m \<Longrightarrow> refines A y n \<Longrightarrow> refines A (if c then x else y) (if b then m else n)"
  by simp
lemma ref_prod:
  "map_prod A B p = q \<Longrightarrow> (\<And>x y. refines C (g x y) (f (A x) (B y))) \<Longrightarrow>
    refines C (case_prod g p) (case_prod f q)"
  by (erule subst, cases p, simp)
lemma ref_option:
  "map_option A p = q \<Longrightarrow> refines B x m \<Longrightarrow> (\<And>z. refines B (g z) (f (A z))) \<Longrightarrow>
    refines B (case_option x g p) (case_option m f q)"
  by (erule subst, cases p, simp_all)
lemma ref_loop:
  assumes eq: "\<And>c. loop c = (if bc c then loop (fc c) else c)"
    and init: "A c = x" and test: "\<And>c. bc c = b (A c)"
    and step: "\<And>c. refines A (fc c) (f (A c))"
  shows "refines A (loop c) (WHILEIT I b f x)"
  unfolding init[symmetric]
  by (rule WHILEIT_refine_tailrec[where bc=bc and fc=fc]) (rule eq, rule test, rule step)

definition mset_eq where "mset_eq xs ys \<longleftrightarrow> (\<forall>x. count_list xs x = count_list ys x)"
lemma mset_eq_refl [simp]: "mset_eq xs xs" by (simp add: mset_eq_def)
lemma mset_eq_trans: "mset_eq xs ys \<Longrightarrow> mset_eq ys zs \<Longrightarrow> mset_eq xs zs"
  by (simp add: mset_eq_def)
lemma count_update:
  "i < length xs \<Longrightarrow> count_list (xs[i := a]) x + (if xs ! i = x then 1 else 0)
    = count_list xs x + (if a = x then 1 else 0)"
proof (induction xs arbitrary: i)
  case Nil then show ?case by simp
next
  case (Cons y ys)
  show ?case
  proof (cases i)
    case 0 then show ?thesis by simp
  next
    case (Suc j)
    with Cons.prems have "j < length ys" by simp
    from Cons.IH[OF this] Suc show ?thesis by (simp split: if_splits)
  qed
qed

section \<open>The observable list model\<close>

definition lv_list where
  "lv_list v = take (unat (lin_u64_vec_len v)) (lin_u64_vec_data v)"
abbreviation lb_bytes where "lb_bytes \<equiv> buf_data"

lemma lv_list_full: "length (lin_u64_vec_data v) < 2^64 \<Longrightarrow> lv_list v = lin_u64_vec_data v"
  by (simp add: lv_list_def lin_u64_vec_len_def unat_of_nat)
lemma lv_length: "length (lv_list v) = unat (lin_u64_vec_len v)"
  by (simp add: lv_list_def lin_u64_vec_len_def unat_of_nat min_def)
lemma lv_bound: "length (lv_list v) < 2^64"
  by (simp add: lv_length lin_u64_vec_len_def unat_of_nat)

definition alen :: "'a list \<Rightarrow> u64" where "alen xs = of_nat (length xs)"
definition aset where "aset xs i a = xs[unat (i::u64) := a]"
definition aget :: "'a::zero list \<Rightarrow> u64 \<Rightarrow> 'a nres" where
  "aget xs i = ASSERT (unat i < length xs) >>= (\<lambda>_. RETURN (xs ! unat i))"
definition vec_alloc where "vec_alloc n = (if n = 0 \<or> uint (n::u64) > max_elements 8
    then None else Some ([]::u64 list))"
definition buf_alloc where "buf_alloc n = (if (n::u64) = 0 then None else Some ([]::u8 list))"

text \<open>Capacity is hidden by the abstraction. A push can succeed or leave
  the list unchanged. Only representable backing lists can have spare capacity.\<close>
definition apush where "apush xs x = SPEC (\<lambda>ys. ys = xs \<or> ys = xs @ [x])"

lemma vec_len: "lin_u64_vec_len v = alen (lv_list v)"
  by (simp add: alen_def lv_length)
lemma vec_set: "lv_list (lin_u64_vec_set v i x) = aset (lv_list v) i x"
  by (simp add: lv_list_def lin_u64_vec_set_def lin_u64_vec_len_def aset_def take_update_swap)
lemma vec_get: "refines id (lin_u64_vec_get v i) (aget (lv_list v) i)"
proof (cases "unat i < length (lv_list v)")
  case True
  hence "unat i < length (lin_u64_vec_data v)" "lv_list v ! unat i = lin_u64_vec_data v ! unat i"
    by (auto simp: lv_list_def)
  with True show ?thesis
    by (simp add: refines_def aget_def ASSERT_def RETURN_def lin_u64_vec_get_def read_at_def)
next
  case False then show ?thesis by (simp add: aget_def ASSERT_def refines_def)
qed
lemma vec_new: "map_option lv_list (lin_u64_vec_alloc n) = vec_alloc n"
  by (simp add: lin_u64_vec_alloc_def vec_alloc_def lv_list_def)
lemma vec_push: "refines lv_list (lin_u64_vec_push v x) (apush (lv_list v) x)"
proof (cases "length (lin_u64_vec_data v) < unat (lin_u64_vec_capacity v)")
  case True
  have "unat (lin_u64_vec_capacity v) < 2^64" using unsigned_less[of "lin_u64_vec_capacity v", where 'a=nat]
    by simp
  with True have h: "Suc (length (lin_u64_vec_data v)) < 2^64" by arith
  then show ?thesis using True
    by (simp add: refines_def apush_def lin_u64_vec_push_def lv_list_full)
next
  case False then show ?thesis by (simp add: refines_def apush_def lin_u64_vec_push_def)
qed

lemma buf_len: "lin_buf_len v = alen (lb_bytes v)" by (simp add: alen_def lin_buf_len_def)
lemma buf_set: "lb_bytes (lin_buf_set_byte v i x) = aset (lb_bytes v) i x"
  by (simp add: lin_buf_set_byte_def aset_def)
lemma buf_get: "refines id (lin_buf_get_byte v i) (aget (lb_bytes v) i)"
  by (simp add: refines_def aget_def ASSERT_def RETURN_def lin_buf_get_byte_def read_at_def
      split: if_splits)
lemma buf_new: "map_option lb_bytes (lin_buf_alloc n) = buf_alloc n"
  by (simp add: lin_buf_alloc_def buf_alloc_def)
lemma buf_push: "refines lb_bytes (lin_buf_push v x) (apush (lb_bytes v) x)"
  by (simp add: refines_def apush_def lin_buf_push_def append_bytes_def split: if_splits)

definition unfolds_loop where
  "unfolds_loop loop bc fc \<longleftrightarrow> (\<forall>c. loop c = (if bc c then loop (fc c) else c))"
lemma unfolds_loopI:
  "(\<And>s. l s = (if b s then l (f s) else s)) \<Longrightarrow> unfolds_loop l b f"
  unfolding unfolds_loop_def by (rule allI, assumption)
lemma ref_unfolds:
  "unfolds_loop l bc fc \<Longrightarrow> A c = x \<Longrightarrow> (\<And>s. bc s = b (A s)) \<Longrightarrow>
    (\<And>s. refines A (fc s) (f (A s))) \<Longrightarrow> refines A (l c) (WHILEIT I b f x)"
  by (rule ref_loop[where bc=bc and fc=fc]) (unfold unfolds_loop_def, erule spec, assumption+)

lemma ref_clean:
  "(\<And>x. free v x = x) \<Longrightarrow> refines A c m \<Longrightarrow> refines A (free v c) m"
  by simp

text \<open>Keep even an unrepresentable suffix for subrange proofs. The
  length operation, like alen, truncates modulo the word size. Clients
  using the entire slice can recover its natural length via slice_bound.\<close>

definition slice_list where "slice_list s = slice_data s"

lemma slice_bound: "length (slice_data s) < 2^64 \<Longrightarrow>
    unat (mut_u64_slice_len s) = length (slice_list s)"
  by (simp add: slice_list_def mut_u64_slice_len_def unat_of_nat)
lemma slice_len: "mut_u64_slice_len s = alen (slice_list s)"
  by (simp add: mut_u64_slice_len_def alen_def slice_list_def)
lemma slice_get: "refines id (mut_u64_slice_get s i) (aget (slice_list s) i)"
  by (simp add: refines_def aget_def ASSERT_def RETURN_def mut_u64_slice_get_def
      read_at_def slice_list_def split: if_splits)
lemma slice_set: "slice_list (mut_u64_slice_set s i x) = aset (slice_list s) i x"
  by (simp add: mut_u64_slice_set_def aset_def slice_list_def)

ML_file "LNLRef.ML"
setup \<open>LNLRef.add_type @{term lv_list} #> LNLRef.add_type @{term lb_bytes}\<close>

setup \<open>LNLRef.add_type @{term slice_list}\<close>

declare slice_len[lnlref_rule k] slice_get[lnlref_rule k k] slice_set[lnlref_rule d k k]
  u64_div_def[lnlref_rule k k]
  vec_len[lnlref_rule k] vec_get[lnlref_rule k k] vec_set[lnlref_rule d k k]
  vec_new[lnlref_rule k] vec_push[lnlref_rule d k] lin_u64_vec_free_then_eq[lnlref_rule free]
  buf_len[lnlref_rule k] buf_get[lnlref_rule k k] buf_set[lnlref_rule d k k]
  buf_new[lnlref_rule k] buf_push[lnlref_rule d k] lin_buf_free_then_eq[lnlref_rule free]
  u64_add_def[lnlref_rule k k] u64_sub_def[lnlref_rule k k] u64_mul_def[lnlref_rule k k]
  u64_lt_def[lnlref_rule k k] u64_le_def[lnlref_rule k k] u64_eq_def[lnlref_rule k k]
  u8_add_def[lnlref_rule k k] u8_sub_def[lnlref_rule k k] u8_mul_def[lnlref_rule k k]
  u8_lt_def[lnlref_rule k k] u8_le_def[lnlref_rule k k] u8_eq_def[lnlref_rule k k]

end
