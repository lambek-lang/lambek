theory Hello
  imports "LambekStd.LambekStd"
begin

section \<open>Hello World in Isabelle/HOL compiled via LambekIR\<close>

definition greeting :: ro_bytes where
  "greeting = ro_of_string (''Hello, world! (Isabelle/HOL)'' @ [CHR 0x0A])"

definition write_ro_stdout :: "ro_bytes \<Rightarrow> io_token \<Rightarrow> bool io_res" where
  "write_ro_stdout r t =
    (let n = ro_len r in
     case lin_buf_alloc n of
       None \<Rightarrow> IoRes False t
     | Some b \<Rightarrow>
         (case io_write_all_stdout (lin_buf_copy_from_ro b r 0 n) t of
            IoRes (d, ok) t' \<Rightarrow> IoRes (lin_buf_free_then d ok) t'))"

definition entry_hello :: "io_token \<Rightarrow> u64 io_res" where
  "entry_hello t =
    (case write_ro_stdout greeting t of
       IoRes ok t' \<Rightarrow> IoRes (if ok then 0 else 1) t')"

text \<open>Kernel-checked proofs (zero oracles, no \<open>eval\<close>).\<close>

lemma greeting_len: "ro_len greeting = 29"
  by (simp add: greeting_def ro_of_string_def ro_len_def)

lemma entry_hello_ok: "entry_hello IoTok = IoRes 0 IoTok"
  by (simp add: entry_hello_def write_ro_stdout_def greeting_len
      lin_buf_alloc_def lin_buf_copy_from_ro_def io_write_all_stdout_def)

export_code entry_hello
  in LambekIR module_name Hello file_prefix Hello

end
