(* Isabelle2026 Code_Thingol -> LambekIR v1. The proof and symbol checks run
   on the entire projected graph, including private definitions. *)
structure Code_Lambek =
struct

open Basic_Code_Symbol
open Code_Thingol

val baseline = Symtab.make_set (map fst (Theory.all_axioms_of @{theory}))

fun is_hol_type_arity prop =
  let
    fun is_tvar_type t =
      (case try Logic.dest_of_class t of
        SOME (TVar _, c) => c = \<^class>\<open>type\<close>
      | _ => false)
  in
    forall is_tvar_type (Logic.strip_imp_prems prop) andalso
    (case try Logic.dest_arity (Logic.strip_imp_concl prop) of
      SOME (_, _, c) => c = \<^class>\<open>type\<close>
    | NONE => false)
  end

fun audit_axioms thy =
  let
    val definitions = Defs.all_specifications_of (Theory.defs_of thy)
      |> maps (map_filter #def o snd) |> Symtab.make_set
    val typedefs = Name_Space.dest_table (#types (Type.rep_tsig (Sign.tsig_of thy)))
      |> maps (Typedef.get_info_global thy o fst)
      |> map (fn (info, _) => #axiom_name info) |> Symtab.make_set
    fun check (name, prop) =
      if exists (fn set => Symtab.defined set name) [baseline, definitions, typedefs]
         orelse is_hol_type_arity prop
      then () else error ("LambekIR: unapproved axiom " ^ quote name)
  in List.app check (Theory.all_axioms_of thy) end

val widths = ["u8", "u16", "u32", "u64"]
fun family prefix names = map (fn n => prefix ^ "_" ^ n) names
val word_ops =
  maps (fn w => family w
    (["add", "sub", "mul", "div", "mod", "and", "or", "xor", "complement",
      "shl", "shr", "eq", "lt", "le"] @ family "of" widths)) widths @
  ["clz32", "clz64", "ctz32", "ctz64", "popcnt32", "popcnt64",
   "bswap16", "bswap32", "bswap64", "bit_reverse", "select32", "select64",
   "umulhi64", "smulhi64"]
val arrays = ["lin_u16_buf", "lin_u32_buf", "lin_u64_buf"]
val vectors = ["lin_u32_vec", "lin_u64_vec"]
val common = ["alloc", "free", "free_then", "len"]
val growable = common @ ["cap", "spare", "clear", "reserve", "push"]
val std_ops =
  family "ro" ["empty", "len", "get_byte", "read_u16le", "read_u32le", "read_u64le",
    "slice", "of_u8_list", "of_u16_list", "of_u32_list", "of_string"] @
  family "lin_buf" (growable @ ["get_byte", "set_byte", "read_u16le", "read_u32le",
    "read_u64le", "write_u16le", "write_u32le", "write_u64le", "copy_from_ro",
    "extend_within", "to_ro_bytes"]) @
  maps (fn a => family a (common @ ["get", "set", "fill"])) arrays @
  maps (fn v => family v (growable @ ["truncate", "get", "set"])) vectors @
  family "mut_u64_slice" ["len", "get", "set"] @
  ["lin_u64_vec_with_mut_slice", "fork_join2_mut"] @
  family "sc" ["alloc", "fetch_add", "free", "free_then"] @
  family "io" ["mono_nanos", "error_code", "emit_u64", "read_fd", "write_fd",
    "read_all_stdin", "write_all_stdout"] @ ["fork_join2", "fork_join2_work"]
val builtins = Symtab.make_set
  (map (Long_Name.qualify "LambekWord") word_ops @
   map (Long_Name.qualify "LambekStd") std_ops)
val literals = Symtab.make_set ["Word.zero_word_inst.zero_word",
  "Word.one_word_inst.one_word", "Word.uminus_word_inst.uminus_word", "Word.of_int"]
val handles = Symtab.make_set (map (Long_Name.qualify "LambekStd")
  (arrays @ vectors @ ["mut_u64_slice", "ro_bytes", "lin_buf", "shared_counter", "io_token", "io_res"]))

fun approved (Constant c) = Symtab.defined builtins c orelse Symtab.defined literals c
  | approved (Type_Constructor t) = Symtab.defined handles t
  | approved _ = false

fun proof_of c (_, (SOME th, _)) = SOME th
  | proof_of c (_, (NONE, _)) =
      if Symtab.defined builtins c then NONE
      else error ("LambekIR: missing theorem for " ^ quote c)

fun proofs (_, NoStmt) = error "LambekIR: NoStmt"
  | proofs (Constant c, Fun ((_, raw), cong)) =
      let
        val proper = filter (snd o snd) raw
        val _ = if null proper then error ("LambekIR: code abort or no proper equations for " ^ quote c)
                else ()
      in the_list cong @ map_filter (proof_of c) raw end
  | proofs (_, Classinst {inst_params, superinst_params, ...}) =
      map (fst o snd) (inst_params @ superinst_params)
  | proofs _ = []

fun audit_proofs nodes =
  let
    val thms = maps proofs nodes
    val _ = Thm.consolidate thms
    val _ = if Thm_Deps.has_skip_proof thms then error "LambekIR: skipped proof" else ()
  in if null (Thm_Deps.all_oracles thms) then () else error "LambekIR: oracle dependency" end

(* Traverse omitted annotations, case primitives and NBE clauses here too. *)
fun audit_symbols check nodes =
  let
    val tyco = check o Type_Constructor
    val const = check o Constant
    val cls = check o Type_Class
    fun rel (r as (a, b)) = (cls a; cls b; check (Class_Relation r))
    fun inst (i as (t, c)) = (tyco t; cls c; check (Class_Instance i))
    fun typ (ITyVar _) = ()
      | typ (t `%% ts) = (tyco t; List.app typ ts)
    fun dict (Dict (rs, d)) = (List.app rel rs;
      case d of Dict_Var {class, ...} => cls class
        | Dict_Const (i, ds) => (inst i; List.app arg ds))
    and arg (t, ds) = (typ t; List.app dict ds)
    fun ref_const ({sym, typargs, dictss, dom, range, annotation}: const) =
      (check sym; List.app typ typargs; List.app (List.app dict) dictss;
       List.app typ dom; typ range; List.app typ (the_list annotation))
    fun term (IConst c) = ref_const c
      | term (IVar _) = ()
      | term (f `$ x) = (term f; term x)
      | term ((_, t) `|=> (b, r)) = (typ t; term b; typ r)
      | term (ICase {term = x, typ = t, clauses, primitive}) =
          (term x; typ t; List.app (fn (p, b) => (term p; term b)) clauses; term primitive)
    fun sorts vs = List.app (List.app cls o snd) vs
    fun param ((c, (k, _)), _) = (const c; ref_const k)
    fun stmt NoStmt = error "LambekIR: NoStmt"
      | stmt (Fun (((vs, t), eqs), _)) =
          (sorts vs; typ t; List.app (fn ((ps, b), _) => (List.app term ps; term b)) eqs)
      | stmt (Datatype (_, cs)) = List.app (fn ((c, _), ts) => (const c; List.app typ ts)) cs
      | stmt (Datatypecons t) = tyco t
      | stmt (Class (_, (rs, ps))) =
          (List.app rel rs; List.app (fn (c, t) => (const c; typ t)) ps)
      | stmt (Classrel r) = rel r
      | stmt (Classparam c) = cls c
      | stmt (Classinst {class, tyco, vs, superinsts, inst_params, superinst_params}) =
          (inst (tyco, class); sorts vs;
           List.app (fn (c, ds) => (inst (tyco, c); List.app arg ds)) superinsts;
           List.app param (inst_params @ superinst_params))
  in List.app (fn (sym, s) => (check sym; stmt s)) nodes end

fun escape #"\\" = "\\\\"
  | escape #"\"" = "\\\""
  | escape #"\n" = "\\n"
  | escape #"\r" = "\\r"
  | escape #"\t" = "\\t"
  | escape c = if Char.ord c >= 32 andalso Char.ord c < 127 then String.str c
               else error "LambekIR: non-ASCII or control character in name"
fun q s = "\"" ^ String.translate escape s ^ "\""
fun variable s = if String.isPrefix "'" s then error "LambekIR: leading prime in vname" else q s
fun group xs = "(" ^ space_implode " " xs ^ ")"
fun list f xs = group (map f xs)
fun node tag xs = group (tag :: xs)
fun relation (a, b) = group [q a, q b]
fun symbol (Constant c) = node "const" [q c]
  | symbol (Type_Constructor t) = node "tyco" [q t]
  | symbol (Type_Class c) = node "class" [q c]
  | symbol (Class_Relation (a, b)) = node "classrel" [q a, q b]
  | symbol (Class_Instance (t, c)) = node "classinst" [q c, q t]
  | symbol (Module m) = node "module" [q m]

fun typ (ITyVar v) = node "tvar" [variable v]
  | typ (t `%% ts) = node "tcon" [q t, list typ ts]
fun dict (Dict (rs, d)) = node "dict" [list relation rs, plain d]
and plain (Dict_Const ((t, c), ds)) = node "dconst" [q t, q c, list arg ds]
  | plain (Dict_Var {var, index, length, class, ...}) =
      node "dvar" [variable var, string_of_int index, string_of_int length, q class]
and arg (t, ds) = group [typ t, list dict ds]
fun constant ({sym = Constant c, typargs, dictss, dom, range, ...}: const) =
      node "const" [q c, list typ typargs, list (list dict) dictss, list typ dom, typ range]
  | constant _ = error "LambekIR: invalid constant symbol"
fun term (IConst c) = constant c
  | term (IVar NONE) = "(wild)"
  | term (IVar (SOME v)) = node "var" [variable v]
  | term (f `$ x) = node "app" [term f, term x]
  | term ((v, t) `|=> (b, r)) =
      node "abs" [case v of NONE => "none" | SOME x => node "some" [variable x],
        typ t, term b, typ r]
  | term (ICase {term = x, typ = t, clauses, ...}) =
      node "case" [term x, typ t, list (fn (p, b) => group [term p, term b]) clauses]

fun vars vs = list (fn (v, cs) => group [variable v, list q cs]) vs
fun ctor ((c, vs), ts) = group [q c, list variable vs, list typ ts]
fun param ((c, (k, n)), _) = group [q c, constant k, string_of_int n]
fun clause ((ps, b), _) = group [list term ps, term b]
fun decl (Constant c, Fun (((vs, t), eqs), _)) =
      node "fun" [q c, node "scheme" [vars vs, typ t],
        node "clauses" (map clause (filter (snd o snd) eqs))]
  | decl (Type_Constructor t, Datatype (vs, cs)) =
      node "datatype" [q t, list variable vs, list ctor cs]
  | decl (Constant c, Datatypecons t) = node "datatypecons" [q c, q t]
  | decl (Type_Class c, Class (v, (rs, ps))) =
      node "class" [q c, variable v, list relation rs, list (fn (p, t) => group [q p, typ t]) ps]
  | decl (Class_Relation r, Classrel _) = symbol (Class_Relation r)
  | decl (Constant c, Classparam k) = node "classparam" [q c, q k]
  | decl (Class_Instance _, Classinst {class, tyco, vs, superinsts, inst_params, superinst_params}) =
      node "classinst" [q class, q tyco, vars vs,
        node "super" [list (fn (c, ds) => group [q c, list arg ds]) superinsts],
        node "params" [list param inst_params], node "super_params" [list param superinst_params]]
  | decl _ = error "LambekIR: malformed statement"

fun serialize args ctxt {includes, class_syntax, tyco_syntax, const_syntax, identifiers = _, reserved_syms = _, module_name = _} program syms =
  let
    val _ = Code_Target.parse_args (Scan.succeed ()) args
    val _ = if null includes then () else error "LambekIR: code includes are forbidden"
    val thy = Proof_Context.theory_of ctxt
    val _ = audit_axioms thy
    val _ = List.app (fn (c, _) =>
      if is_some (const_syntax c) andalso not (approved (Constant c))
      then error ("LambekIR: missing or overridden symbol " ^ quote c) else ())
      (#constants (Consts.dest (Sign.consts_of thy)))
    val _ = List.app (fn (t, _) =>
      if is_some (tyco_syntax t) andalso not (approved (Type_Constructor t))
      then error ("LambekIR: missing or overridden symbol " ^ quote t) else ())
      (Name_Space.dest_table (#types (Type.rep_tsig (Sign.tsig_of thy))))
    val _ = List.app (fn cl =>
      if is_some (class_syntax cl)
      then error ("LambekIR: missing or overridden symbol " ^ quote cl) else ())
      (Graph.keys (Sorts.classes_of (Sign.classes_of thy)))
    val nodes = map fst (Code_Symbol.Graph.dest program)
    val _ = if null nodes then error "LambekIR: empty export" else ()
    fun overridden (Constant c) = is_some (const_syntax c)
      | overridden (Type_Constructor t) = is_some (tyco_syntax t)
      | overridden (Type_Class c) = is_some (class_syntax c)
      | overridden _ = false
    fun check sym =
      if approved sym orelse (Code_Symbol.Graph.defined program sym andalso not (overridden sym))
      then () else error ("LambekIR: missing or overridden symbol " ^ Code_Symbol.quote ctxt sym)
    val _ = List.app check syms
    val _ = audit_proofs nodes
    val _ = audit_symbols check nodes
    val content = cat_lines
      (["(thingol v1",
        "  (audit (isabelle \"Isabelle2026\") (axioms baseline_hol) (oracles none) (sorry false))",
        "  " ^ node "entries" (map symbol syms), "  (decls"] @
       map (fn n => "    " ^ decl n) (filter_out (is_case o snd) nodes) @ ["  ))"])
  in (Code_Target.Singleton ("thingol", Pretty.str content), SOME o symbol) end

val _ = Theory.setup (Code_Target.add_language ("LambekIR",
  {serializer = serialize, literals = Code_Target.the_literals @{context} Code_ML.target_SML,
   check = {env_var = "LAMBEK_EXTRACT",
     make_destination = fn p => Path.ext "thingol" (Path.append p (Path.basic "Generated_Code")),
     run_command = Code_Target.run_command_bash
       (fn _ => "\"$LAMBEK_EXTRACT\" --thingol Generated_Code.thingol --opt --out /dev/null")},
   evaluation_args = []}))

end
