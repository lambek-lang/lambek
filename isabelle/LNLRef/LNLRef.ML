(* Pure LNL synthesis. Every node builds a term and a proof tactic together.
   A context maps abstract names to concrete variables. Ownership is a set
   of variables, so two occurrences cannot silently share a destructive use. *)
structure LNLRef =
struct
structure Types = Theory_Data
(
  type T = term list
  val empty = []
  val merge = Library.merge (op aconv)
)
fun add_type a = Types.map (insert (op aconv) a)

structure Rules = Generic_Data
(
  type T = (string list * thm) list
  val empty = []
  val merge = Library.merge (eq_snd Thm.eq_thm_prop)
)
fun register ms = Thm.declaration_attribute (fn th =>
  Rules.map (cons (ms, th)))
val _ = Theory.setup (Attrib.setup @{binding lnlref_rule}
  (Scan.lift (Scan.repeat1 (Parse.name >> (fn m => if member (op =) ["k","d","free"] m then m else error "expected k, d or free"))) >> register)
  "linear operation modes, k borrows and d consumes")

val ty = fastype_of
fun app name xs T = list_comb (Const (name, map ty xs ---> T), xs)
fun parts th = (case HOLogic.dest_Trueprop (Thm.concl_of th) of
    Const (@{const_name refines}, _) $ _ $ c $ m => (c,m,true)
  | Const (@{const_name HOL.eq}, _) $ c $ a => (c,a,false)
  | t => raise TERM ("lnlref_rule expects equality or refines", [t]))
fun abstraction ctxt =
  let
    val types = Types.get (Proof_Context.theory_of ctxt)
    fun abs (T as Type (@{type_name prod}, [X,Y])) =
          let val a = abs X and b = abs Y
          in app @{const_name map_prod} [a,b]
               (T --> HOLogic.mk_prodT (range_type (ty a),range_type (ty b))) end
      | abs (T as Type (@{type_name option}, [X])) =
          let val a = abs X
          in app @{const_name map_option} [a]
               (T --> Type (@{type_name option}, [range_type (ty a)])) end
      | abs T = the_default (Const (@{const_name id}, T --> T))
          (find_first (fn f => domain_type (ty f) = T) types)
  in abs end
fun linear ctxt T = exists_subtype (fn U =>
  exists (fn a => domain_type (ty a) = U) (Types.get (Proof_Context.theory_of ctxt))) T

type proof = Proof.context -> tactic
fun rule th ctxt = resolve_tac ctxt [th] 1
fun prove th ps ctxt = EVERY (map (fn p => p ctxt) (rule th :: ps))
fun inst ctxt th xs = Drule.infer_instantiate ctxt
  (map (fn (n,t) => ((n,0),Thm.cterm_of ctxt t)) xs) th
fun basic ctxt ths = put_simpset HOL_basic_ss ctxt |> Simplifier.add_simps ths
val maps_simps = @{thms id_apply map_prod_simp option.map split_conv}
fun simplify ths ctxt = simp_tac (basic ctxt ths) 1

(* Only the refinement rule sees a tupled state. The tail-recursive
   worker accepts each leaf directly, including any scoped slice. *)
fun loop_def name captures xs fields pack guard step lthy =
  let
    val args = captures @ xs
    val T = ty fields
    val b = Binding.name name
    val f = Free (name, map ty args ---> T)
    fun tupled g = pack fields (list_comb (g,args))
    val rhs = app @{const_name If} [guard,betapply (tupled f,step),fields] T
    val eq = HOLogic.mk_Trueprop (HOLogic.mk_eq (list_comb (f,args),rhs))
    val ((loop,eq_th),ctxt) = Partial_Function.add_partial_function "tailrec"
      [(b,SOME (ty f),NoSyn)] ((Binding.empty,@{attributes [code]}),eq) lthy
    val l = tupled loop
    val pred = app @{const_name unfolds_loop}
      [l,pack fields guard,pack fields step] HOLogic.boolT
    val split = @{thms split_paired_all split_conv}
    val th = Goal.prove ctxt (map (fst o dest_Free) captures) [] (HOLogic.mk_Trueprop pred)
      (fn {context,...} =>
        rule @{thm unfolds_loopI} context THEN
        simplify split context THEN
        rule (Simplifier.simplify (basic context split) eq_th) context)
  in ((l, th RS @{thm ref_unfolds}),ctxt) end

fun synth ((binding,params),raw_spec) lthy =
  let
    val name = Binding.name_of binding
    val spec = Syntax.read_term lthy raw_spec
    val def = Proof_Context.get_thm lthy (fst (dest_Const spec) ^ "_def")
    val abs = abstraction lthy
    val lin = linear lthy
    val args = map (fn ((n,T),_) => Free (n,Syntax.read_typ lthy T)) params
    val modes = map snd params
    fun abstract x = abs (ty x) $ x
    fun variable x = Free (fst (dest_Free x),ty (abstract x))
    val target = list_comb (spec,map abstract args)
    val raw = list_comb (spec,map variable args)
    val _ = Thm.cterm_of lthy raw
    val body = Simplifier.rewrite (basic lthy [def,@{thm WHILET_def}]) (Thm.cterm_of lthy raw)
      |> Thm.rhs_of |> Thm.term_of
    val table = Rules.get (Context.Proof lthy)
    val equations = map_filter (fn (_,th) => if #3 (parts th) then NONE else SOME th) table
    val pure = simplify (maps_simps @ equations)
    val counter = Unsynchronized.ref 0
    fun fresh T = (counter := !counter + 1; Free ("lnlv" ^ string_of_int (!counter),T))
    val loops = Unsynchronized.ref 0
    val current = Unsynchronized.ref lthy
    fun fail t msg = error ("LNLRef " ^ name ^ ": " ^ msg ^ " at " ^ Syntax.string_of_term lthy t)
    val owned = filter (lin o ty) (map fst (filter (fn (_,m) => m = "d") (args ~~ modes)))
    val borrowed = filter (lin o ty) (subtract (op =) owned args)
    fun use m x used =
      if not (lin (ty x)) then used
      else if member (op =) used x then fail x "linear handle duplicated or used after move"
      else if m = "k" then used
      else if member (op =) borrowed x then fail x "cannot move a borrowed handle"
      else x :: used

    fun cleanup x (c,used,p) =
      let
        fun disposer (["free"],th) =
              let val (lhs,_,_) = parts th
                  val (Const (n,_),[v,_]) = strip_comb lhs
              in if ty v = ty x then SOME (n,th) else NONE end
          | disposer _ = NONE
        val (n,th) = (case get_first disposer table of SOME r => r
          | NONE => fail x "unconsumed handle without a registered disposer")
      in (app n [x,c] (ty c),x::used,fn ctxt => simplify [th] ctxt THEN p ctxt) end
    fun close xs (result as (_,used,_)) =
      let
        val locals = filter (lin o ty) xs
        val (c,u,p) = fold cleanup (subtract (op =) used locals) result
      in (c,subtract (op =) locals u,p) end
    fun join r1 r2 =
      let val (_,u,_) = r1 and (_,v,_) = r2
      in (fold cleanup (subtract (op =) u v) r1,fold cleanup (subtract (op =) v u) r2) end

    fun expr env used mode t =
      (case AList.lookup (op =) env t of
        SOME x => (x,use mode x used)
      | NONE => (case strip_comb t of
          (Const (@{const_name Pair},_),[a,b]) =>
            let val (x,u) = expr env used mode a
                val (y,v) = expr env u mode b
            in (HOLogic.mk_prod (x,y),v) end
        | (Const (@{const_name Some},_),[a]) =>
            let val (x,u) = expr env used mode a
            in (app @{const_name Some} [x] (Type (@{type_name option},[ty x])),u) end
        | (Const (n,_),_) =>
            if member (op =) [@{const_name zero_class.zero},@{const_name one_class.one},
                @{const_name numeral},@{const_name True},@{const_name False},@{const_name Unity},
                @{const_name None}] n then (t,used)
            else let val (c,u,_) = operation env used false t
                 in if mode = "k" andalso lin (ty c) then fail t "bind the owned result before borrowing"
                    else (c,u) end
        | _ => fail t "unbound or higher-order expression"))
    and operation env used monadic t =
      let
        val (head,xs) = strip_comb t
        fun candidate (ms,th) =
          let val (lhs,rhs,is_m) = parts th
          in if ms = ["free"] orelse monadic <> is_m orelse Term.head_of rhs <> head
                orelse length xs <> length ms then NONE
             else
               let
                 val call = if is_m orelse ty lhs <> ty rhs then lhs
                   else if exists (fn a => Term.head_of lhs = a)
                       (Types.get (Proof_Context.theory_of lthy)) orelse
                       member (op =) [@{const_name map_option},@{const_name map_prod}]
                         (fst (dest_Const (Term.head_of lhs))) then List.last (snd (strip_comb lhs)) else lhs
                 val impl = Term.head_of call
                 val (cs,u) = fold_map (fn (x,m) => fn us => expr env us m x) (xs ~~ ms) used
               in if binder_types (ty impl) = map ty cs then SOME (list_comb (impl,cs),u,th)
                  else NONE end
          end
      in case get_first candidate table of
           SOME r => r | NONE => fail t "no matching lnlref_rule"
      end

    fun extend xs env = map (fn x => (variable x,x)) xs @ env
    fun compile env used t =
      let
        fun binding_case monadic a f =
          let
            val (x,u,px) = if monadic then compile env used a
              else let val (x,u) = expr env used "d" a in (x,u,pure) end
            val z = fresh (ty x)
            val (y,v,py) = close [z] (compile (extend [z] env) u (betapply (f,variable z)))
            val th = inst lthy (if monadic then @{thm ref_bind} else @{thm ref_let}) [("A",abs (ty x))]
          in (app @{const_name Let} [x,lambda z y] (ty y),v,prove th [px,py]) end
      in case strip_comb t of
          (Const (@{const_name RETURN},_),[x]) =>
            let val (c,u) = expr env used "d" x in (c,u,prove @{thm ref_return} [pure]) end
        | (Const (@{const_name bind},_),[Const (@{const_name ASSERT},_) $ _,f]) =>
            let val (c,u,p) = compile env used (betapply (f,@{term "()"}))
            in (c,u,prove @{thm ref_assert} [p]) end
        | (Const (@{const_name bind},_),[a,f]) => binding_case true a f
        | (Const (@{const_name Let},_),[a,f]) => binding_case false a f
        | (Const (@{const_name If},_),[b,m,n]) =>
            let val (g,u) = expr env used "k" b
                val ((x,v,p),(y,_,q)) = join (compile env u m) (compile env u n)
            in (app @{const_name If} [g,x,y] (ty x),v,prove @{thm ref_if} [pure,p,q]) end
        | (Const (@{const_name case_prod},_),[f,a]) =>
            let val (c,u) = expr env used "d" a
                val (X,Y) = HOLogic.dest_prodT (ty c)
                val xs = [fresh X,fresh Y]
                val (d,v,p) = close xs (compile (extend xs env) u (Term.betapplys (f,map variable xs)))
                val th = inst lthy @{thm ref_prod} [("A",abs X),("B",abs Y)]
            in (HOLogic.mk_case_prod (fold_rev lambda xs d) $ c,v,prove th [pure,p]) end
        | (Const (@{const_name case_option},_),[m,f,a]) =>
            let val (c,u) = expr env used "d" a
                val Type (_,[X]) = ty c
                val z = fresh X
                val some = close [z] (compile (extend [z] env) u (betapply (f,variable z)))
                val ((x,v,p),(y,_,q)) = join (compile env u m) some
                val th = inst lthy @{thm ref_option} [("A",abs X)]
            in (app @{const_name case_option} [x,lambda z y,c] (ty x),v,prove th [pure,p,q]) end
        | (Const (@{const_name WHILEIT},_),[_,b,f,a]) => loop env used b f a
        | _ =>
            let val (c,u,th) = operation env used true t
            in (c,u,fn ctxt => pure ctxt THEN
                rule (Simplifier.simplify (basic ctxt (maps_simps @ equations)) th) ctxt) end
      end
    and loop env used b f a =
      let
        val _ = loops := !loops + 1
        val label = name ^ "_loop_" ^ string_of_int (!loops)
        val (init,u) = expr env used "d" a
        fun expand (Type (@{type_name prod},[X,Y])) = HOLogic.mk_prod (expand X,expand Y)
          | expand T = fresh T
        val fields = expand (ty init)
        fun leaves (Const (@{const_name Pair},_) $ x $ y) = leaves x @ leaves y
          | leaves x = [x]
        val xs = leaves fields
        fun pack (Const (@{const_name Pair},_) $ x $ y) d =
              HOLogic.mk_case_prod (pack x (pack y d))
          | pack v d = lambda v d
        fun apply_fields h =
          let val av = Term.subst_atomic (map (fn x => (x,variable x)) xs) fields
              fun reduce (Const (@{const_name case_prod},_) $ g $
                    (Const (@{const_name Pair},_) $ x $ y)) = reduce (Term.betapplys (g,[x,y]))
                | reduce t = t
          in reduce (betapply (h,av)) end
        val inner = extend xs env
        val (guard,_) = expr inner u "k" (apply_fields b)
        val (step,v,p) = close xs (compile inner u (apply_fields f))
        val _ = if v = u then () else fail f "move captured handle into the loop state"
        (* Nested workers are local constants here. Only lexical variables
           from the enclosing environment become parameters. *)
        val captures = map Free (Term.add_frees guard (Term.add_frees step []))
          |> filter (member (op =) (map snd env))
        val ((l,th),ctxt) = loop_def label captures xs fields pack guard step (!current)
        val _ = current := ctxt
        val split = @{thms split_paired_all} @ maps_simps
        (* Open just the state binders. A recursive simp on the concrete
           step would also open the tuple adapters of nested workers. *)
        val unzip = Conv.rewr_conv @{thm split_conv[THEN eq_reflection]}
        val unpack = fold (fn _ => fn cv => cv then_conv unzip) (tl xs) Conv.all_conv
        fun open_step c = Conv.arg_conv
          (Conv.arg1_conv unpack then_conv
           Conv.arg_conv (Simplifier.rewrite (basic c maps_simps)))
      in (l $ init,u,prove th [pure,simplify (split @ equations),
            fn c => simplify @{thms split_paired_all} c THEN
              CONVERSION (Conv.params_conv ~1 open_step c) 1 THEN p c]) end

    val (rhs,_,proof) = close owned (compile (extend args []) [] body)
    val ((impl,(_,impl_def)),ctxt) = Local_Theory.define ((binding,NoSyn),
      ((Thm.def_binding binding,[]),fold_rev lambda args rhs)) (!current)
    (* Thingol needs first-order clauses with the arguments on the left. *)
    val code_eq = Goal.prove ctxt (map (fst o dest_Free) args) []
      (HOLogic.mk_Trueprop (HOLogic.mk_eq (list_comb (impl,args),rhs)))
      (fn {context,...} => simplify [impl_def] context)
    val (_,ctxt) = Local_Theory.note
      ((Binding.suffix_name "_code" binding,@{attributes [code]}),[code_eq]) ctxt
    val goal = app @{const_name refines} [abs (ty rhs),list_comb (impl,args),target] HOLogic.boolT
    val th = Goal.prove ctxt (map (fst o dest_Free) args) [] (HOLogic.mk_Trueprop goal)
      (fn {context,...} => simplify [impl_def,def,@{thm WHILET_def}] context THEN proof context)
    val attr = Attrib.internal Position.none (K (register modes))
  in snd (Local_Theory.note ((Binding.suffix_name "_refine" binding,[attr]),[th]) ctxt) end

val param = Parse.name --| Parse.$$$ "::" -- Parse.typ --| Parse.$$$ "^" --
  (Parse.name >> (fn m => if m = "d" orelse m = "k" then m else error "expected ^d or ^k"))
val _ = Outer_Syntax.local_theory @{command_keyword lnlref_definition}
  "synthesize and prove a pure linear implementation"
  ((Parse.binding -- (Parse.$$$ "(" |-- Parse.enum1 "," param --| Parse.$$$ ")") --|
    Parse.$$$ "is" -- Parse.term) >> synth)
end
