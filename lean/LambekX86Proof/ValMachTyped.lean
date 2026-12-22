import LambekX86Proof.ValMachHeap

/-! Read back the source verifier context at a live program point. Only
in-scope names have a satisfaction obligation. -/
namespace LambekX86Proof.ValMach
open LambekSpec LambekBackend
open LambekBackend.ValMach (Ctx)

variable {p : Prog} {types : RawProgTypes} {r : RawState} {c : Ctx}

structure Typed (p : Prog) (r : RawState) (c : Ctx) (env : Verify.Env)
    (f : Func) (x : Verify.Ctx) : Prop where
  index : Verify.index p = some env
  func : p.lookupFunc? r.funcId = some f
  checked : ∃ y, Verify.verifyExpr env f x r.expr = some y
  trace : ∃ ft : FuncTypes, ft.toRaw = c.ft ∧ TypeReplay.CheckedExpr env f ft x r.expr
  values : ∀ i t, x.val i = some t → c.ft.valTy i = some t
  sat : ∃ pools log inst, ∀ i t, x.val i = some t →
    ∃ a, r.regs.find? i = some a ∧ ConcValSat p r.heap pools log inst t a

theorem Safe.typed (safe : Safe p types r) (run : r.status = .running)
    (table : types.get r.funcId = some c.ft) : ∃ env f x, Typed p r c env f x := by
  obtain ⟨ct,s,agree,ss,proj,wf⟩ := safe
  have running : s.status = .running := by
    rw [proj.status] at run
    cases h : s.status <;> rw [h] at run <;> first | rfl | cases run
  obtain ⟨t,get,live,_⟩ := ss.thread
  obtain ⟨env,g,idx,valid⟩ := wf.model running
  have rel := valid.threads _ (packLogExt_refl _) 0
  unfold ConcGhost.ThreadAt at rel
  rw [get] at rel
  cases ghost : g.threads.find? 0 <;> rw [ghost] at rel
  · cases rel
  cases rel with
  | some pair =>
    rename_i tg
    have body := pair.2.2.1.body
    unfold ThreadBodyWf at body
    rw [(live.ready running).1] at body
    obtain ⟨_,act,⟨ft',get',trace,verified⟩,_⟩ := body
    obtain ⟨ft,lookup,h⟩ := act.agreement
    unfold RawEquiv projectRawState at proj
    rw [get] at proj
    cases proj
    change types.get t.funcId = some c.ft at table
    rw [agree,lookup,Option.map_some,Option.some.injEq] at table
    have eq := Option.some.inj (get'.symm.trans lookup)
    subst ft'
    refine ⟨_,_,_,idx,act.func,verified,⟨_,table,trace⟩,?_,g.pools,g.log,tg.inst,?_⟩
    · rw [← table]
      exact h.values
    · intro i ty hit
      obtain ⟨a,ok,sat,_⟩ := act.regsSat i ty hit
      exact ⟨a,ok,sat⟩

theorem argType {x : Verify.Ctx} {xs ts} (ok : x.args xs ts = true) {i} (mem : i ∈ xs) :
    ∃ t, x.val i = some t := by
  induction xs generalizing ts with
  | nil => contradiction
  | cons j xs ih =>
    cases ts with
    | nil => simp [Verify.Ctx.args] at ok
    | cons t ts =>
      simp only [Verify.Ctx.args,List.length_cons,beq_iff_eq,Nat.succ.injEq,
        List.zip_cons_cons,List.all_cons,Bool.and_eq_true] at ok
      rcases List.mem_cons.mp mem with rfl|tail
      · exact ⟨t,of_decide_eq_true ok.2.1⟩
      exact ih (ts := ts) (by simp only [Verify.Ctx.args,Bool.and_eq_true,beq_iff_eq,ok.1,ok.2.2,
        and_self]) tail

theorem transferType {x : Verify.Ctx} {ps xs cs ws y}
    (ok : Verify.transfer x ps xs cs ws = some y) {i} (mem : i ∈ xs) :
    ∃ t, x.val i = some t := by
  obtain ⟨_,guardedArgs,_⟩ := option_bind_some ok
  exact argType (Bool.and_eq_true _ _ |>.mp (guarded guardedArgs)).2 mem

theorem retType {env f x xs cs ws} (typed : Typed p r c env f x)
    (pc : r.expr = .ret xs cs ws) {i} (mem : i ∈ xs) : ∃ t, x.val i = some t := by
  obtain ⟨_,ok⟩ := typed.checked
  rw [pc,Verify.verifyExpr] at ok
  obtain ⟨_,transfer,_⟩ := option_bind_some ok
  exact transferType transfer mem

def WordEnv (r : RawState) (v : Values) :=
  ∀ i a, r.regs.find? i = some a → mssaBits r.heap a = some (v i) ∨ a = .zeroSlot

theorem initialWords {args : List UInt64} {code start}
    (raw : initRawState p (args.map RawVal.word) code start = some r) :
    ∀ i a, r.regs.find? i = some a → a = .word (initialValues r i) := by
  unfold initRawState at raw
  iterate 3 obtain ⟨_,_,raw⟩ := option_bind_some raw
  obtain ⟨_,bound,raw⟩ := option_bind_some raw
  cases raw
  intro i a hit
  have word {xs : List VReg} {rs out : RegEnv} {ws : List UInt64}
      (ok : RawMachine.bindVals rs xs (ws.map RawVal.word) = some out)
      (here : out.find? i = some a) (prev : rs.find? i = some a → ∃ w, a = .word w) :
      ∃ w, a = .word w := by
    induction xs generalizing ws rs with
    | nil => cases ws <;> cases ok; exact prev here
    | cons j xs ih =>
      cases ws with
      | nil => contradiction
      | cons w ws =>
        apply ih (rs := rs.insert j (.word w)) (ws := ws) ok
        by_cases eq : i = j
        · rw [eq,SortedMap.find?_insert_same]
          exact fun h => ⟨_,(Option.some.inj h).symm⟩
        rw [SortedMap.find?_insert_ne _ _ eq]
        exact prev
  obtain ⟨w,rfl⟩ := word bound hit (by intro h; cases h)
  unfold initialValues
  rw [hit]
  rfl

structure Aliases (c : Ctx) (r : RawState) : Prop where
  copy : ∀ i, c.reg i = i ∨ ∃ w, r.regs.find? i = some (.word w) ∧
    r.regs.find? (c.reg i) = some (.word w)
  proof : ∀ i, r.regs.find? i = some .zeroSlot → c.runtime i = false

theorem Aliases.change {d : Ctx} {y : RawState} (h : Aliases c r)
    (al : d.aliases = c.aliases) (ft : d.ft = c.ft) (regs : y.regs = r.regs) : Aliases d y := by
  constructor
  · intro i
    simp only [Ctx.reg,al,regs]
    exact h.copy i
  · intro i
    simp only [Ctx.runtime,ft,regs]
    exact h.proof i

theorem WordEnv.read {v : Values} (h : WordEnv r v) {w i} (hit : r.regs.find? i = some (.word w)) :
    v i = w := by
  rcases h _ _ hit with eq|no
  · exact (Option.some.inj eq).symm
  cases no

theorem WordEnv.alias {v : Values} (h : WordEnv r v) (aliases : Aliases c r) (i : Nat) :
    v (c.reg i) = v i := by
  rcases aliases.copy i with eq|⟨w,left,right⟩
  · rw [eq]
  rw [h.read left,h.read right]

theorem runtimeSat {h pools log inst ty a}
    (ok : ConcValSat p h pools log inst ty a) (live : a ≠ .zeroSlot) :
    ty.isZeroSlot = false := by
  cases ty <;> first | rfl | (cases a <;> first | contradiction | cases ok)

theorem WordEnv.ret {env f x xs cs ws v} (h : WordEnv r v) (typed : Typed p r c env f x)
    (pc : r.expr = .ret xs cs ws) (aliases : Aliases c r) :
    Represents c v r xs := by
  obtain ⟨pools,log,inst,sat⟩ := typed.sat
  intro i mem a hit
  obtain ⟨t,ty⟩ := retType typed pc mem
  obtain ⟨b,get,ok⟩ := sat i t ty
  rw [hit] at get
  cases get
  rcases h i a hit with bits|rfl
  · have rt := runtimeSat ok (by intro eq; rw [eq] at bits; cases bits)
    simp only [represents,Ctx.runtime,typed.values i t ty,Option.any_some,rt,Bool.not_false,
      ↓reduceIte,h.alias aliases]
    exact bits
  simp [represents,aliases.proof i hit]

end LambekX86Proof.ValMach
