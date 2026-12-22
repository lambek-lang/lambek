import LambekX86Proof.ValFlatAnchoredLexical
import LambekX86Proof.ValFlatAnchoredLoopScript

namespace LambekX86Proof.Flat.Stitch
open LambekBackend RegAlloc Listing LambekSpec
open _root_.X86 _root_.X86.User _root_.X86.User.Linux RuntimeWP

variable {view : ElfView} {l : FlatLayout} {m : MSSAProg} {r : Run view l m}
  {fn : MSSAFunc} {fr : NativeLower.Frame} {f : FlatFunc} {mem : f ∈ l.funcs}
  {bs : List NativeBlock} {env : RegAlloc.Env} {labels : NativeLower.Scope}
  {seed : Live.Seed} {prior : List Nat} {s : MSSAState} {entry a : IntRegs}
  {map : HeapMap} {v : V} {sp i rank hops j key : Nat} {active : MSSAState → Post}
  {e b n : MSSAExpr} {ps : MPorts} {caps : Captures} {js : MSSAJoins} {loop : MSSALoop}

variable {xs : List Nat} {pt : Point} {id : Nat} {t : MSSACore}

def JumpForm (s : MSSAState) (xs : List Nat) (ps : MPorts) (e : MSSAExpr) (loop : MSSALoop) :=
  s.expr = .loop xs ps e ∧ loop = some (ps.map Prod.fst,e) ∨
  (∃ j, s.expr = .jmp j xs ∧ s.joins.find? j = some ((ps.map Prod.fst,e),loop)) ∨
  s.expr = .contLoop xs ∧ s.loopTarget = some (ps.map Prod.fst,e) ∧ loop = s.loopTarget

def Jumped (s : MSSAState) (xs : List Nat) (ps : MPorts) (e : MSSAExpr) (loop : MSSALoop)
    (t : MSSAState) :=
  ∃ vs regs, s.values xs = some vs ∧ RawMachine.bindVals s.regs (ps.map Prod.fst) vs = some regs ∧
    t = {s with regs,expr := e,loopTarget := loop}

theorem JumpForm.edge (form : JumpForm s xs ps e loop)
    (path : Reached view l m r.base s) (safe : Safe view l m r.base) (live : s.status = .running) :
    ∃ t, Edge m t s ∧ Jumped s xs ps e loop t := by
  have ctrl : ∀ i n, s.expr ≠ .step i n := by
    rcases form with ⟨eq,_⟩|⟨_,eq,_⟩|⟨eq,_⟩ <;> simp [eq]
  obtain ⟨_,core,ok,edge⟩ := path.control safe live ctrl
  have run : MSSACore.jump {s.toMSSACore with loopTarget := loop}
      (ps.map Prod.fst,e) xs = some core := by
    rcases form with ⟨eq,rfl⟩|⟨k,eq,find⟩|⟨eq,find,rfl⟩
    · rw [MSSACore.control,eq] at ok; exact ok
    · simp only [MSSACore.control,eq,find,bind,Option.bind_some] at ok; exact ok
    · simp only [MSSACore.control,eq,find,bind,Option.bind_some] at ok
      exact ok
  simp only [MSSACore.jump,bind,pure,Option.bind_eq_some_iff,Option.some.injEq] at run
  obtain ⟨vs,get,regs,bound,rfl⟩ := run
  exact ⟨_,edge,vs,regs,get,bound,rfl⟩

def Hop (r : Run view l m) (fn : MSSAFunc) (fr : NativeLower.Frame)
    (f : FlatFunc) (mem : f ∈ l.funcs) (bs : List NativeBlock)
    (prior regions liveIn : List Nat) (s : MSSAState) (i rank hops : Nat) (xs : List Nat) :=
  ∃ out off id ps e loop pt,
    JumpForm s xs ps e loop ∧
    pt ∈ liveness m.arch fn ∧ pt.uses = xs ∧
    xs.map (cls fn.classes) = ps.map Prod.snd ∧ pt.liveIn ⊆ liveIn ∧
    SW.savedAt fn.shrinkWrap pt = Live.saved fn prior ++ (fn.shrinkWrap.saves.lookup out.site).getD [] ∧
    SW.savedAt fn.shrinkWrap pt = Live.saved fn regions ∧
    Cursor (r.context f mem) bs out off i rank hops ∧
    EdgeCode (r.context f mem) fn fr bs out id xs ps ∧ CycleRoom m fn xs ps ∧
    Incoming r fn fr f mem bs regions s.joins id ps e loop pt.through

theorem Location.jump
    (loc : Location r fn fr f mem bs env labels seed prior (.jmp j xs) i rank hops)
    (lex : Lexical r fn fr f mem bs env labels seed prior s)
    (member : fn ∈ m.funcs) (expr : s.expr = .jmp j xs) :
    Hop r fn fr f mem bs prior seed.regions (seed.input (analyze env (.jmp j xs))) s i rank hops xs := by
  obtain ⟨c,out,off,ctx,pos,script,cursor⟩ := loc.source
  have here := pos.toAt
  simp only [analyze.eq_def] at here ⊢
  cases h : env.joins.get j with
  | none =>
    rw [h] at here
    cases here.bounds.1.valid
  | some dst =>
    rw [h] at here
    obtain ⟨id,e,back,lab,hit,dest⟩ := lex.here.getJoin h
    have cold := checkFlatX86_noAvx2 r.valid r.layout mem
    rw [loc.spec] at cold
    have code := Script.edge (ctx := r.context f mem) ctx loc.id cold here.get
      (.inl ⟨j,rfl,lab⟩) script
    refine ⟨out,off,id,dst.params,e,back,_,.inr (.inl ⟨j,expr,hit⟩),
      List.mem_of_getElem? here.get,rfl,?_,here.input,
      here.saves (checkFlatX86_sw r.valid) member,rfl,cursor,code,loc.budget.jump lab,?_⟩
    · rw [← lex.here.classes]; exact eq_of_beq here.bounds.1.valid
    rw [throughAll (by rfl)]
    exact dest

theorem Location.continueLoop
    (loc : Location r fn fr f mem bs env labels seed prior (.contLoop xs) i rank hops)
    (lex : Lexical r fn fr f mem bs env labels seed prior s)
    (member : fn ∈ m.funcs) (expr : s.expr = .contLoop xs) :
    Hop r fn fr f mem bs prior seed.regions (seed.input (analyze env (.contLoop xs))) s i rank hops xs := by
  obtain ⟨c,out,off,ctx,pos,script,cursor⟩ := loc.source
  have here := pos.toAt
  simp only [analyze.eq_def] at here ⊢
  cases h : env.back with
  | none =>
    rw [h] at here
    cases here.bounds.1.valid
  | some dst =>
    rw [h] at here
    obtain ⟨id,e,lab,hit,dest⟩ := lex.here.getBack h
    have cold := checkFlatX86_noAvx2 r.valid r.layout mem
    rw [loc.spec] at cold
    have code := Script.edge (ctx := r.context f mem) ctx loc.id cold here.get
      (.inr ⟨rfl,lab⟩) script
    refine ⟨out,off,id,dst.params,e,s.loopTarget,_,.inr (.inr ⟨expr,hit,rfl⟩),
      List.mem_of_getElem? here.get,rfl,?_,here.input,
      here.saves (checkFlatX86_sw r.valid) member,rfl,cursor,code,loc.budget.back lab,?_⟩
    · rw [← lex.here.classes]; exact eq_of_beq here.bounds.1.valid
    rw [throughAll (by rfl)]
    exact dest

end LambekX86Proof.Flat.Stitch
