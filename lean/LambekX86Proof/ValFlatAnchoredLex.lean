import LambekX86Proof.ValFlatAnchoredLocation
import LambekX86Proof.ValFlatAnchoredSiteSave
import LambekX86Proof.ValFlatAnchoredFreeVars
import LambekX86Proof.ValFlatAnchoredBinder

/-! Lexical targets retain their definition environments. The MSSA map
may also hold stale bindings left by earlier loop iterations. -/
namespace LambekX86Proof.Flat.Stitch
open LambekBackend RegAlloc Listing LambekSpec
open _root_.X86 _root_.X86.User _root_.X86.User.Linux RuntimeWP

variable {view : ElfView} {l : FlatLayout} {m : MSSAProg} {r : Run view l m}
  {fn : MSSAFunc} {fr : NativeLower.Frame} {f : FlatFunc} {mem : f ∈ l.funcs}
  {bs : List NativeBlock} {env : RegAlloc.Env} {labels : NativeLower.Scope}
  {seed : Live.Seed} {prior : List Nat} {s : MSSAState} {entry a : IntRegs}
  {map : HeapMap} {v : V} {sp i rank hops j key : Nat} {active : MSSAState → Post}
  {e b n : MSSAExpr} {ps : MPorts} {caps : Captures} {js : MSSAJoins} {loop : MSSALoop}

def Fresh (env : RegAlloc.Env) (e : MSSAExpr) :=
  ∀ j ∈ joinIds e, env.joins.get j = none

structure Landing (r : Run view l m) (fn : MSSAFunc) (fr : NativeLower.Frame)
    (f : FlatFunc) (mem : f ∈ l.funcs) (bs : List NativeBlock)
    (env : RegAlloc.Env) (labels : NativeLower.Scope) (caps : Captures) (prior : List Nat)
    (id : Nat) (ps : MPorts) (e : MSSAExpr) (need : List Nat) : Prop where
  member : id ∈ bs.map NativeBlock.id
  fresh : Fresh env e
  bound : Defs.Bound fn (ps.map Prod.fst) []
  arrive : ∃ pt child, pt ∈ liveness m.arch fn ∧ pt.defs = ps.map Prod.fst ∧
      SW.savedAt fn.shrinkWrap pt = Live.saved fn prior ∧ pt.through ⊆ need ∧
      child.caps = caps ∧ child.locked = true ∧ child.regions = prior ∧
      child.input (analyze env e) ⊆ pt.liveOut ∧
      ∀ i rank hops, Trail (r.context f mem) bs id i rank hops →
        Location r fn fr f mem bs env labels child prior e i rank hops

abbrev ScopeMatch (a b : NativeLower.Scope) := a.joins = b.joins ∧ a.back = b.back

inductive Lex (r : Run view l m) (fn : MSSAFunc) (fr : NativeLower.Frame)
    (f : FlatFunc) (mem : f ∈ l.funcs) (bs : List NativeBlock) (prior : List Nat)
    (js : MSSAJoins) : RegAlloc.Env → NativeLower.Scope → Captures → MSSALoop → Prop
  | start {labels : _} (matchLabels : ScopeMatch labels {}) :
      Lex r fn fr f mem bs prior js (envFor m.arch fn) labels .nil none
  | join {env : RegAlloc.Env} {labels : NativeLower.Scope} {caps : Captures} {loop : MSSALoop}
      {j id : Nat} {ps : MPorts} {e : MSSAExpr} {bodyScope new : NativeLower.Scope}
      (parent : Lex r fn fr f mem bs prior js env labels caps loop)
      (fresh : env.joins.get j = none)
      (same : ScopeMatch bodyScope labels)
      (scope : ScopeMatch new {bodyScope with joins := bodyScope.joins.put j (id,ps)})
      (hit : js.find? j = some ((ps.map Prod.fst,e),loop))
      (names : Live.Names env.key (binder ps (analyze env e)).input)
      (dest : Landing r fn fr f mem bs env bodyScope caps prior id ps e
        (Live.fill caps (binder ps (analyze env e)).input)) :
      Lex r fn fr f mem bs prior js (Live.joinEnv env j ps e) new caps loop
  | back {env : RegAlloc.Env} {labels : NativeLower.Scope} {caps : Captures} {loop : MSSALoop}
      {id : Nat} {ps : MPorts} {e : MSSAExpr} {bodyScope new : NativeLower.Scope} {need : List Nat}
      (parent : Lex r fn fr f mem bs prior js env labels caps loop)
      (same : ScopeMatch bodyScope new)
      (scope : ScopeMatch new {labels with back := some (id,ps)})
      (dest : Landing r fn fr f mem bs (Live.back env ps) bodyScope (caps.put env.key need)
        prior id ps e need) :
      Lex r fn fr f mem bs prior js (Live.back env ps) new (caps.put env.key need)
        (some (ps.map Prod.fst,e))

theorem Lex.targets (lex : Lex r fn fr f mem bs prior js env labels caps loop) :
    Live.Targets env := by
  induction lex with
  | start => exact Live.Targets.initial ..
  | join _ _ _ _ _ names _ ih => exact ih.join names _ _
  | back _ _ _ _ ih => exact ih.more _

theorem Lex.insert (lex : Lex r fn fr f mem bs prior js env labels caps loop)
    (free : env.joins.get key = none) (val : MSSATarget × MSSALoop) :
    Lex r fn fr f mem bs prior (js.insert key val) env labels caps loop := by
  induction lex with
  | start h => exact .start h
  | back _ same scope dest ih => exact .back (ih free) same scope dest
  | @join env labels caps loop j id ps e bodyScope new _ fresh same scope hit names dest ih =>
    rw [Live.joinEnv] at free
    dsimp only at free
    have ne : key ≠ j := by
      rintro rfl
      rw [Verify.Table.get_put_same] at free
      contradiction
    rw [Verify.Table.get_put_ne _ _ ne] at free
    exact .join (ih free) fresh same scope
      (by rw [SortedMap.find?_insert_ne _ _ (Ne.symm ne),hit]) names dest

end LambekX86Proof.Flat.Stitch
