import LambekX86Proof.ValFlatAnchoredLex

namespace LambekX86Proof.Flat.Stitch
open LambekBackend RegAlloc Listing LambekSpec
open _root_.X86 _root_.X86.User _root_.X86.User.Linux RuntimeWP

variable {view : ElfView} {l : FlatLayout} {m : MSSAProg} {r : Run view l m}
  {fn : MSSAFunc} {fr : NativeLower.Frame} {f : FlatFunc} {mem : f ∈ l.funcs}
  {bs : List NativeBlock} {env : RegAlloc.Env} {labels : NativeLower.Scope}
  {seed : Live.Seed} {prior : List Nat} {s : MSSAState} {entry a : IntRegs}
  {map : HeapMap} {v : V} {sp i rank hops j key : Nat} {active : MSSAState → Post}
  {e b n : MSSAExpr} {ps : MPorts} {caps : Captures} {js : MSSAJoins} {loop : MSSALoop}

variable {new : NativeLower.Scope} {dst : RegAlloc.Target}

theorem ScopeMatch.trans {a b c} (ab : ScopeMatch a b) (bc : ScopeMatch b c) :
    ScopeMatch a c := ⟨ab.1.trans bc.1,ab.2.trans bc.2⟩

theorem Lex.scope (lex : Lex r fn fr f mem bs prior js env labels caps loop)
    (same : ScopeMatch new labels) : Lex r fn fr f mem bs prior js env new caps loop := by
  cases lex with
  | start h => exact .start (ScopeMatch.trans same h)
  | join old fresh eq scope hit names dest =>
    exact .join old fresh eq (ScopeMatch.trans same scope) hit names dest
  | back old eq scope dest =>
    exact .back old (ScopeMatch.trans eq ⟨same.1.symm,same.2.symm⟩) (ScopeMatch.trans same scope) dest

def Incoming (r : Run view l m) (fn : MSSAFunc) (fr : NativeLower.Frame)
    (f : FlatFunc) (mem : f ∈ l.funcs) (bs : List NativeBlock) (prior : List Nat)
    (js : MSSAJoins) (id : Nat) (ps : MPorts) (e : MSSAExpr) (loop : MSSALoop)
    (xs : List Nat) : Prop :=
  ∃ env labels caps need, Lex r fn fr f mem bs prior js env labels caps loop ∧
    Landing r fn fr f mem bs env labels caps prior id ps e need ∧ need ⊆ xs

theorem Lex.getJoin (lex : Lex r fn fr f mem bs prior js env labels caps loop)
    (get : env.joins.get key = some dst) :
    ∃ id e back, labels.joins.get key = some (id,dst.params) ∧
      js.find? key = some ((dst.params.map Prod.fst,e),back) ∧
      Incoming r fn fr f mem bs prior js id dst.params e back (Live.fill caps dst.captures) := by
  induction lex with
  | start => simp [envFor,Live.nilGet] at get
  | @join env labels caps loop j id ps e bodyScope new old _ same scope hit _ dest ih =>
    change (env.joins.put j _).get key = _ at get
    have eq : new.joins = bodyScope.joins.put j (id,ps) := scope.1
    rw [eq]
    by_cases ne : key = j
    · subst key
      rw [Verify.Table.get_put_same] at get ⊢
      cases get
      exact ⟨id,e,loop,rfl,hit,_,_,_,_,old.scope same,dest,List.Subset.refl _⟩
    rw [Verify.Table.get_put_ne _ _ ne] at get ⊢
    rw [same.1]
    exact ih get
  | @back env labels caps loop id ps e bodyScope new need old _ scope _ ih =>
    obtain ⟨l,e,b,lab,hit,env',next,caps',need',rel,dest,sub⟩ := ih get
    have range := (old.targets.joins _ _ get).range
    exact ⟨_,_,_,by rw [scope.1]; exact lab,hit,_,_,_,_,rel,dest,
      fun _ h => (Live.extend range).mpr (sub h)⟩

theorem Lex.getBack (lex : Lex r fn fr f mem bs prior js env labels caps loop)
    (get : env.back = some dst) :
    ∃ id e, labels.back = some (id,dst.params) ∧ loop = some (dst.params.map Prod.fst,e) ∧
      Incoming r fn fr f mem bs prior js id dst.params e loop (Live.fill caps dst.captures) := by
  induction lex with
  | start => contradiction
  | join _ _ same scope _ _ _ ih =>
    rw [scope.2]
    dsimp only
    rw [same.2]
    exact ih get
  | @back env labels caps loop id ps e bodyScope new need old same scope dest _ =>
    cases Option.some.inj get
    exact ⟨id,e,scope.2,rfl,_,_,_,_,(.back old same scope dest : Lex r fn fr f mem bs prior js
      (Live.back env ps) new (caps.put env.key need) (some (ps.map Prod.fst,e))).scope same,
      dest,fun _ h => Live.formal.mpr h⟩

end LambekX86Proof.Flat.Stitch
