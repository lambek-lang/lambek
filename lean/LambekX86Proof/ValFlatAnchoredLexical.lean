import LambekX86Proof.ValFlatAnchoredLookup

namespace LambekX86Proof.Flat.Stitch
open LambekBackend RegAlloc Listing LambekSpec
open _root_.X86 _root_.X86.User _root_.X86.User.Linux RuntimeWP

variable {view : ElfView} {l : FlatLayout} {m : MSSAProg} {r : Run view l m}
  {fn : MSSAFunc} {fr : NativeLower.Frame} {f : FlatFunc} {mem : f ∈ l.funcs}
  {bs : List NativeBlock} {env : RegAlloc.Env} {labels : NativeLower.Scope}
  {seed : Live.Seed} {prior : List Nat} {s : MSSAState} {entry a : IntRegs}
  {map : HeapMap} {v : V} {sp i rank hops j key : Nat} {active : MSSAState → Post}
  {e b n : MSSAExpr} {ps : MPorts} {caps : Captures} {js : MSSAJoins} {loop : MSSALoop}

theorem Lex.classes (lex : Lex r fn fr f mem bs prior js env labels caps loop) :
    env.cs = fn.classes := by
  induction lex with
  | start => rfl
  | join _ _ _ _ _ _ _ ih | back _ _ _ _ ih => exact ih

structure Lexical (r : Run view l m) (fn : MSSAFunc) (fr : NativeLower.Frame)
    (f : FlatFunc) (mem : f ∈ l.funcs) (bs : List NativeBlock)
    (env : RegAlloc.Env) (labels : NativeLower.Scope) (seed : Live.Seed) (prior : List Nat)
    (s : MSSAState) : Prop where
  fresh : Fresh env s.expr
  region : seed.locked = true → seed.regions = prior
  targets : ∀ rs, (seed.locked = true → seed.regions = rs) →
    Lex r fn fr f mem bs rs s.joins env labels seed.caps s.loopTarget

theorem Lexical.here (cur : Lexical r fn fr f mem bs env labels seed prior s) :
    Lex r fn fr f mem bs seed.regions s.joins env labels seed.caps s.loopTarget :=
  cur.targets _ fun _ => rfl

theorem Lexical.next {child : Live.Seed} {t : MSSAState}
    (cur : Lexical r fn fr f mem bs env labels seed prior s)
    (fresh : Fresh env t.expr)
    (caps : child.caps = seed.caps)
    (eqLock : child.locked = seed.locked)
    (locked : seed.locked = true → child.regions = seed.regions ∧ child.locked = true)
    (joins : t.joins = s.joins) (back : t.loopTarget = s.loopTarget) :
    Lexical r fn fr f mem bs env labels child seed.regions t := by
  refine ⟨fresh,fun h => (locked (eqLock.symm.trans h)).1,?_⟩
  intro rs eq
  rw [joins,back,caps]
  exact cur.targets rs fun h => (locked h).1.symm.trans (eq (locked h).2)

theorem Lexical.enter {t : MSSAState}
    (lex : Lex r fn fr f mem bs prior t.joins env labels seed.caps t.loopTarget)
    (fresh : Fresh env t.expr) (locked : seed.locked = true) (region : seed.regions = prior) :
    Lexical r fn fr f mem bs env labels seed prior t := by
  refine ⟨fresh,fun _ => region,?_⟩
  intro rs eq
  rwa [← eq locked,region]

theorem Fresh.arm {q : MachCond} {es : List MSSAExpr} (cur : Fresh env (.branch q es))
    (hit : e ∈ es) : Fresh env e := by
  intro j mem
  apply cur
  rw [joinIds,MSSAExpr.joinIds]
  induction hit with
  | head => rw [MSSAExpr.joinIdsArms]; exact List.mem_append_left _ mem
  | tail _ _ ih => rw [MSSAExpr.joinIdsArms]; exact List.mem_append_right _ (ih (by
      intro i h
      rw [joinIds,MSSAExpr.joinIds] at h
      exact cur i (by rw [joinIds,MSSAExpr.joinIds,MSSAExpr.joinIdsArms]; exact List.mem_append_right _ h)))

end LambekX86Proof.Flat.Stitch
