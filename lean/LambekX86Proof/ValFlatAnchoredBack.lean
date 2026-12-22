import LambekX86Proof.ValFlatAnchoredSuccessor

/-! On a back edge the formal loop key denotes precisely the through
set of the header. Extending the table preserves all earlier captures. -/
namespace LambekX86Proof.Flat.Stitch.Live
open LambekBackend RegAlloc LambekSpec

variable {a : Seed} {p : Point} {b : RegAlloc.Tree} {m : MSSAProg} {f : MSSAFunc}
  {prior xs ys : List Nat} {site x key : Nat} {env : RegAlloc.Env} {e : MSSAExpr}
  {caps : Captures} {ps : MPorts}

theorem extend (earlier : Ranged key xs) :
    x ∈ fill (caps.put key ys) xs ↔ x ∈ fill caps xs := by
  rw [member,member]
  constructor <;> rintro ⟨z,mem,hit⟩ <;> refine ⟨z,mem,?_⟩
  · rw [resolve,Verify.Table.get_put_ne _ _ (Nat.ne_of_lt (earlier _ mem))] at hit
    exact hit
  rw [resolve,Verify.Table.get_put_ne _ _ (Nat.ne_of_lt (earlier _ mem))]
  exact hit

theorem formal : x ∈ fill (caps.put key ys) [key] ↔ x ∈ ys := by
  simp [member,resolve,Verify.Table.get_put_same]

theorem header (incl : ys ⊆ fill caps (xs.erase key)) :
    fill (caps.put key ys) xs ⊆ fill caps (xs.erase key) := by
  intro u mem
  obtain ⟨z,h,hz⟩ := member.mp mem
  by_cases eq : z = key
  · subst z
    rw [resolve,Verify.Table.get_put_same,Option.getD_some] at hz
    exact incl hz
  rw [resolve,Verify.Table.get_put_ne _ _ eq] at hz
  exact member.mpr ⟨z,(List.mem_erase_of_ne eq).mpr h,hz⟩

def back (env : RegAlloc.Env) (ps : MPorts) : RegAlloc.Env :=
  {env with key := env.key+1, back := some ⟨ps,[env.key]⟩}

def Seed.loop (a : Seed) (p : Point) (key : Nat) : Seed :=
  ⟨a.caps.put key (a.stamp p).through,a.regions,true,a.depth+1,a.acc.push (a.stamp p)⟩

def loopPt (env : RegAlloc.Env) (xs : List Nat) (ps : MPorts) (b : RegAlloc.Tree) : Point :=
  let ds := ps.map Prod.fst
  { uses := xs, defs := ds, liveOut := b.input.erase env.key, moves := xs.zip ds
    loopKey := some env.key, closed := true
    valid := xs.map (cls env.cs) == ps.map Prod.snd }

theorem Here.loop (pos : Here a m f env (.loop xs ps e) prior site) :
    let b := analyze (back env ps) e
    let pt := loopPt env xs ps b
    let child := a.loop pt env.key
    a.At m f (.node pt [b]) prior site ∧
      child.input b ⊆ (a.stamp pt).liveOut ∧
      Here child m f (back env ps) e a.regions (site+1) := by
  have loc := pos.toAt
  rw [analyze.eq_def] at loc
  dsimp only
  refine ⟨loc,header (fun _ mem => (memThrough.mp mem).1),?_,pos.arch,pos.cold,
    Nat.le_succ_of_le pos.bound⟩
  refine ⟨loc.clear.put pos.bound,loc.bounds.2.1,by simp [Seed.loop,loc.index],
    loc.earlier,.inl rfl,?_⟩
  have pre := loc.pre
  rw [Seed.number,numberTree.eq_def] at pre
  simp only [Option.isSome_some,Bool.or_true,Bool.not_true,Bool.false_and,
    ↓reduceIte,numberArms] at pre
  exact pre

end LambekX86Proof.Flat.Stitch.Live
