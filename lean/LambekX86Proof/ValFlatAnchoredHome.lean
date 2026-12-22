import LambekX86Proof.ValFlatAnchoredStorage
import LambekX86Proof.ValFlatAnchoredSilent
import LambekX86Proof.ValFlatTemplatesMemEdge

/-! Resolve a permanent home to a physical register or byte offset.
Different simultaneously live names have different resolved homes. -/
namespace LambekX86Proof.Flat.Stitch.Copy
open LambekBackend NativeLower RegAlloc LambekSpec
open _root_.X86 _root_.X86.User _root_.X86.User.Linux RuntimeWP

variable {view : ElfView} {m : MSSAProg} {fn : MSSAFunc} {fr : Frame} {pt : Point}
  {low stop start limit stage n x y k : Nat} {s d : HomeSlot} {g : NativeReg}
  {xs ys : List Nat} {ps : MPorts} {slots : List CallSlot} {ms : List HomeMove}
  {c : Ctx} {out : Code} {a : IntRegs} {v : V} {z sp : U64} {fp : Footprint}
  {core : MSSACore} {q : RematRecipe}

inductive Home (fn : MSSAFunc) (fr : Frame) (x : Nat) : HomeSlot → Prop where
  | reg {r} (hit : (homes fn)[x]?.join = some (.reg r)) : Home fn fr x (.reg r)
  | mem {k w n} (hit : (homes fn)[x]?.join = some (.spill k .gpr w))
      (slot : fr.spills[k]? = some n) : Home fn fr x (.mem n)

theorem spill {i : Nat} (get : c.spill i = .ok n) : c.fr.spills[i]? = some n := by
  rw [Ctx.spill] at get
  split at get <;> try contradiction
  cases get; assumption

theorem Home.normal (h : Home fn fr x s) (ok : checkFlatX86 view m = true)
    (member : fn ∈ m.funcs) (bounds : Spill.Bank low stop fr.spills) : Normal low stop s := by
  cases h with
  | reg hit => exact Hint.located (x := x) ok member (by simp [regAt,hit])
  | mem _ slot => exact bounds.word _ _ slot

theorem Home.index (h : Home fn fr x s) (bank : Spill.Bank low stop fr.spills) :
    (homeSlot (homes fn) x).map (place bank).slot = some s := by
  cases h with
  | reg hit => simp [homeSlot,hit,Emb.slot]
  | mem hit slot => simp [homeSlot,hit,Emb.slot,place,slot]

theorem Home.diff (h : Home fn fr x s) (other : Home fn fr y d)
    (layout : SpillLayout fr) (apart : V4.separate (homes fn) x y = true) : s ≠ d := by
  cases h <;> cases other <;> try (intro eq; contradiction)
  · rename_i r a t b
    simp [V4.separate,a,b] at apart
    exact fun eq => apart (HomeSlot.reg.inj eq)
  rename_i i w n a p j u m b q
  simp [V4.separate,a,b] at apart
  intro eq
  have := layout i j n m p q apart
  cases eq
  omega

theorem Home.unambiguous (h : Home fn fr x s) (other : Home fn fr x d)
    (bank : Spill.Bank low stop fr.spills) : s = d :=
  Option.some.inj ((h.index bank).symm.trans (other.index bank))

theorem Home.relate (h : Home fn fr x s) (ok : checkFlatX86 view m = true)
    (member : fn ∈ m.funcs) (bank : Spill.Bank low stop fr.spills) (hi : sp.toNat+stop ≤ 2^47)
    {loc : AllocLoc} (hit : (homes fn)[x]?.join = some loc) :
    HomeRel fp v a core fr sp.toNat z loc ↔ Mem.Contains fp sp a v z (cell stage s) := by
  cases h with
  | @reg g get =>
    cases Option.some.inj (hit.symm.trans get)
    obtain ⟨_,rfl,_⟩ := Hint.located (x := x) (g := g) ok member (by simp [regAt,get])
    rfl
  | @mem i w off get slot =>
    cases Option.some.inj (hit.symm.trans get)
    change _ ↔ PointsTo _ _ _ .read (Mem.cellAddr sp off).toNat _
    rw [Mem.cellNat hi (bank.word i off slot).2]
    constructor
    · rintro ⟨n,find,held⟩
      cases Option.some.inj (find.symm.trans slot)
      exact held
    exact fun held => ⟨_,slot,held⟩

end LambekX86Proof.Flat.Stitch.Copy
