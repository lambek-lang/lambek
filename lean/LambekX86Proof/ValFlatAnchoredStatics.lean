import LambekX86Proof.ValFlatAnchoredIndex

/-! The two static heap installers choose the same identities. Only base
addresses shift, since PIE images exclude absolute relocations. -/
namespace LambekX86Proof.Flat.Stitch.Statics
open LambekBackend LambekSpec

def shift (base : Nat) (b : AllocBlock) := {b with baseAddr := base+b.baseAddr}

structure Shift (base : Nat) (h g : RawHeap) : Prop where
  locs : g.staticLocs = h.staticLocs
  next : g.nextLoc = h.nextLoc
  blocks : g.blocks = h.blocks.map (shift base)

variable {h g u v : RawHeap} {base pos k : Nat} {ss : List StaticDecl} {w : WordWidth}
  {xs : List AllocBlock} {b : AllocBlock}

theorem shift_find :
    RawHeap.findBlock k (xs.map (shift base)) =
      (RawHeap.findBlock k xs).map (shift base) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons,RawHeap.findBlock,shift] at *
    split <;> first | rfl | exact ih

theorem Shift.get (rel : Shift base h g) (k : Nat) :
    g.getBlock k = (h.getBlock k).map (shift base) := by
  rw [RawHeap.getBlock,rel.blocks,shift_find]
  rfl

theorem shift_replace :
    RawHeap.replace (shift base b) (xs.map (shift base)) =
      (RawHeap.replace b xs).map (shift base) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.map_cons,RawHeap.replace,RawHeap.replace]
    change (if x.loc = b.loc then _ else _) = _
    split <;> simp only [List.map_cons,ih]

theorem Shift.reserve (rel : Shift base h g)
    (aligned : ∀ s ∈ ss, s.align ∣ base)
    (left : RawHeap.reserve w h pos ss = some u)
    (right : RawHeap.reserve w g (base+pos) ss = some v) : Shift base u v := by
  induction ss generalizing h g pos with
  | nil => cases left; cases right; exact rel
  | cons s ss ih =>
    simp only [RawHeap.reserve,bind,Option.bind_eq_some_iff] at left right
    obtain ⟨_,check,_,_,left⟩ := left
    obtain ⟨_,_,_,_,right⟩ := right
    simp [guard] at check
    have bias : (base + pos + (s.align - 1)) / s.align * s.align =
        base + (pos + (s.align - 1)) / s.align * s.align := by
      obtain ⟨q,eq⟩ := aligned s (.head _)
      rw [eq,Nat.add_assoc,Nat.add_comm (s.align*q),Nat.add_mul_div_left _ _ check.1,
        Nat.add_mul,Nat.mul_comm q,Nat.add_comm _ (s.align*q)]
    rw [bias,Nat.add_assoc base _ s.bytes.length] at right
    refine ih ?_ (fun _ hit => aligned _ (.tail _ hit)) left right
    obtain ⟨locs,next,blocks⟩ := rel
    constructor <;> simp only [locs,next,blocks,List.map_cons,shift]

theorem Shift.install (rel : Shift base h g)
    (plain : ∀ s ∈ ss, s.relocs = [])
    (left : RawHeap.install w h ss = some u)
    (right : RawHeap.install w g ss = some v) : Shift base u v := by
  induction ss generalizing h g with
  | nil => cases left; cases right; exact rel
  | cons s ss ih =>
    simp only [RawHeap.install,plain s (.head _),RawHeap.relocate,rel.locs,bind,
      Option.bind_eq_some_iff,Option.some.injEq] at left right
    obtain ⟨l,hit,x,get,_,rfl,left⟩ := left
    obtain ⟨j,find,y,look,_,rfl,right⟩ := right
    cases Option.some.inj (hit.symm.trans find)
    rw [rel.get,get,Option.map_some] at look
    cases look
    refine ih ?_ (fun _ hit => plain _ (.tail _ hit)) left right
    refine ⟨rfl,rel.next,?_⟩
    dsimp only
    rw [rel.blocks]
    exact shift_replace (base := base) (b := {x with bytes := s.bytes.map some})

theorem parts {p : Prog} {code} (run : RawHeap.initStaticHeap p code pos = some h) :
    (∃ temp, RawHeap.reserve p.wordWidth {codeAddrs := code} pos p.statics = some temp ∧
      RawHeap.install p.wordWidth temp p.statics = some h) ∧
      h.wellFormed p.wordWidth = true ∧ h.staticsOk p = true := by
  unfold RawHeap.initStaticHeap at run
  split at run <;> try contradiction
  rename_i g steps
  split at run <;> try contradiction
  rename_i ok
  cases run
  exact ⟨Option.bind_eq_some_iff.mp steps,ok⟩

theorem installBoth {p : Prog} {raw code}
    (aligned : ∀ s ∈ p.statics, s.align ∣ base)
    (mode : (base = 0 ∧ code = raw) ∨ ∀ s ∈ p.statics, s.relocs = [])
    (left : RawHeap.initStaticHeap p raw pos = some h)
    (right : RawHeap.initStaticHeap p code (base+pos) = some g) : Shift base h g := by
  rcases mode with ⟨rfl,rfl⟩|plain
  · rw [Nat.zero_add,left] at right
    cases right
    refine ⟨rfl,rfl,?_⟩
    have eq (x : AllocBlock) : shift 0 x = x := by simp [shift]
    generalize h.blocks = xs
    induction xs with
    | nil => rfl
    | cons b xs ih => rw [List.map_cons,eq,← ih]
  obtain ⟨_,l,i⟩ := (parts left).1
  obtain ⟨_,r,j⟩ := (parts right).1
  have empty : Shift base {codeAddrs := raw} {codeAddrs := code} := ⟨rfl,rfl,rfl⟩
  exact (empty.reserve aligned l r).install plain i j

end LambekX86Proof.Flat.Stitch.Statics
