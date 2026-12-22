import LambekX86Proof.ValFlatAnchoredScoped

/-! A numbering context can be carried across an arbitrary lowering
subtree. The substitution need only fix actual register identifiers. -/
namespace LambekX86Proof.Flat.Stitch.Live
open LambekBackend RegAlloc LambekSpec

structure Seed where
  caps : Captures
  regions : List Nat
  locked : Bool
  depth : Nat
  acc : Array Point

def Seed.stamp (a : Seed) (p : Point) : Point :=
  {p with liveOut := fill a.caps p.liveOut, site := a.acc.size, regions := a.regions, depth := a.depth}

def Seed.input (a : Seed) (b : RegAlloc.Tree) := fill a.caps b.input

def Seed.number (a : Seed) (b : RegAlloc.Tree) :=
  numberTree a.caps a.regions a.locked a.depth a.acc b

def saved (f : MSSAFunc) (rs : List Nat) :=
  rs.reverse.flatMap fun i => (f.shrinkWrap.saves.lookup i).getD []

structure Seed.At (a : Seed) (m : MSSAProg) (f : MSSAFunc) (b : RegAlloc.Tree)
    (prior : List Nat) (site : Nat) : Prop where
  clear : Clear f.classes.size a.caps
  bounds : Sized f.classes.size b
  index : a.acc.size = site
  lt : ∀ j ∈ prior, j < site
  region : a.regions = prior ∨ a.regions = site :: prior
  pre : (a.number b).toList <+: liveness m.arch f

variable {a : Seed} {p : Point} {bs : List RegAlloc.Tree} {m : MSSAProg} {f : MSSAFunc}
  {prior : List Nat} {site x : Nat} {env : Captures} {xs ys : List Nat} {n : Nat}

theorem memThrough : x ∈ p.through ↔ x ∈ p.liveOut ∧ x ∉ p.defs := by
  simp [Point.through]

theorem memInput : x ∈ p.liveIn ↔ x ∈ p.uses ∨ x ∈ p.through := by
  rw [Point.liveIn,union,List.mem_eraseDups]

theorem Clear.mem (clear : Clear n env) (small : Ranged n xs)
    (hit : x ∈ xs) : x ∈ fill env xs := by
  exact member.mpr ⟨_,hit,by rw [resolve,clear _ (small _ hit)]; exact .head _⟩

theorem Seed.At.get (pos : a.At m f (.node p bs) prior site) :
    (liveness m.arch f)[site]? = some (a.stamp p) := by
  have pre := pos.pre
  rw [Seed.number,numberTree.eq_def] at pre
  obtain ⟨tail,seq⟩ := List.IsPrefix.trans (arms ..).1 pre
  rw [Array.toList_push,List.append_assoc,List.singleton_append] at seq
  rw [← seq, List.getElem?_append_right (by simp [pos.index])]
  simp only [Array.length_toList,pos.index,Nat.sub_self,List.getElem?_cons_zero]
  unfold Seed.stamp
  rw [pos.index]
  rfl

theorem Seed.At.input (pos : a.At m f (.node p bs) prior site) :
    (a.stamp p).liveIn ⊆ a.input (.node p bs) := by
  intro u h
  change u ∈ fill a.caps p.liveIn
  obtain ⟨sm,_⟩ := pos.bounds
  rcases memInput.mp h with uses|thru
  · exact member.mpr ⟨u,memInput.mpr (.inl uses),
      by rw [resolve,pos.clear _ (sm.uses _ uses)]; exact .head _⟩
  obtain ⟨out,ne⟩ := memThrough.mp thru
  obtain ⟨z,hit,hz⟩ := member.mp out
  have notDef : z ∉ p.defs := by
    intro defn
    rw [resolve,pos.clear _ (sm.defs _ defn),Option.getD_none,List.mem_singleton] at hz
    exact ne (hz.symm ▸ defn)
  exact member.mpr ⟨z,memInput.mpr (.inr (memThrough.mpr ⟨hit,notDef⟩)),hz⟩

theorem Seed.At.saves (pos : a.At m f (.node p bs) prior site)
    (sw : verifySW m = true) (mem : f ∈ m.funcs) :
    SW.savedAt f.shrinkWrap (a.stamp p) =
      saved f prior ++ (f.shrinkWrap.saves.lookup site).getD [] := by
  have eq : SW.savedAt f.shrinkWrap (a.stamp p) = saved f a.regions := rfl
  rw [eq]
  rcases pos.region with same|new
  · have ne : (a.stamp p).regions.head? ≠ some (a.stamp p).site := by
      intro bad
      change a.regions.head? = some a.acc.size at bad
      rw [same,pos.index] at bad
      exact Nat.lt_irrefl _ (pos.lt _ (List.mem_of_mem_head? (by rw [bad]; rfl)))
    have empty := noSave sw mem (List.mem_of_getElem? pos.get) ne
    change (f.shrinkWrap.saves.lookup a.acc.size).getD [] = [] at empty
    rw [pos.index] at empty
    rw [same,empty,List.append_nil]
  simp [saved,new]

end LambekX86Proof.Flat.Stitch.Live
