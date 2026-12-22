import LambekX86Proof.ValFlatTemplatesBase

/-! Recover the checked slice of text for any instruction in a lowered
function, including jump relaxation and padding before loop headers. -/
namespace LambekX86Proof.Flat
open LambekBackend NativeLower
open _root_.X86 (Byte Instr)

variable {v : ElfView} {m : MSSAProg} {l : FlatLayout} {f : MSSAFunc}
  {p : NativePhysProg} {nf : NativeFunc} {g : FlatFunc} {text : Array Byte}

private theorem bindOk {α β} {x : Except String α} {k : α → Except String β} {b : β}
    (ok : (x >>= k) = .ok b) : ∃ a, x = .ok a ∧ k a = .ok b := by
  cases x with
  | error => contradiction
  | ok a => exact ⟨a,rfl,ok⟩

private theorem mapped {α β} {xs : List α} {ys : List β} {k : α → Except String β} {x}
    (ok : xs.mapM k = .ok ys) (mem : x ∈ xs) : ∃ y ∈ ys, k x = .ok y := by
  induction xs generalizing ys with
  | nil => contradiction
  | cons a xs ih =>
    rw [List.mapM_cons] at ok
    obtain ⟨y,first,more⟩ := bindOk ok
    obtain ⟨rest,tail,last⟩ := bindOk more
    cases Except.ok.inj last
    rcases List.mem_cons.mp mem with rfl | later
    · exact ⟨y,.head _,first⟩
    obtain ⟨b,hb,eq⟩ := ih tail later
    exact ⟨b,.tail _ hb,eq⟩

private theorem inZip {α β} (k : α → β) {xs : List α} {x} (mem : x ∈ xs) :
    (x,k x) ∈ xs.zip (xs.map k) := by
  induction mem with
  | head => exact .head _
  | tail _ _ ih => exact .tail _ ih

theorem loweredMember (lower : lowerProg m = .ok p) (mem : f ∈ m.funcs) :
    ∃ n ∈ p.funcs, function m (plan m).2 f (needs m.arch f.classes (RegAlloc.homes f) {} f.body)
      = .ok n := by
  unfold lowerProg at lower
  obtain ⟨fs,lowered,more⟩ := bindOk lower
  obtain ⟨n,here,hfn⟩ := mapped lowered (inZip _ mem)
  obtain ⟨ws,_,finish⟩ := bindOk more
  refine ⟨n,?_,hfn⟩
  have inside := List.mem_append_left ws here
  split at finish <;> try contradiction
  dsimp only at finish
  split at finish
  · obtain ⟨_,_,last⟩ := bindOk finish
    cases Except.ok.inj last
    exact List.mem_append_left _ inside
  · cases Except.ok.inj finish
    exact inside

theorem Placed.member {off fs gs} (placed : Placed v text off fs gs)
    (mem : nf ∈ fs) : ∃ g ∈ gs, g.native = nf := by
  induction placed with
  | done => contradiction
  | next here _ ih =>
    rcases List.mem_cons.mp mem with rfl | later
    · refine ⟨_,.head _,?_⟩
      unfold layoutFunc at here
      simp only [bind,pure,Option.bind_eq_some_iff,Option.some.injEq] at here
      obtain ⟨_,_,⟨_,_,_⟩,_,_,_,rfl⟩ := here
      rfl
    obtain ⟨b,hb,eq⟩ := ih later
    exact ⟨b,.tail _ hb,eq⟩

theorem checkedFunction (ok : checkFlatX86 v m = true) (eq : flatLayout v m = some l)
    (mem : f ∈ m.funcs) :
    ∃ g ∈ l.funcs, function m (plan m).2 f (needs .x86_64 f.classes (RegAlloc.homes f) {} f.body)
      = .ok g.native ∧ layoutFunc (v.textBytes.drop v.entryOff).toArray g.start g.native = some g ∧
      frameOK g.native = true ∧ ∀ s ∈ g.sites, Certified v l g s := by
  obtain ⟨p,lower,placed,_⟩ := flatLayout_placed eq
  obtain ⟨n,hn,code⟩ := loweredMember lower mem
  obtain ⟨b,hb,rfl⟩ := placed.member hn
  rw [(checkFlatX86_iff.mp ok).1] at code
  exact ⟨b,hb,code,(placed.lookup hb).2,
    (Bool.and_eq_true_iff.mp ((checkFlatX86_checked ok eq).2.2 _ hb)).1,
    fun _ hs => checkFlatX86_site ok eq hb hs⟩

abbrev Placement := List (BlockId × Nat) × List FlatSite × Nat

private def placeBlock (text : Array Byte) (b : NativeBlock) (s : Placement) :
    Option (ForInStep Placement) := do
  let (n,code) ← blockCode s.2.2 b
  let (off,rev) := place text s.2.2 s.2.1 (pad n ++ code)
  return .yield ((b.id,s.2.2+n)::s.1,rev,off)

def startOf (text : Array Byte) (off : Nat) (xs : Template) :=
  (place text off [] xs).1

/-- A slice describes every relaxed site at its exact byte offset. -/
def Slice (text : Array Byte) (sites : List FlatSite) (off : Nat) (xs : Template) : Prop :=
  ∀ pre n op post, xs = pre ++ (n,op)::post →
    let pos := startOf text off pre
    FlatSite.mk pos (siteLen text pos n op) op ∈ sites

private theorem placeStart (off : Nat) (rev : List FlatSite) (xs : Template) :
    (place text off rev xs).1 = startOf text off xs := by
  suffices ∀ rev', (place text off rev xs).1 = (place text off rev' xs).1 from this []
  induction xs generalizing off rev with
  | nil => intro; rfl
  | cons hd tail ih => intro; exact ih _ _ _

theorem placeAppend (off rev) (xs ys : Template) :
    place text off rev (xs ++ ys) =
      place text (startOf text off xs) (place text off rev xs).2 ys := by
  rw [← placeStart (text := text) off rev xs]
  exact List.foldl_append

private theorem placeKeeps (off rev) (xs : Template) :
    rev ⊆ (place text off rev xs).2 := by
  induction xs generalizing off rev with
  | nil => exact List.Subset.refl _
  | cons hd tail ih => exact fun _ h => ih _ _ (.tail _ h)

private theorem padLength (text : Array Byte) (off n : Nat) :
    startOf text off (pad n) = off+n := by
  induction n generalizing off with
  | zero => rfl
  | succ n ih =>
    change (place text (off+1) [_] (pad n)).1 = _
    rw [placeStart,ih]; omega

private theorem placedSlice {off rev xs sites}
    (keep : (place text off rev xs).2 ⊆ sites) : Slice text sites off xs := by
  intro pre n op post h
  subst xs
  apply keep
  rw [placeAppend]
  exact placeKeeps _ _ post (.head _)

private theorem blockPlacement {bs : List NativeBlock} {init out : Placement}
    (layout : forIn bs init (placeBlock text) = some out) :
    init.1 ⊆ out.1 ∧ init.2.1 ⊆ out.2.1 ∧ ∀ b ∈ bs, ∃ off n code,
      blockCode off b = some (n,code) ∧ (b.id,off+n) ∈ out.1 ∧
      Slice text out.2.1 (off+n) code ∧ Slice text out.2.1 off (pad n) := by
  induction bs generalizing init with
  | nil =>
    rw [List.forIn_nil] at layout
    cases layout
    exact ⟨List.Subset.refl _,List.Subset.refl _,by simp⟩
  | cons b bs ih =>
    rw [List.forIn_cons] at layout
    cases h : blockCode init.2.2 b with
    | none => simp [placeBlock,h] at layout
    | some pair =>
      obtain ⟨n,code⟩ := pair
      simp only [placeBlock,h,bind,Option.bind_some,pure] at layout
      obtain ⟨labels,kept,rest⟩ := ih layout
      refine ⟨fun _ h => labels (.tail _ h), List.Subset.trans (placeKeeps ..) kept,?_⟩
      intro block mem
      rcases List.mem_cons.mp mem with rfl | later
      · refine ⟨_,_,_,h,labels (.head _),?_,?_⟩
        · change (place text _ _ (pad n ++ code)).2 ⊆ _ at kept
          rw [placeAppend,padLength] at kept
          exact placedSlice kept
        · change (place text _ _ (pad n ++ code)).2 ⊆ _ at kept
          rw [placeAppend] at kept
          exact placedSlice (List.Subset.trans (placeKeeps _ _ code) kept)
      · exact rest block later

theorem Slice.mono {ss ts off xs} (h : Slice text ss off xs) (incl : ss ⊆ ts) :
    Slice text ts off xs := fun pre n op post eq => incl (h pre n op post eq)

theorem Slice.append {ss off xs ys} (h : Slice text ss off (xs ++ ys)) :
    Slice text ss off xs ∧ Slice text ss (startOf text off xs) ys := by
  constructor
  · intro pre n op post eq
    exact h pre n op (post ++ ys) (by rw [eq,List.append_assoc,List.cons_append])
  · intro pre n op post eq
    have mem := h (xs ++ pre) n op post (by rw [List.append_assoc,← eq])
    have same : startOf text off (xs ++ pre) = startOf text (startOf text off xs) pre := by
      unfold startOf
      rw [placeAppend,placeStart]
      rfl
    simp only [same] at mem
    exact mem

theorem layoutBlock {b} (layout : layoutFunc text g.start g.native = some g)
    (mem : b ∈ g.native.blocks) :
    ∃ off n code, blockCode off b = some (n,code) ∧ (b.id,off+n) ∈ g.labels ∧
      Slice text g.sites (off+n) code ∧ Slice text g.sites off (pad n) := by
  generalize hs : g.start = start at layout
  generalize hn : g.native = native at layout mem
  unfold layoutFunc at layout
  simp only [bind,pure,Option.bind_eq_some_iff,Option.some.injEq] at layout
  obtain ⟨_,_,⟨labels,rev,stop⟩,loop,_,_,last⟩ := layout
  have result : forIn native.blocks ([],[],start) (placeBlock text) =
      some (labels,rev,stop) := loop
  obtain ⟨off,n,code,eq,label,body,padding⟩ := (blockPlacement result).2.2 _ mem
  rw [← last]
  have sub : rev ⊆ (place text stop rev (pad (Phys.pad16 (stop-start)))).2.reverse :=
    fun _ h => List.mem_reverse.mpr (placeKeeps _ _ _ h)
  exact ⟨off,n,code,eq,List.mem_reverse.mpr label,body.mono sub,padding.mono sub⟩

private theorem instructionSlice {off ss is ts i}
    (layout : List.mapM template is = some ts) (mem : i ∈ is)
    (body : Slice text ss off ts.flatten) :
    ∃ pos code, template i = some code ∧ Slice text ss pos code := by
  induction is generalizing off ts with
  | nil => contradiction
  | cons j js ih =>
    rw [List.mapM_cons] at layout
    obtain ⟨code,first,more⟩ := Option.bind_eq_some_iff.mp layout
    obtain ⟨rest,tail,last⟩ := Option.bind_eq_some_iff.mp more
    cases last
    rw [List.flatten_cons] at body
    rcases List.mem_cons.mp mem with rfl | later
    · exact ⟨_,_,first,body.append.1⟩
    exact ih tail later body.append.2

theorem checkedTemplate {b i} (ok : checkFlatX86 v m = true) (eq : flatLayout v m = some l)
    (member : g ∈ l.funcs) (block : b ∈ g.native.blocks) (ins : i ∈ b.code) :
    ∃ pos code, template i = some code ∧
      Slice (v.textBytes.drop v.entryOff).toArray g.sites pos code ∧
      ∀ s ∈ g.sites, Certified v l g s := by
  obtain ⟨_,_,placed,_⟩ := flatLayout_placed eq
  obtain ⟨_,_,_,layout,_,body,_⟩ := layoutBlock (placed.lookup member).2 block
  simp only [blockCode,bind,pure,Option.bind_eq_some_iff,Option.some.injEq,Prod.mk.injEq] at layout
  obtain ⟨_,_,_,mapped,_,rfl⟩ := layout
  obtain ⟨pos,code,first,sl⟩ := instructionSlice mapped ins body
  exact ⟨pos,code,first,sl,fun _ hs => checkFlatX86_site ok eq member hs⟩

theorem Slice.fixed {off n i rest} (ok : checkFlatX86 v m = true)
    (eq : flatLayout v m = some l) (member : g ∈ l.funcs)
    (body : Slice text g.sites off ((n,.fixed i)::rest)) :
    RuntimeWP.At v off n i ∧ Slice text g.sites (off+n) rest := by
  have mem : FlatSite.mk off n (.fixed i) ∈ g.sites := by
    have h := body [] n (.fixed i) rest rfl
    simpa [startOf,place,siteLen] using h
  refine ⟨checkFlatX86_at ok eq member mem rfl,?_⟩
  have tail := Slice.append (xs := [(n,.fixed i)]) (ys := rest) body
  simpa [startOf,place,siteLen] using tail.2

end LambekX86Proof.Flat
