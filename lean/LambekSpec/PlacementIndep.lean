import LambekSpec.ConcStateWf

namespace LambekSpec
open Verify

namespace Placement

variable {α β γ δ : Type} {R : α → β → Prop} {S : γ → δ → Prop}

theorem bind {x : Option α} {y : Option β} (rel : Option.Rel R x y)
    {f : α → Option γ} {g : β → Option δ}
    (k : ∀ a b, R a b → Option.Rel S (f a) (g b)) :
    Option.Rel S (x >>= f) (y >>= g) := by
  cases rel with
  | none => exact .none
  | some h => exact k _ _ h

theorem same {x : Option α} {f : α → Option γ} {g : α → Option δ}
    (k : ∀ a, x = some a → Option.Rel S (f a) (g a)) :
    Option.Rel S (x >>= f) (x >>= g) := by
  cases x with
  | none => exact .none
  | some a => exact k a rfl

theorem rewriteBind {x y : Option α} (e : x = y) {f : α → Option γ} {g : α → Option δ}
    (k : ∀ a, x = some a → Option.Rel S (f a) (g a)) :
    Option.Rel S (x >>= f) (y >>= g) := by subst y; exact same k

structure Block (a b : AllocBlock) : Prop where
  loc : a.loc = b.loc
  size : a.size = b.size
  align : a.align = b.align
  static : a.isStatic = b.isStatic
  stack : a.isStack = b.isStack
  alive : a.alive = b.alive
  length : a.bytes.length = b.bytes.length

structure Shape (h g : RawHeap) : Prop where
  next : h.nextLoc = g.nextLoc
  statics : h.staticLocs = g.staticLocs
  code : h.codeAddrs = g.codeAddrs
  blocks : ListMatches Block h.blocks g.blocks

variable {h g : RawHeap} {a b : AllocBlock}
variable {ww : WordWidth}

private theorem lookupBlocks {xs ys} (rel : ListMatches Block xs ys) (l) :
    Option.Rel Block (RawHeap.findBlock l xs) (RawHeap.findBlock l ys) := by
  induction xs generalizing ys with
  | nil => cases ys <;> first | exact .none | cases rel
  | cons x xs ih =>
    cases ys with
    | nil => cases rel
    | cons y ys =>
      obtain ⟨step,rest⟩ := rel
      change Option.Rel Block (if x.loc = l then some x else _) (if y.loc = l then some y else _)
      rw [step.loc]
      split
      · exact .some step
      · exact ih rest

theorem Shape.lookup (rel : Shape h g) (l) :
    Option.Rel Block (h.getBlock l) (g.getBlock l) := lookupBlocks rel.blocks l

private theorem replace {xs ys} (rel : ListMatches Block xs ys) (ab : Block a b) :
    ListMatches Block (RawHeap.replace a xs) (RawHeap.replace b ys) := by
  induction xs generalizing ys with
  | nil => cases ys <;> first | trivial | cases rel
  | cons x xs ih =>
    cases ys with
    | nil => cases rel
    | cons y ys =>
      obtain ⟨step,rest⟩ := rel
      change ListMatches Block (if x.loc = a.loc then a::xs else x::_)
        (if y.loc = b.loc then b::ys else y::_)
      rw [step.loc,ab.loc]
      split
      · exact ⟨ab,rest⟩
      · exact ⟨step,ih rest⟩

private abbrev reserve := RawHeap.reserve
private abbrev install := RawHeap.install
private abbrev relocate := RawHeap.relocate

private theorem reserveShape {ss h' g' start start'} (rel : Shape h g)
    (x : reserve ww h start ss = some h') (y : reserve ww g start' ss = some g') :
    Shape h' g' := by
  induction ss generalizing h g start start' with
  | nil => cases x; cases y; exact rel
  | cons s ss ih =>
    obtain ⟨_,_,u⟩ := option_bind_some x
    obtain ⟨_,_,u⟩ := option_bind_some u
    obtain ⟨_,_,v⟩ := option_bind_some y
    obtain ⟨_,_,v⟩ := option_bind_some v
    refine ih ?_ u v
    exact ⟨congrArg Nat.succ rel.next,by dsimp; rw [rel.next,rel.statics],rel.code,
      ⟨rel.next,rfl,rfl,rfl,rfl,rfl,rfl⟩,rel.blocks⟩

/-- A pointer byte retains its source slot and little-endian index, even
when its concrete value happens to agree in the two placements. -/
inductive ByteVal where
  | raw (b : UInt8)
  | ptrByte (v : RawVal) (k : Nat)
deriving DecidableEq, Repr

inductive RealizesByte (ww : WordWidth) (h : RawHeap) : ByteVal → UInt8 → Prop where
  | raw (b : UInt8) : RealizesByte ww h (.raw b) b
  | null {k} : k < ww.byteWidth → RealizesByte ww h (.ptrByte (.word 0) k) 0
  | ptr {l o k : Nat} {b : AllocBlock} {x : UInt8} : h.getBlock l = some b → o < b.size →
      b.baseAddr + o < ww.maxAddr →
      (encodeBytesNat ww.byteWidth (b.baseAddr + o))[k]? = some x →
      RealizesByte ww h (.ptrByte (.ptr l o) k) x

def RealizesBytes (ww : WordWidth) (h : RawHeap) (abs : List ByteVal) (bs : List UInt8) : Prop :=
  ListMatches (RealizesByte ww h) abs bs

abbrev ByteMap := SortedMap (Loc × Nat) ByteVal

def cell (h : RawHeap) (l i : Nat) : Option UInt8 :=
  (h.getBlock l).bind fun b => b.bytes[i]?.join

/-- Missing keys correspond exactly to absent or uninitialized bytes. -/
def RealizesHeap (ww : WordWidth) (h : RawHeap) (abs : ByteMap) : Prop :=
  ∀ l i, Option.Rel (RealizesByte ww h) (abs.find? (l,i)) (cell h l i)

def RealizesMsgs (ww : WordWidth) (h : RawHeap) (abs : List (List ByteVal)) (ms : List MemMsg) : Prop :=
  ListMatches (fun ds m => RealizesBytes ww h ds m.bytes) abs ms

def ViewSim (ww : WordWidth) (s t : ViewHeap) : Prop :=
  ∃ rawAbs msgAbs, RealizesHeap ww s.raw rawAbs ∧ RealizesHeap ww t.raw rawAbs ∧
    RealizesMsgs ww s.raw msgAbs s.msgs ∧ RealizesMsgs ww t.raw msgAbs t.msgs

namespace Provenance

variable {ds es : List ByteVal} {xs ys : List UInt8} {l o : Nat} {m : ByteMap}

theorem indexed : RealizesBytes ww h ds xs ↔
    ∀ i : Nat, Option.Rel (RealizesByte ww h) ds[i]? xs[i]? := by
  induction ds generalizing xs with
  | nil =>
    cases xs with
    | nil => exact ⟨fun _ _ => .none,fun _ => trivial⟩
    | cons => exact ⟨fun h => False.elim h,fun f => by cases f 0⟩
  | cons d ds ih =>
    cases xs with
    | nil => exact ⟨fun h => False.elim h,fun f => by cases f 0⟩
    | cons x xs =>
      constructor
      · rintro ⟨hd,tl⟩ (_|i)
        · exact .some hd
        · exact ih.mp tl i
      · intro f
        have hd := f 0
        rw [List.getElem?_cons_zero,List.getElem?_cons_zero] at hd
        obtain ⟨yes⟩ := hd
        exact ⟨yes,ih.mpr (fun i => f (i+1))⟩

theorem length (a : RealizesBytes ww h ds xs) : ds.length = xs.length := by
  induction ds generalizing xs with
  | nil => cases xs <;> first | rfl | cases a
  | cons d ds ih =>
    cases xs with
    | nil => cases a
    | cons => exact congrArg Nat.succ (ih a.2)

theorem append (a : RealizesBytes ww h ds xs) (b : RealizesBytes ww h es ys) :
    RealizesBytes ww h (ds ++ es) (xs ++ ys) := by
  induction ds generalizing xs with
  | nil => cases xs <;> first | exact b | cases a
  | cons d ds ih =>
    cases xs with
    | nil => cases a
    | cons => exact ⟨a.1,ih a.2⟩

theorem splice (a : RealizesBytes ww h ds xs) (b : RealizesBytes ww h es ys) (i j : Nat) :
    RealizesBytes ww h (ds.take i ++ es ++ ds.drop j) (xs.take i ++ ys ++ xs.drop j) := by
  refine append (append (indexed.mpr ?_) b) (indexed.mpr ?_)
  · intro k
    rw [List.getElem?_take,List.getElem?_take]
    split
    · exact indexed.mp a k
    exact .none
  · intro k
    rw [List.getElem?_drop,List.getElem?_drop]
    exact indexed.mp a _

theorem plain (h : RawHeap) (xs : List UInt8) : RealizesBytes ww h (xs.map .raw) xs := by
  induction xs with
  | nil => trivial
  | cons _ _ ih => exact ⟨.raw _,ih⟩

def pointer (ww : WordWidth) (v : RawVal) := (List.range ww.byteWidth).map (ByteVal.ptrByte v)

theorem ptr (get : h.getBlock l = some a) (lt : o < a.size)
    (bound : a.baseAddr + o < ww.maxAddr) :
    RealizesBytes ww h (pointer ww (.ptr l o)) (encodeBytesNat ww.byteWidth (a.baseAddr+o)) := by
  apply indexed.mpr
  intro i
  unfold pointer
  by_cases hi : i < ww.byteWidth
  · rw [List.getElem?_map,List.getElem?_range hi]
    have eq := List.getElem?_eq_getElem (l := encodeBytesNat ww.byteWidth (a.baseAddr+o))
      (i := i) (by rw [encodeBytesNat_length]; exact hi)
    rw [eq]
    exact .some (.ptr get lt bound eq)
  rw [List.getElem?_eq_none (by rw [List.length_map,List.length_range]; exact Nat.le_of_not_lt hi),
      List.getElem?_eq_none (by rw [encodeBytesNat_length]; exact Nat.le_of_not_lt hi)]
  exact .none

theorem null (h : RawHeap) : RealizesBytes ww h (pointer ww (.word 0)) (encodeWidth ww.intWidth 0) := by
  have zero (n : Nat) : encodeBytesNat n 0 = List.replicate n 0 := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [encodeBytesNat,Nat.zero_div,ih,List.replicate_succ]
      rfl
  change RealizesBytes ww h _ (encodeBytesNat ww.byteWidth 0)
  rw [zero]
  apply indexed.mpr
  intro i
  unfold pointer
  rw [List.getElem?_map,List.getElem?_replicate]
  split
  · rename_i hi
    rw [List.getElem?_range hi]
    exact .some (.null hi)
  · rename_i hi
    rw [List.getElem?_eq_none (by rw [List.length_range]; exact Nat.le_of_not_lt hi)]
    exact .none

/-- Addresses survive both deallocation and every subsequent allocation. -/
def Stable (h g : RawHeap) :=
  ∀ k a, h.getBlock k = some a → ∃ b, g.getBlock k = some b ∧
    b.baseAddr = a.baseAddr ∧ b.size = a.size

theorem Stable.byte (st : Stable h g) {d x} (a : RealizesByte ww h d x) : RealizesByte ww g d x := by
  cases a with
  | raw => exact .raw _
  | null k => exact .null k
  | ptr get lt bound eq =>
    obtain ⟨b,hit,base,size⟩ := st _ _ get
    exact .ptr hit (size.symm ▸ lt) (by rw [base]; exact bound) (by rw [base]; exact eq)

theorem Stable.opt (st : Stable h g) {d x} (a : Option.Rel (RealizesByte ww h) d x) :
    Option.Rel (RealizesByte ww g) d x := by
  cases a with
  | none => exact .none
  | some yes => exact .some (st.byte yes)

theorem Stable.bytes (st : Stable h g) (a : RealizesBytes ww h ds xs) : RealizesBytes ww g ds xs :=
  indexed.mpr fun i => st.opt (indexed.mp a i)

theorem Stable.msgs (st : Stable h g) {ms zs} (a : RealizesMsgs ww h zs ms) : RealizesMsgs ww g zs ms := by
  induction ms generalizing zs with
  | nil => cases zs <;> first | trivial | cases a
  | cons x xs ih =>
    cases zs with
    | nil => cases a
    | cons => exact ⟨st.bytes a.1,ih a.2⟩

def put (m : ByteMap) (l : Loc) : Nat → List ByteVal → ByteMap
  | _, [] => m
  | o, d::ds => (put m l (o+1) ds).insert (l,o) d

theorem inside (i : Nat) (hi : i < ds.length) :
    (put m l o ds).find? (l,o+i) = ds[i]? := by
  induction ds generalizing o i with
  | nil => cases hi
  | cons d ds ih =>
    cases i with
    | zero => exact SortedMap.find?_insert_same ..
    | succ i =>
      rw [put,SortedMap.find?_insert_ne _ _ (by
        intro eq; exact Nat.ne_of_gt (Nat.lt_add_of_pos_right (Nat.zero_lt_succ i)) (congrArg Prod.snd eq)),
        ← Nat.add_assoc, Nat.add_right_comm o i 1]
      exact ih i (Nat.lt_of_succ_lt_succ hi)

theorem outside {k i} (out : k ≠ l ∨ i < o ∨ o + ds.length ≤ i) :
    (put m l o ds).find? (k,i) = m.find? (k,i) := by
  induction ds generalizing o with
  | nil => rfl
  | cons d ds ih =>
    rw [List.length_cons,← Nat.add_assoc,Nat.add_right_comm] at out
    have ne : (k,i) ≠ (l,o) := by
      intro eq
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
      rcases out with ne|lt|le
      · exact ne rfl
      · exact Nat.lt_irrefl _ lt
      · exact Nat.not_succ_le_self _ (Nat.le_trans (Nat.le_add_right _ _) le)
    rw [put,SortedMap.find?_insert_ne _ _ ne]
    apply ih
    exact out.imp_right (fun h => h.imp_left Nat.lt_succ_of_lt)


def wipe (m : ByteMap) (l : Loc) : Nat → ByteMap
  | 0 => m
  | n+1 => (wipe m l n).erase (l,n)

theorem wiped (n k i : Nat) :
    (wipe m l n).find? (k,i) = if k = l ∧ i < n then none else m.find? (k,i) := by
  induction n with
  | zero => rw [wipe,ite_eq_right (fun h => Nat.not_lt_zero _ h.2)]
  | succ n ih =>
    rw [wipe]
    by_cases eq : (k,i) = (l,n)
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
      rw [SortedMap.find?_erase_same,ite_eq_left ⟨rfl,Nat.lt_succ_self _⟩]
    rw [SortedMap.find?_erase_ne _ eq,ih]
    split
    · rename_i h; rw [ite_eq_left ⟨h.1,Nat.lt_succ_of_lt h.2⟩]
    · rename_i no
      rw [ite_eq_right (fun h => no ⟨h.1,Nat.lt_of_le_of_ne (Nat.le_of_lt_succ h.2)
        (fun e => eq (Prod.ext h.1 e))⟩)]

private def installAt (m : ByteMap) (l n : Nat) (ds : List ByteVal) :=
  put (wipe m l n) l 0 ds

private theorem installAt_realizes {n} (prev : RealizesHeap ww h m) (st : Stable h g)
    (bound : ∀ i, n ≤ i → cell h l i = none)
    (same : ∀ k, k ≠ l → g.getBlock k = h.getBlock k)
    (now : g.getBlock l = some a) (data : a.bytes = xs.map some) (new : RealizesBytes ww h ds xs) :
    RealizesHeap ww g (installAt m l n ds) := by
  intro k i
  unfold installAt
  by_cases eq : k = l
  · subst k
    unfold cell
    rw [now]
    change Option.Rel _ _ a.bytes[i]?.join
    rw [data,List.getElem?_map]
    have atByte := indexed.mp (st.bytes new) i
    have strip : (xs[i]?.map some).join = xs[i]? := by cases xs[i]? <;> rfl
    rw [strip]
    by_cases hi : i < ds.length
    · have e := inside (m := wipe m l n) (l := l) (o := 0) i hi
      rw [Nat.zero_add] at e
      rw [e]; exact atByte
    have le := Nat.le_of_not_lt hi
    rw [outside (.inr (.inr (by rw [Nat.zero_add]; exact le))),wiped]
    rw [List.getElem?_eq_none le] at atByte
    split
    · exact atByte
    · rename_i no
      have old := prev l i
      rw [bound i (Nat.le_of_not_lt (fun lt => no ⟨rfl,lt⟩))] at old
      rw [List.getElem?_eq_none (by rw [← length new]; exact le)]
      exact st.opt old
  rw [outside (.inl eq),wiped,ite_eq_right (fun h => eq h.1),cell,same k eq]
  exact st.opt (prev k i)

def edited (h : RawHeap) (b : AllocBlock) :=
  {h with blocks := RawHeap.replace b h.blocks}

theorem edit {b : AllocBlock} (hit : h.getBlock l = some a)
    (loc : b.loc = a.loc) (base : b.baseAddr = a.baseAddr) (size : b.size = a.size) :
    Stable h (edited h b) ∧ (edited h b).getBlock l = some b ∧
    ∀ k, k ≠ l → (edited h b).getBlock k = h.getBlock k := by
  have key := loc.trans (RawHeap.loc_of_find hit)
  have now : (edited h b).getBlock l = some b := RawHeap.find_replace hit b key
  have same (k) (ne : k ≠ l) : (edited h b).getBlock k = h.getBlock k :=
    RawHeap.find_other (fun e : b.loc = k => ne (e.symm.trans key)) _
  refine ⟨?_,now,same⟩
  intro k c get
  by_cases eq : k = l
  · subst k; rw [hit] at get; cases get; exact ⟨_,now,base,size⟩
  exact ⟨_,(same k eq).trans get,rfl,rfl⟩

private def Fresh (h : RawHeap) := ∀ k, h.nextLoc ≤ k → h.getBlock k = none

private theorem pushed (fresh : Fresh h) (prev : RealizesHeap ww h m)
    (s : StaticDecl) (addr) :
    let b : AllocBlock := ⟨h.nextLoc,addr,s.bytes.length,s.align,s.bytes.map some,true,false,true⟩
    let u : RawHeap := {h with
      blocks := b::h.blocks, nextLoc := h.nextLoc+1, staticLocs := (s.id,h.nextLoc)::h.staticLocs}
    Fresh u ∧ RealizesHeap ww u (installAt m h.nextLoc 0 (s.bytes.map .raw)) := by
  intro b u
  have same (k) (ne : k ≠ h.nextLoc) : u.getBlock k = h.getBlock k := by
    change (if h.nextLoc = k then some b else h.getBlock k) = _
    rw [ite_eq_right (Ne.symm ne)]
  have absent := fresh _ (Nat.le_refl _)
  have st : Stable h u := by
    intro k a hit
    have ne : k ≠ h.nextLoc := by intro eq; subst k; rw [absent] at hit; cases hit
    exact ⟨_,(same k ne).trans hit,rfl,rfl⟩
  constructor
  · intro k le
    rw [same _ (Nat.ne_of_gt le)]
    exact fresh _ (Nat.le_of_lt le)
  · refine installAt_realizes (a := b) prev st ?_ same ?_ rfl (plain _ _)
    · intros; rw [cell,absent]; rfl
    · change (if h.nextLoc = h.nextLoc then some b else _) = _
      rw [ite_eq_left rfl]

private theorem reserved {ss h' g' start start'} (eq : h.nextLoc = g.nextLoc)
    (fh : Fresh h) (fg : Fresh g) (left : RealizesHeap ww h m) (right : RealizesHeap ww g m)
    (x : reserve ww h start ss = some h') (y : reserve ww g start' ss = some g') :
    ∃ m, RealizesHeap ww h' m ∧ RealizesHeap ww g' m := by
  induction ss generalizing h g m start start' with
  | nil => cases x; cases y; exact ⟨_,left,right⟩
  | cons s ss ih =>
    obtain ⟨_,_,x⟩ := option_bind_some x
    obtain ⟨_,_,x⟩ := option_bind_some x
    obtain ⟨_,_,y⟩ := option_bind_some y
    obtain ⟨_,_,y⟩ := option_bind_some y
    refine ih (m := installAt m h.nextLoc 0 (s.bytes.map .raw)) ?_ ?_ ?_ ?_ ?_ x y
    · exact congrArg Nat.succ eq
    · exact (pushed fh left s _).1
    · exact (pushed fg right s _).1
    · exact (pushed fh left s _).2
    · rw [eq]; exact (pushed fg right s _).2


private theorem guardTrue {q : Bool} {v} (e : (guard q : Option Unit) = some v) : q = true := by
  cases q <;> first | rfl | cases e

private abbrev resolve := RawHeap.resolve

/-- Static code addresses are shared words. Only data relocations introduce pointer tags. -/
def relocation (ww : WordWidth) (locs : List (Nat × Loc)) : StaticReloc → Nat → List ByteVal
  | .fnPtr .., addr => (encodeBytesNat ww.byteWidth addr).map .raw
  | .staticPtr _ id k, _ => pointer ww (.ptr ((locs.lookup id).getD 0) k)

inductive RelocTags (ww : WordWidth) (locs : List (Nat × Loc)) :
    List ByteVal → List StaticReloc → List ByteVal → Prop where
  | nil {ds₀} : RelocTags ww locs ds₀ [] ds₀
  | cons {r rs addr ds₀ es₀} :
      RelocTags ww locs (ds₀.take (atReloc r) ++ relocation ww locs r addr ++
        ds₀.drop (atReloc r+ww.byteWidth)) rs es₀ → RelocTags ww locs ds₀ (r::rs) es₀

/-- Replay the declaration order, keeping the labels of each installed block. -/
inductive Installed (ww : WordWidth) (locs : List (Nat × Loc)) : ByteMap → List StaticDecl → ByteMap → Prop where
  | nil {m₀} : Installed ww locs m₀ [] m₀
  | cons {s : StaticDecl} {ss n out l₀ ds₀ m₀} : locs.lookup s.id = some l₀ →
      RelocTags ww locs (s.bytes.map .raw) s.relocs ds₀ →
      Installed ww locs (installAt m₀ l₀ n ds₀) ss out → Installed ww locs m₀ (s::ss) out

private theorem resolved {r i j x y} (sh : Shape h g)
    (left : resolve ww h r = some (i,x)) (right : resolve ww g r = some (j,y)) :
    i = j ∧ atReloc r = i ∧ RealizesBytes ww h (relocation ww h.staticLocs r x) (encodeBytesNat ww.byteWidth x) ∧
      RealizesBytes ww g (relocation ww h.staticLocs r x) (encodeBytesNat ww.byteWidth y) := by
  cases r with
  | fnPtr =>
    obtain ⟨_,hx,left⟩ := option_bind_some left
    obtain ⟨_,hy,right⟩ := option_bind_some right
    rw [sh.code,hy] at hx; cases hx
    obtain ⟨_,_,left⟩ := option_bind_some left
    obtain ⟨_,_,right⟩ := option_bind_some right
    cases left; cases right
    exact ⟨rfl,rfl,plain _ _,plain _ _⟩
  | staticPtr _ _ off =>
    obtain ⟨l,hx,left⟩ := option_bind_some left
    obtain ⟨_,hy,right⟩ := option_bind_some right
    rw [sh.statics,hy] at hx; cases hx
    obtain ⟨a,ha,left⟩ := option_bind_some left
    obtain ⟨b,hb,right⟩ := option_bind_some right
    obtain ⟨_,ok,left⟩ := option_bind_some left
    obtain ⟨_,ok',right⟩ := option_bind_some right
    cases left; cases right
    obtain ⟨pair,bound⟩ := Bool.and_eq_true_iff.mp (guardTrue ok)
    obtain ⟨pair',bound'⟩ := Bool.and_eq_true_iff.mp (guardTrue ok')
    dsimp only [relocation]
    rw [sh.statics,hy]
    exact ⟨rfl,rfl,ptr ha (of_decide_eq_true (Bool.and_eq_true_iff.mp pair).2) (of_decide_eq_true bound),
      ptr hb (of_decide_eq_true (Bool.and_eq_true_iff.mp pair').2) (of_decide_eq_true bound')⟩

private theorem relocated {rs used bs cs} (sh : Shape h g)
    (a : RealizesBytes ww h ds bs) (b : RealizesBytes ww g ds cs)
    (left : relocate ww h bs used rs = some xs) (right : relocate ww g cs used rs = some ys) :
    ∃ es, RealizesBytes ww h es xs ∧ RealizesBytes ww g es ys ∧ RelocTags ww h.staticLocs ds rs es := by
  induction rs generalizing ds bs cs used with
  | nil => cases left; cases right; exact ⟨_,a,b,.nil⟩
  | cons r rs ih =>
    obtain ⟨⟨i,x⟩,hx,left⟩ := option_bind_some left
    obtain ⟨⟨j,y⟩,hy,right⟩ := option_bind_some right
    obtain ⟨rfl,eq,u,v⟩ := resolved sh hx hy
    obtain ⟨_,_,left⟩ := option_bind_some left
    obtain ⟨_,_,right⟩ := option_bind_some right
    obtain ⟨_,ra,rb,tags⟩ := ih (splice a u i (i+ww.byteWidth)) (splice b v i (i+ww.byteWidth)) left right
    exact ⟨_,ra,rb,.cons (addr := x) (by rw [eq]; exact tags)⟩

private theorem installedBlock (prev : RealizesHeap ww h m) (get : h.getBlock l = some a)
    (data : RealizesBytes ww h ds xs) :
    RealizesHeap ww (edited h {a with bytes := xs.map some}) (installAt m l a.bytes.length ds) := by
  obtain ⟨st,now,same⟩ := edit (b := {a with bytes := xs.map some}) get rfl rfl rfl
  refine installAt_realizes prev st ?_ same now rfl data
  intro i hi
  rw [cell,get]
  change a.bytes[i]?.join = none
  rw [List.getElem?_eq_none hi]; rfl

private theorem installed {ss h' g'} (sh : Shape h g)
    (a : RealizesHeap ww h m) (b : RealizesHeap ww g m)
    (left : install ww h ss = some h') (right : install ww g ss = some g') :
    Shape h' g' ∧ ∃ z, RealizesHeap ww h' z ∧ RealizesHeap ww g' z ∧ Installed ww h'.staticLocs m ss z ∧
      h.staticLocs = h'.staticLocs := by
  induction ss generalizing m h g with
  | nil => cases left; cases right; exact ⟨sh,_,a,b,.nil,rfl⟩
  | cons s ss ih =>
    obtain ⟨l,hx,left⟩ := option_bind_some left
    obtain ⟨_,hy,right⟩ := option_bind_some right
    rw [sh.statics,hy] at hx; cases hx
    obtain ⟨u,hu,left⟩ := option_bind_some left
    obtain ⟨v,hv,right⟩ := option_bind_some right
    have lookup := sh.lookup l
    rw [hu,hv] at lookup
    obtain ⟨eq⟩ := lookup
    obtain ⟨xs,xx,left⟩ := option_bind_some left
    obtain ⟨ys,yy,right⟩ := option_bind_some right
    obtain ⟨ds,rx,ry,tags⟩ := relocated sh (plain _ _) (plain _ _) xx yy
    have other := installedBlock b hv ry
    rw [← eq.length] at other
    have next : Shape (edited h {u with bytes := xs.map some}) (edited g {v with bytes := ys.map some}) := by
      refine ⟨sh.next,sh.statics,sh.code,replace sh.blocks {eq with length := ?_}⟩
      change (xs.map some).length = (ys.map some).length
      rw [List.length_map,List.length_map,← length rx,← length ry]
    obtain ⟨shape,z,za,zb,tail,eq⟩ := ih next (installedBlock a hu rx) other left right
    change h.staticLocs = h'.staticLocs at eq
    refine ⟨shape,z,za,zb,.cons ?_ ?_ tail,eq⟩
    · rw [← eq,sh.statics]; exact hy
    · rw [← eq]; exact tags

theorem initialTags {p code start start'}
    (x : RawHeap.initStaticHeap p code start = some h)
    (y : RawHeap.initStaticHeap p code start' = some g) :
    Shape h g ∧ ∃ m, RealizesHeap p.wordWidth h m ∧ RealizesHeap p.wordWidth g m ∧
      ∃ base, Installed p.wordWidth h.staticLocs base p.statics m := by
  unfold RawHeap.initStaticHeap at x y
  split at x <;> try contradiction
  split at x <;> try contradiction
  split at y <;> try contradiction
  split at y <;> try contradiction
  cases x; cases y
  rename_i _ _ ha _ hb _
  obtain ⟨_,ra,ia⟩ := option_bind_some ha
  obtain ⟨_,rb,ib⟩ := option_bind_some hb
  have fresh : Fresh {codeAddrs := code} := by intro _ _; rfl
  have empty : RealizesHeap p.wordWidth {codeAddrs := code} .empty := by intro _ _; exact .none
  obtain ⟨_,a,b⟩ := reserved rfl fresh fresh empty empty ra rb
  obtain ⟨sh,_,u,v,tags,_⟩ := installed (reserveShape (h := {codeAddrs := code}) (g := {codeAddrs := code}) ⟨rfl,rfl,rfl,trivial⟩ ra rb) a b ia ib
  exact ⟨sh,_,u,v,_,tags⟩

theorem initial {p code start start'}
    (x : RawHeap.initStaticHeap p code start = some h)
    (y : RawHeap.initStaticHeap p code start' = some g) :
    Shape h g ∧ ∃ m, RealizesHeap p.wordWidth h m ∧ RealizesHeap p.wordWidth g m := by
  obtain ⟨sh,_,u,v,_⟩ := initialTags x y
  exact ⟨sh,_,u,v⟩

theorem alloc {addr n al stack} (prev : RealizesHeap ww h m)
    (run : h.allocBlock ww addr n al stack = some (l,g)) : Stable h g ∧ RealizesHeap ww g m := by
  have st : Stable h g := fun _ _ hit => ⟨_,RawHeap.alloc_preserves run hit,rfl,rfl⟩
  obtain ⟨fresh,rfl,_,now⟩ := RawHeap.alloc_fresh run
  refine ⟨st,?_⟩
  intro k i
  have old := st.opt (prev k i)
  by_cases eq : k = h.nextLoc
  · subst k
    rw [cell,fresh] at old
    rw [cell,now]
    change Option.Rel _ _ (List.replicate n (none : Option UInt8))[i]?.join
    rw [List.getElem?_replicate]
    split <;> exact old
  unfold RawHeap.allocBlock at run
  split at run <;> try contradiction
  cases run
  unfold cell
  change Option.Rel _ _ ((if h.nextLoc = k then some _ else h.getBlock k).bind _)
  rw [ite_eq_right (Ne.symm eq)]
  exact old

theorem free (prev : RealizesHeap ww h m) (run : h.freeBlock l = some g) :
    Stable h g ∧ RealizesHeap ww g m := by
  unfold RawHeap.freeBlock at run
  cases get : h.getBlock l <;> rw [get] at run <;> try contradiction
  rename_i a
  dsimp only at run
  split at run <;> try contradiction
  cases run
  obtain ⟨st,now,same⟩ := edit (b := {a with alive := false}) get rfl rfl rfl
  refine ⟨st,?_⟩
  intro k i
  have old := st.opt (prev k i)
  change Option.Rel _ _ (cell (edited h {a with alive := false}) k i)
  by_cases eq : k = l
  · subst k
    rw [cell,get] at old
    rw [cell,now]
    exact old
  rw [cell,same k eq]
  exact old

theorem write (prev : RealizesHeap ww h m) (new : RealizesBytes ww h ds xs)
    (run : h.writeBytes l o xs = some g) :
    Stable h g ∧ RealizesHeap ww g (put m l o ds) := by
  unfold RawHeap.writeBytes at run
  cases get : h.getBlock l <;> rw [get] at run <;> try contradiction
  rename_i a
  dsimp only at run
  split at run <;> try contradiction
  rename_i ok
  cases run
  obtain ⟨_,_,fits,len⟩ := ok
  let bs := a.bytes.take o ++ (xs.map some ++ a.bytes.drop (o+xs.length))
  let b := {a with bytes := bs}
  obtain ⟨st,now,same⟩ := edit (b := b) get rfl rfl rfl
  refine ⟨st,?_⟩
  intro k i
  have old := st.opt (prev k i)
  change Option.Rel _ _ (cell (edited h b) k i)
  by_cases eq : k = l
  · subst k
    rw [cell,get] at old
    rw [cell,now]
    change Option.Rel _ _ bs[i]?.join
    have pre := List.length_take_of_le (l := a.bytes)
      (Nat.le_trans (Nat.le_add_right o xs.length) (len.symm ▸ fits))
    unfold bs
    by_cases lo : o ≤ i
    · rw [List.getElem?_append_right (pre.symm ▸ lo),pre]
      by_cases hi : i < o + xs.length
      · have lt := Nat.sub_lt_left_of_lt_add lo hi
        have atKey := inside (m := m) (l := l) (o := o) (i-o)
          (show i-o < ds.length by rw [length new]; exact lt)
        rw [Nat.add_sub_of_le lo] at atKey
        rw [atKey,List.getElem?_append_left (by rw [List.length_map]; exact lt),List.getElem?_map]
        have strip : (xs[i-o]?.map some).join = xs[i-o]? := by cases xs[i-o]? <;> rfl
        rw [strip]
        exact st.opt (indexed.mp new _)
      have past := Nat.le_of_not_lt hi
      rw [outside (.inr (.inr (by rw [length new]; exact past))),
        List.getElem?_append_right (by rw [List.length_map]; exact Nat.le_sub_of_add_le' past),
        List.length_map,List.getElem?_drop,Nat.sub_sub,Nat.add_sub_of_le past]
      exact old
    have lt := Nat.lt_of_not_ge lo
    rw [outside (.inr (.inl lt)),List.getElem?_append_left (by rw [pre]; exact lt),
      List.getElem?_take_of_lt lt]
    exact old
  rw [outside (.inl eq),cell,same k eq]
  exact old

private abbrev collect := RawHeap.collect

theorem collected {bs} (read : collect bs = some xs) : bs = xs.map some := by
  induction bs generalizing xs with
  | nil => cases read; rfl
  | cons b bs ih =>
    cases b with
    | none => cases read
    | some x =>
      change (collect bs).map (x :: ·) = some xs at read
      cases eq : collect bs <;> rw [eq] at read <;> cases read
      rw [List.map_cons,ih eq]

theorem readSize {n} (read : h.readBytes l o n = some xs) : xs.length = n := by
  unfold RawHeap.readBytes at read
  split at read <;> try contradiction
  split at read <;> try contradiction
  rename_i ok
  have eq := congrArg List.length (collected read)
  rw [List.length_take,List.length_drop,ok.2.2,Nat.min_eq_left
    (Nat.le_sub_of_add_le' ok.2.1),List.length_map] at eq
  exact eq.symm

theorem readCell {n} (read : h.readBytes l o n = some xs) (i) (hi : i < n) :
    cell h l (o+i) = xs[i]? := by
  unfold RawHeap.readBytes at read
  cases get : h.getBlock l <;> rw [get] at read <;> try contradiction
  rename_i a
  dsimp only at read
  split at read <;> try contradiction
  have eq := congrArg (fun bs : List (Option UInt8) => bs[i]?) (collected read)
  rw [List.getElem?_take_of_lt hi,List.getElem?_drop,List.getElem?_map] at eq
  rw [cell,get]
  change a.bytes[o+i]?.join = _
  rw [eq]
  cases xs[i]? <;> rfl

private theorem rangeBytes (f : Nat → Option ByteVal) (len : xs.length = ys.length)
    (data : ∀ i, i < xs.length → Option.Rel (RealizesByte ww h) (f i) xs[i]? ∧
      Option.Rel (RealizesByte ww g) (f i) ys[i]?) :
    ∃ ds, (∀ i, i < xs.length → ds[i]? = f i) ∧ RealizesBytes ww h ds xs ∧ RealizesBytes ww g ds ys := by
  induction xs generalizing f ys with
  | nil =>
    cases ys with
    | nil => exact ⟨[],fun i hi => False.elim (Nat.not_lt_zero i hi),trivial,trivial⟩
    | cons => cases len
  | cons x xs ih =>
    cases ys with
    | nil => cases len
    | cons y ys =>
      obtain ⟨a,b⟩ := data 0 (Nat.zero_lt_succ _)
      obtain ⟨ds,keys,u,v⟩ := ih (fun i => f (i+1)) (Nat.succ.inj len)
        (fun i lt => data (i+1) (Nat.succ_lt_succ lt))
      rw [List.getElem?_cons_zero] at a b
      cases eq : f 0 <;> rw [eq] at a b
      · cases a
      rename_i d
      obtain ⟨left⟩ := a
      obtain ⟨right⟩ := b
      refine ⟨d::ds,?_,⟨left,u⟩,right,v⟩
      rintro (_|i) hi
      · exact eq.symm
      · exact keys i (Nat.lt_of_succ_lt_succ hi)

/-- Promotion copies exactly the labels of the observed raw range. -/
theorem read (a : RealizesHeap ww h m) (b : RealizesHeap ww g m)
    (len : xs.length = ys.length) (rx : h.readBytes l o xs.length = some xs)
    (ry : g.readBytes l o xs.length = some ys) :
    ∃ ds, (∀ i, i < xs.length → ds[i]? = m.find? (l,o+i)) ∧
      RealizesBytes ww h ds xs ∧ RealizesBytes ww g ds ys := by
  apply rangeBytes (fun i => m.find? (l,o+i)) len
  intro i hi
  rw [← readCell rx i hi,← readCell ry i hi]
  exact ⟨a _ _,b _ _⟩

def slot (ww : WordWidth) : SlotRep → RawVal → List ByteVal
  | .word _, .word w | .optPtr, .word w => (encodeWidth ww.intWidth w).map .raw
  | _, v => pointer ww v

def slotData (ww : WordWidth) : List SlotRep → List RawVal → List ByteVal
  | r::rs, v::vs => slot ww r v ++ slotData ww rs vs
  | _, _ => []

private theorem ptrWord {w} (hit : h.ptrWord ww l o = some w) :
    RealizesBytes ww h (pointer ww (.ptr l o)) (encodeWidth ww.intWidth w) := by
  obtain ⟨b,get,eq⟩ := option_bind_some hit
  obtain ⟨_,ok,eq⟩ := option_bind_some eq
  cases eq
  obtain ⟨pair,bound⟩ := Bool.and_eq_true_iff.mp (guardTrue ok)
  have small : b.baseAddr + o < ww.maxAddr := of_decide_eq_true bound
  unfold encodeWidth
  rw [uint64_toNat_ofNat_lt (Nat.lt_of_lt_of_le small ww.maxAddr_le_u64)]
  exact ptr get (of_decide_eq_true (Bool.and_eq_true_iff.mp pair).1) small

private theorem slotRealizes {r v w} (hit : h.slotWord ww r v = some w) :
    RealizesBytes ww h (slot ww r v) (encodeWidth ww.intWidth w) := by
  cases v with
  | ptr => cases r <;> first | cases hit | exact ptrWord hit
  | word x =>
    cases r with
    | ptr => cases hit
    | word =>
      rw [RawHeap.slotWord] at hit
      split at hit <;> cases hit
      exact plain _ _
    | optPtr =>
      rw [RawHeap.slotWord] at hit
      split at hit <;> try contradiction
      rename_i zero
      have eq : x = 0 := UInt64.toNat_inj.mp zero
      subst x; cases hit
      exact plain _ _
  | _ => cases r <;> cases hit

theorem slotBytes {rs vs} (hit : h.slotBytes ww rs vs = some xs) :
    RealizesBytes ww h (slotData ww rs vs) xs := by
  induction rs generalizing vs xs with
  | nil => cases vs <;> cases hit; trivial
  | cons r rs ih =>
    cases vs with
    | nil => cases hit
    | cons v vs =>
      obtain ⟨_,one,hit⟩ := option_bind_some hit
      obtain ⟨_,rest,hit⟩ := option_bind_some hit
      cases hit
      exact append (slotRealizes one) (ih rest)

end Provenance

theorem initialShape {p code start start'}
    (x : RawHeap.initStaticHeap p code start = some h)
    (y : RawHeap.initStaticHeap p code start' = some g) : Shape h g :=
  (Provenance.initial x y).1

/-- Raw labels determine their bytes independently of either placement. -/
theorem RealizesBytes.raw {bs xs : List UInt8} (r : RealizesBytes ww h (bs.map .raw) xs) : xs = bs := by
  induction bs generalizing xs with
  | nil => cases xs <;> first | rfl | cases r
  | cons b bs ih =>
    cases xs with
    | nil => cases r
    | cons x xs =>
      obtain ⟨hd,tl⟩ := r
      cases hd
      rw [ih tl]

theorem RealizesMsgs.get {zs ms ds} {i : Nat} {m : MemMsg} (r : RealizesMsgs ww h zs ms)
    (abs : zs[i]? = some ds) (msg : ms[i]? = some m) : RealizesBytes ww h ds m.bytes := by
  induction zs generalizing ms i with
  | nil => cases i <;> cases abs
  | cons z zs ih =>
    cases ms with
    | nil => cases r
    | cons n ns =>
      cases i with
      | zero => cases abs; cases msg; exact r.1
      | succ => exact ih r.2 abs msg

theorem RealizesMsgs.raw_eq {zs ms ns} {i : Nat} {m n : MemMsg} {bs : List UInt8} (a : RealizesMsgs ww h zs ms)
    (b : RealizesMsgs ww g zs ns) (raw : zs[i]? = some (bs.map ByteVal.raw))
    (left : ms[i]? = some m) (right : ns[i]? = some n) : m.bytes = n.bytes :=
  (a.get raw left).raw.trans (b.get raw right).raw.symm

/-- The instruction fixes the encoding before either heap is consulted. -/
inductive Encoding where
  | plain
  | slots (rs : List SlotRep) (vs : List RawVal)

def Encoding.labels (ww : WordWidth) : Encoding → List UInt8 → List ByteVal
  | .plain, bs => bs.map .raw
  | .slots rs vs, _ => Provenance.slotData ww rs vs

def Encoding.memory (ty : E) (vs : List RawVal) : Encoding :=
  match ty with
  | .pack _ _ rs => .slots rs vs
  | _ => .plain

def Encoding.atomic (ft : FuncTypes) (i : Nat) (ty : AtomicTy PoolRef) (vs : List RawVal) : Encoding :=
  match ty with
  | .scalar _ => .plain
  | .pair128 _ => .plain
  | .ptr .. => .slots ((Conc.atomSlots ft i ty).getD []) vs

inductive Encoded (ww : WordWidth) (h g : RawHeap) : Encoding → List UInt8 → List UInt8 → Prop where
  | plain (bs) : Encoded ww h g .plain bs bs
  | slots {rs vs xs ys} : h.slotBytes ww rs vs = some xs → g.slotBytes ww rs vs = some ys →
      Encoded ww h g (.slots rs vs) xs ys

variable {enc : Encoding}

theorem Encoded.realize {xs ys} (bs : Encoded ww h g enc xs ys) :
    RealizesBytes ww h (enc.labels ww xs) xs ∧ RealizesBytes ww g (enc.labels ww xs) ys := by
  cases bs with
  | plain => exact ⟨Provenance.plain _ _,Provenance.plain _ _⟩
  | slots a b => exact ⟨Provenance.slotBytes a,Provenance.slotBytes b⟩

theorem Encoded.length {xs ys} (bs : Encoded ww h g enc xs ys) : xs.length = ys.length :=
  (Provenance.length bs.realize.1).symm.trans (Provenance.length bs.realize.2)

/-- Construction history retains both the original static relocations and the
common logical payload of every subsequent pointer write. -/
inductive Image (p : Prog) : RawHeap → RawHeap → Prop where
  | initial {h g code start start'} :
      RawHeap.initStaticHeap p code start = some h →
      RawHeap.initStaticHeap p code start' = some g → Image p h g
  | alloc {h g u v addr addr' n al stack l} : Image p h g →
      h.allocBlock p.wordWidth addr n al stack = some (l,u) →
      g.allocBlock p.wordWidth addr' n al stack = some (l,v) → Image p u v
  | free {h g u v l} : Image p h g → h.freeBlock l = some u → g.freeBlock l = some v →
      Image p u v
  | write {h g u v l off xs ys enc} : Image p h g → Encoded p.wordWidth h g enc xs ys →
      h.writeBytes l off xs = some u → g.writeBytes l off ys = some v → Image p u v

variable {p : Prog} {u v : RawHeap}

theorem Image.shape (im : Image p h g) : Shape h g := by
  induction im with
  | initial x y => exact initialShape x y
  | alloc _ x y ih =>
    unfold RawHeap.allocBlock at x y
    split at x <;> try contradiction
    split at y <;> try contradiction
    obtain ⟨_,rfl⟩ := Prod.mk.inj (Option.some.inj x)
    obtain ⟨_,rfl⟩ := Prod.mk.inj (Option.some.inj y)
    exact ⟨congrArg Nat.succ ih.next,ih.statics,ih.code,⟨ih.next,rfl,rfl,rfl,rfl,rfl,rfl⟩,ih.blocks⟩
  | @free h g u v l _ x y ih =>
    have rel := ih.lookup l
    unfold RawHeap.freeBlock at x y
    cases a : h.getBlock l <;> rw [a] at x rel <;> try contradiction
    cases b : g.getBlock l <;> rw [b] at y rel <;> try contradiction
    cases rel with
    | some eq =>
      dsimp at x y
      split at x <;> try contradiction
      split at y <;> try contradiction
      cases x; cases y
      exact ⟨ih.next,ih.statics,ih.code,replace ih.blocks {eq with alive := rfl}⟩
  | @write h g u v l o xs ys _ _ bs x y ih =>
    have rel := ih.lookup l
    unfold RawHeap.writeBytes at x y
    cases a : h.getBlock l <;> rw [a] at x rel <;> try contradiction
    cases b : g.getBlock l <;> rw [b] at y rel <;> try contradiction
    cases rel with
    | some eq =>
      dsimp at x y
      split at x <;> try contradiction
      split at y <;> try contradiction
      cases x; cases y
      refine ⟨ih.next,ih.statics,ih.code,replace ih.blocks {eq with length := ?_}⟩
      dsimp
      change (_ ++ (xs.map some ++ List.drop (o+xs.length) _)).length =
        (_ ++ (ys.map some ++ List.drop (o+ys.length) _)).length
      rw [List.length_append,List.length_append,List.length_append,List.length_append,
        List.length_map,List.length_map,List.length_drop,List.length_drop,List.length_take,List.length_take]
      rw [eq.length,bs.length]

private theorem shapeWord (sh : Shape h g) (wh : h.wellFormed ww = true)
    (wg : g.wellFormed ww = true) (l o) :
    Option.Rel (fun _ _ => True) (h.ptrWord ww l o) (g.ptrWord ww l o) := by
  have blocks := sh.lookup l
  unfold RawHeap.ptrWord
  cases ha : h.getBlock l <;> rw [ha] at blocks
  · cases hg : g.getBlock l <;> rw [hg] at blocks
    · exact .none
    · cases blocks
  rename_i a
  cases hg : g.getBlock l <;> rw [hg] at blocks
  · cases blocks
  rename_i b
  obtain ⟨eq⟩ := blocks
  dsimp only [Option.bind_eq_bind,Option.bind_some]
  by_cases lt : o < a.size
  · have right : o < b.size := eq.size ▸ lt
    have prove {x : RawHeap} {z : AllocBlock} (wf : x.wellFormed ww = true)
        (hit : x.getBlock l = some z) (lt : o < z.size) :
        (o < z.size && 0 < z.baseAddr && z.baseAddr + o < ww.maxAddr) = true := by
      obtain ⟨_,pos,bound,_⟩ := block_geometry wf hit
      exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr
        ⟨decide_eq_true lt,decide_eq_true pos⟩,decide_eq_true (Nat.lt_trans (Nat.add_lt_add_left lt _) bound)⟩
    rw [prove wh ha lt, prove wg hg right]
    exact .some trivial
  rw [decide_eq_false lt,← eq.size,decide_eq_false lt]
  exact .none


structure Geometry (ww : WordWidth) (h g : RawHeap) : Prop extends Shape h g where
  left : h.wellFormed ww = true
  right : g.wellFormed ww = true

private theorem slotWord (sh : Geometry ww h g) (r v) :
    Option.Rel (fun _ _ => True) (h.slotWord ww r v) (g.slotWord ww r v) := by
  have refl (x : Option UInt64) : Option.Rel (fun _ _ => True) x x := by
    cases x <;> constructor
    trivial
  cases r <;> cases v <;> first | exact refl _ | exact shapeWord sh.toShape sh.left sh.right _ _

theorem slots (sh : Geometry ww h g) (rs vs) :
    Option.Rel (Encoded ww h g (.slots rs vs)) (h.slotBytes ww rs vs) (g.slotBytes ww rs vs) := by
  suffices Option.Rel (fun _ _ => True) (h.slotBytes ww rs vs) (g.slotBytes ww rs vs) by
    generalize a : h.slotBytes ww rs vs = left at *
    generalize b : g.slotBytes ww rs vs = right at *
    cases this with
    | none => exact .none
    | some => exact .some (.slots a b)
  induction rs generalizing vs with
  | nil => cases vs <;> first | exact .none | exact .some trivial
  | cons r rs ih =>
    cases vs with
    | nil => exact .none
    | cons v vs =>
      apply bind (slotWord sh r v)
      intros
      apply bind (ih vs)
      intros
      exact .some trivial

theorem encode (sh : Geometry ww h g) (ty vs) :
    Option.Rel (Encoded ww h g (.memory ty vs)) (Conc.encode ww h ty vs) (Conc.encode ww g ty vs) := by
  have plain (x : Option (List UInt8)) : Option.Rel (Encoded ww h g .plain) x x := by
    cases x <;> first | exact .none | exact .some (.plain _)
  cases ty with
  | pack => exact slots sh _ _
  | data => exact .none
  | bits b =>
    cases vs with
    | nil => cases b <;> exact .none
    | cons v vs => cases b <;> cases v <;> cases vs <;> exact plain _

structure Message (m n : MemMsg) : Prop where
  loc : m.loc = n.loc
  off : m.off = n.off
  len : m.bytes.length = n.bytes.length
  ts : m.ts = n.ts
  rel : m.relView = n.relView
  atom : m.isAtomic = n.isAtomic
  phase : m.phaseId = n.phaseId
  tid : m.tid = n.tid

theorem Message.stamp {m n} (e : Message m n) : m.stamp = n.stamp := by
  rw [MemMsg.stamp,MemMsg.stamp,e.loc,e.off,e.len,e.ts]

theorem history {ms ns} (e : ListMatches Message ms ns) : historyView ms = historyView ns := by
  induction ms generalizing ns with
  | nil => cases ns <;> first | rfl | cases e
  | cons m ms ih =>
    cases ns with
    | nil => cases e
    | cons n ns =>
      obtain ⟨eq,tail⟩ := e
      rw [historyView_cons,historyView_cons,eq.stamp,ih tail]

structure Heap (p : Prog) (s t : ViewHeap) : Prop where
  image : Image p s.raw t.raw
  provenance : ViewSim p.wordWidth s t
  msgs : ListMatches Message s.msgs t.msgs
  phases : s.phases = t.phases
  slices : s.sliceInit = t.sliceInit
  origins : s.fieldOrigins = t.fieldOrigins
  fence : s.scFenceView = t.scFenceView
  sc : s.scLoc = t.scLoc
  io : s.ioLog = t.ioLog
  mmio : s.mmioLog = t.mmioLog

end Placement
open Placement

structure PlacementSim (p : Prog) (s t : ConcState) : Prop where
  heap : Heap p s.heap t.heap
  threads : s.threads = t.threads
  tid : s.nextTid = t.nextTid
  status : s.status = t.status
  caps : s.caps = t.caps

namespace Placement

variable {p : Prog} {s t : ConcState} {c d : SchedChoice}
variable {ww : WordWidth}

theorem outcome (e : PlacementSim p s t) : s.outcome = t.outcome := by
  rw [ConcState.outcome,ConcState.outcome,e.status,e.heap.io,e.heap.mmio]

def candidate (s : ConcState) (c : SchedChoice) (a : Nat) :=
  c.allocAddr.getD (paddedStackBytes s.nextAddr a)

def Accepts (ww : WordWidth) (s : ConcState) (c : SchedChoice) (n a : Nat) (stack : Bool) :=
  (s.heap.raw.allocBlock ww (candidate s c a) n a stack).isSome

def Allocation (ww : WordWidth) (s t : ConcState) (c d : SchedChoice) (n a : Nat) (stack : Bool) : Prop :=
  Accepts ww s c n a stack = Accepts ww t d n a stack ∧
  (stack = true → (candidate s c a + n ≥ ww.maxAddr ↔ candidate t d a + n ≥ ww.maxAddr))

def Request (ww : WordWidth) (s t : ConcState) (c d : SchedChoice) (r : ThreadState) : Prop :=
  match r.expr with
  | .step (.mem (.pushStack n a ..)) _ => Allocation ww s t c d n a true
  | .branch (.brAllocCell size ar minA ..) _ =>
      ∀ a n, r.nat ar = some a → r.nat size = some n →
        (!c.allocSuccess || !pow2 a || a < minA) = false → Allocation ww s t c d n a false
  | _ => True

end Placement

/-- Only the placement hint may change. The success test includes vacancy,
nonzero address, alignment and the address-space bound. -/
structure AllocCompat (ww : WordWidth) (s t : ConcState) (c d : SchedChoice) : Prop where
  same : {c with allocAddr := d.allocAddr} = d
  request : ∀ r, s.threads.find? c.tid = some r → Request ww s t c d r

theorem initConcState_placement_sim {p : Prog} {s t : ConcState} {code start start'}
    (x : initConcState p [] code start = some s)
    (y : initConcState p [] code start' = some t) : PlacementSim p s t := by
  obtain ⟨_,_,x⟩ := option_bind_some x
  obtain ⟨_,_,y⟩ := option_bind_some y
  obtain ⟨f,hf,x⟩ := option_bind_some x
  obtain ⟨f',hf',y⟩ := option_bind_some y
  cases hf.symm.trans hf'
  obtain ⟨_,hx,x⟩ := option_bind_some x
  obtain ⟨_,hy,y⟩ := option_bind_some y
  obtain ⟨_,tx,x⟩ := option_bind_some x
  obtain ⟨_,ty,y⟩ := option_bind_some y
  cases tx.symm.trans ty
  cases x; cases y
  unfold ViewHeap.initStatic at hx hy
  cases a : RawHeap.initStaticHeap p code start <;> rw [a] at hx <;> try contradiction
  cases b : RawHeap.initStaticHeap p code start' <;> rw [b] at hy <;> try contradiction
  cases hx; cases hy
  obtain ⟨_,m,left,right⟩ := Provenance.initial a b
  exact ⟨⟨.initial a b,⟨m,[],left,right,trivial,trivial⟩,trivial,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl,rfl,rfl⟩


namespace Placement

variable {p : Prog} {s t : ConcState} {c d : SchedChoice} {h g : ViewHeap}
variable {ww : WordWidth}
  {α β : Type} {n a : Nat} {stack : Bool} {xs ys : List UInt8}

private abbrev msg := ViewHeap.message
private abbrev publish := ViewHeap.publish

def Changed (p : Prog) (x y : Conc.Change) := PlacementSim p x.1 y.1 ∧ x.2.1 = y.2.1
def Arm (p : Prog) (x y : Nat × Conc.Change) := x.1 = y.1 ∧ Changed p x.2 y.2

private theorem allocate (e : PlacementSim p s t) (compat : Allocation p.wordWidth s t c d n a stack)
    (r len ptr al) : Option.Rel (Changed p)
      (Conc.allocate p.wordWidth s r (candidate s c a) n a len ptr al stack)
      (Conc.allocate p.wordWidth t r (candidate t d a) n a len ptr al stack) := by
  have yes := compat.1
  unfold Accepts at yes
  unfold Conc.allocate ViewHeap.allocBlock
  cases x : s.heap.raw.allocBlock p.wordWidth (candidate s c a) n a stack <;>
    cases y : t.heap.raw.allocBlock p.wordWidth (candidate t d a) n a stack <;>
    rw [x,y] at yes <;> try contradiction
  · exact .none
  rename_i a1 a2
  obtain ⟨l,u⟩ := a1
  obtain ⟨k,v⟩ := a2
  have eq := (RawHeap.alloc_fresh x).2.1.trans
    (e.heap.image.shape.next.trans (RawHeap.alloc_fresh y).2.1.symm)
  subst k
  obtain ⟨m,zs,rx,ry,mx,my⟩ := e.heap.provenance
  obtain ⟨sx,hx⟩ := Provenance.alloc rx x
  obtain ⟨sy,hy⟩ := Provenance.alloc ry y
  exact .some ⟨{e with heap := {e.heap with
    image := .alloc e.heap.image x y
    provenance := ⟨m,zs,hx,hy,sx.msgs mx,sy.msgs my⟩}},rfl⟩

private theorem freeHeap (e : Heap p h g) (l) :
    Option.Rel (Heap p) (h.freeBlock l) (g.freeBlock l) := by
  have get := e.image.shape.lookup l
  unfold ViewHeap.freeBlock
  generalize x : h.raw.freeBlock l = r
  generalize y : g.raw.freeBlock l = q
  have present : r.isSome = q.isSome := by
    rw [← x,← y,RawHeap.freeBlock,RawHeap.freeBlock]
    generalize h.raw.getBlock l = a at get ⊢
    generalize g.raw.getBlock l = b at get ⊢
    cases get with
    | none => rfl
    | some eq =>
      dsimp
      rw [eq.alive,eq.static]
      split <;> rfl
  cases r <;> cases q <;> try contradiction
  · exact .none
  obtain ⟨m,zs,rx,ry,mx,my⟩ := e.provenance
  obtain ⟨sx,hx⟩ := Provenance.free rx x
  obtain ⟨sy,hy⟩ := Provenance.free ry y
  exact .some {e with image := .free e.image x y, provenance := ⟨m,zs,hx,hy,sx.msgs mx,sy.msgs my⟩}

private theorem free (e : PlacementSim p s t) (r ptr st) :
    Option.Rel (Changed p) (Conc.free s r ptr st) (Conc.free t r ptr st) := by
  apply same
  rintro ⟨l,_|o⟩ _
  · apply bind (e.heap.image.shape.lookup l)
    intro a b eq
    rw [eq.static,eq.stack]
    apply same
    intros
    apply bind (freeHeap e.heap l)
    intro h g hg
    split
    · exact .some ⟨{e with heap := hg},rfl⟩
    split
    · apply same; intros; exact .some ⟨{e with heap := hg},rfl⟩
    · exact .none
  · exact .none

variable {enc : Encoding}

private def Writes (h g : RawHeap) (l o : Nat) (xs ys : List UInt8) (u v : RawHeap) :=
  h.writeBytes l o xs = some u ∧ g.writeBytes l o ys = some v

private theorem written (e : Heap p h g) (l o) (bs : Encoded p.wordWidth h.raw g.raw enc xs ys) :
    Option.Rel (Writes h.raw g.raw l o xs ys)
      (h.raw.writeBytes l o xs) (g.raw.writeBytes l o ys) := by
  have get := e.image.shape.lookup l
  generalize x : h.raw.writeBytes l o xs = r
  generalize y : g.raw.writeBytes l o ys = q
  have present : r.isSome = q.isSome := by
    rw [← x,← y,RawHeap.writeBytes,RawHeap.writeBytes]
    generalize h.raw.getBlock l = a at get ⊢
    generalize g.raw.getBlock l = b at get ⊢
    cases get with
    | none => rfl
    | some eq =>
      dsimp
      rw [eq.alive,eq.static,eq.size,eq.length,bs.length]
      split <;> rfl
  cases r <;> cases q <;> try contradiction
  · exact .none
  exact .some ⟨x,y⟩

theorem Heap.max (e : Heap p h g) : h.maxView = g.maxView := history e.msgs

private theorem message (e : Heap p h g) {x : 0 < xs.length} {y : 0 < ys.length}
    (len : xs.length = ys.length) (tid l o atomic pid v) :
    Message (msg h tid l o xs x atomic pid v) (msg g tid l o ys y atomic pid v) :=
  ⟨rfl,rfl,len,by change h.maxView.maxRange l o xs.length + 1 = g.maxView.maxRange l o ys.length + 1
                  rw [e.max,len],rfl,rfl,rfl,rfl⟩

private theorem published (e : Heap p h g) {u v l o m n} (rel : Message m n)
    (bs : Encoded p.wordWidth h.raw g.raw enc m.bytes n.bytes)
    (writes : Writes h.raw g.raw l o m.bytes n.bytes u v)
    (sc) : Heap p (publish h u m sc) (publish g v n sc) := by
  obtain ⟨rawAbs,msgAbs,rx,ry,mx,my⟩ := e.provenance
  let ds := enc.labels p.wordWidth m.bytes
  obtain ⟨left,right⟩ := bs.realize
  obtain ⟨sx,hx⟩ := Provenance.write rx left writes.1
  obtain ⟨sy,hy⟩ := Provenance.write ry right writes.2
  refine {e with
    image := .write e.image bs writes.1 writes.2
    provenance := ⟨_,ds::msgAbs,hx,hy,⟨sx.bytes left,sx.msgs mx⟩,sy.bytes right,sy.msgs my⟩
    msgs := ⟨rel,e.msgs⟩,fence := ?_,sc := ?_}
  · change (if sc then h.scFenceView.join m.stamp else h.scFenceView) =
      (if sc then g.scFenceView.join n.stamp else g.scFenceView)
    rw [e.fence,rel.stamp]
  · change (if sc then h.scLoc.join m.stamp else h.scLoc) =
      (if sc then g.scLoc.join n.stamp else g.scLoc)
    rw [e.sc,rel.stamp]

private theorem ordinary (e : Heap p h g) (bs : Encoded p.wordWidth h.raw g.raw enc xs ys) (tid l o) :
    Option.Rel (fun x y : ViewHeap × MemMsg => Heap p x.1 y.1 ∧ Message x.2 y.2)
      (h.writeOrdinary? tid l o xs) (g.writeOrdinary? tid l o ys) := by
  unfold ViewHeap.writeOrdinary?
  by_cases pos : 0 < xs.length
  · have pos' : 0 < ys.length := bs.length ▸ pos
    rw [dite_eq_left pos,dite_eq_left pos',ViewHeap.writeOrdinary,ViewHeap.writeOrdinary]
    have w := written e l o bs
    generalize h.raw.writeBytes l o xs = r at w ⊢
    generalize g.raw.writeBytes l o ys = q at w ⊢
    cases w with
    | none => exact .none
    | some im =>
      have m := message e (x := pos) (y := pos') bs.length tid l o false 0 .empty
      exact .some ⟨published e m bs im false,m⟩
  have neg : ¬0 < ys.length := bs.length ▸ pos
  rw [dite_eq_right pos,dite_eq_right neg]
  exact .none

private theorem store (e : PlacementSim p s t) (bs : Encoded p.wordWidth s.heap.raw t.heap.raw enc xs ys)
    (r ptr delta) :
    Option.Rel (Changed p) (Conc.store s r ptr delta xs) (Conc.store t r ptr delta ys) := by
  apply same
  rintro ⟨l,o⟩ _
  apply bind (ordinary e.heap bs _ l (o+delta))
  rintro ⟨h,m⟩ ⟨g,n⟩ ⟨hg,mn⟩
  refine .some ⟨{e with heap := {hg with origins := ?_}},?_⟩
  · dsimp; rw [hg.origins,bs.length]
  · dsimp; rw [mn.stamp]


-- The block uniqueness argument is shared with SoundnessMemPack.Slots.
-- Keep it local so placement does not depend on instruction preservation.
namespace Slots

theorem allTrue {α} {xs : List α} {f : α → Bool} :
    xs.all f = true ↔ ∀ x ∈ xs, f x = true := by
  induction xs with
  | nil => exact ⟨fun _ _ m => (nomatch m),fun _ => rfl⟩
  | cons x xs ih =>
    rw [List.all_cons,Bool.and_eq_true,ih]
    constructor
    · rintro ⟨hd,tl⟩ _ m
      cases m with
      | head => exact hd
      | tail _ m => exact tl _ m
    · exact fun ok => ⟨ok _ (.head _),fun _ m => ok _ (.tail _ m)⟩

private theorem via {α β} {m : Option α} {k : α → Option β} {b : Option β} {v}
    (eq : m = some v) (next : k v = b) : (m >>= k) = b := by rw [eq]; exact next

private theorem filter_nil {α : Type} {l : List α} {f : α → Bool}
    (no : ∀ a ∈ l, f a ≠ true) : l.filter f = [] := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.filter_cons,ite_eq_right (no _ (.head _)),ih (fun _ m => no _ (.tail _ m))]

private def containsAddr (n : Nat) (b : AllocBlock) :=
  b.alive && b.baseAddr ≤ n && n < b.baseAddr + b.size

private theorem unique_block {raw : RawHeap} {l b n}
    (wf : raw.wellFormed ww = true) (get : raw.getBlock l = some b)
    (yes : containsAddr n b = true) : raw.blocks.filter (containsAddr n) = [b] := by
  obtain ⟨xs,k,st,code⟩ := raw
  induction xs with
  | nil => cases get
  | cons a xs ih =>
    let tail := RawHeap.mk xs k st code
    change (_ && (xs.all fun c => c.loc != a.loc && (!c.alive || !a.alive ||
        c.baseAddr+c.size ≤ a.baseAddr || a.baseAddr+a.size ≤ c.baseAddr)) &&
      tail.wellFormed ww) = true at wf
    obtain ⟨first,good⟩ := (Bool.and_eq_true _ _).mp wf
    have dis (c : AllocBlock) (mem : c ∈ xs)
        (ca : containsAddr n a = true) (cc : containsAddr n c = true) : False := by
      have sep := ((Bool.and_eq_true _ _).mp (allTrue.mp
        ((Bool.and_eq_true _ _).mp first).2 c mem)).2
      obtain ⟨⟨aa,al⟩,ah⟩ := (show (a.alive = true ∧ a.baseAddr ≤ n) ∧ n < a.baseAddr + a.size from
        by simpa only [containsAddr,Bool.and_eq_true,decide_eq_true_iff] using ca)
      obtain ⟨⟨ac,cl⟩,ch⟩ := (show (c.alive = true ∧ c.baseAddr ≤ n) ∧ n < c.baseAddr + c.size from
        by simpa only [containsAddr,Bool.and_eq_true,decide_eq_true_iff] using cc)
      rw [aa,ac] at sep
      rcases (Bool.or_eq_true _ _).mp sep with le | le
      · exact Nat.not_lt_of_ge (Nat.le_trans (of_decide_eq_true le) al) ch
      exact Nat.not_lt_of_ge (Nat.le_trans (of_decide_eq_true le) cl) ah
    change (if a.loc = l then some a else tail.getBlock l) = some b at get
    change (a::xs).filter _ = _
    rw [List.filter_cons]
    split at get
    · cases get
      rw [ite_eq_left yes,filter_nil (fun z hz => dis z hz yes)]
    have eq := ih good get
    have mem : b ∈ xs := (List.mem_filter.mp (eq.symm ▸ (List.Mem.head [] : b ∈ [b]))).1
    rw [ite_eq_right (fun ha => dis _ mem ha yes),eq]


def Live (raw : RawHeap) (vs : List RawVal) : Prop :=
  ∀ l off, RawVal.ptr l off ∈ vs → ∃ b, raw.getBlock l = some b ∧ b.alive = true ∧ off < b.size

theorem decode {raw : RawHeap} {rs vs bs}
    (wf : raw.wellFormed ww = true) (live : Live raw vs)
    (enc : raw.slotBytes ww rs vs = some bs) : Conc.decodeSlotBytes ww raw rs bs = some vs := by
  induction rs generalizing vs bs with
  | nil => cases vs <;> cases enc; rfl
  | cons rep rs ih =>
    cases vs with
    | nil => cases enc
    | cons z xs =>
      obtain ⟨word,slot,rest⟩ := option_bind_some enc
      obtain ⟨tail,wr,eq⟩ := option_bind_some rest
      cases eq
      have rd := ih (fun l off m => live l off (.tail _ m)) wr
      have one (read : (match rep with
        | .word nz => if nz && word.toNat == 0 then none else some (RawVal.word word)
        | .ptr => Conc.resolvePtr raw word
        | .optPtr => if word.toNat == 0 then some (.word 0) else Conc.resolvePtr raw word) = some z) :
          Conc.decodeSlotBytes ww raw (rep::rs) (encodeWidth ww.intWidth word ++ tail) = some (z::xs) := by
        have len : (encodeWidth ww.intWidth word).length = ww.byteWidth := encodeWidth_length ..
        have tk : (encodeWidth ww.intWidth word ++ tail).take ww.byteWidth = encodeWidth ww.intWidth word := by
          rw [← len,List.take_left]
        have dr : (encodeWidth ww.intWidth word ++ tail).drop ww.byteWidth = tail := by
          rw [← len,List.drop_left]
        rw [Conc.decodeSlotBytes,tk,dr]
        apply via (show decodeWidth ww.intWidth (encodeWidth ww.intWidth word) = some word by
          rw [decodeWidth_encodeWidth,WordWidth.trunc64_word (RawHeap.slotWord_bound slot)])
        cases rep with
        | ptr => apply via read; exact via rd rfl
        | word _ | optPtr =>
          dsimp only at read ⊢
          split at read <;> rename_i eq
          · rw [ite_eq_left eq]
            cases read <;> apply via (rfl : some (RawVal.word 0) = _) <;> exact via rd rfl
          rw [ite_eq_right eq]
          apply via read
          exact via rd rfl
      apply one
      cases z with
      | word w =>
        cases rep with
        | ptr => cases slot
        | word nz =>
          rw [RawHeap.slotWord] at slot
          split at slot <;> try contradiction
          rename_i no
          cases slot
          dsimp only
          rw [ite_eq_right (fun h => no ((Bool.or_eq_true _ _).mpr (.inl h)))]
        | optPtr =>
          rw [RawHeap.slotWord] at slot
          split at slot <;> try contradiction
          rename_i zero
          have e : w = 0 := UInt64.toNat_inj.mp zero
          subst w; cases slot; rfl
      | ptr l off =>
        obtain ⟨b,get,alive,lt⟩ := live l off (.head _)
        obtain ⟨id,pos,bound,_⟩ := block_geometry wf get
        have hi := Nat.add_lt_add_left lt b.baseAddr
        have small := Nat.lt_trans hi bound
        let w := UInt64.ofNat (b.baseAddr+off)
        have num : w.toNat = b.baseAddr+off := uint64_toNat_ofNat_lt (Nat.lt_of_lt_of_le small ww.maxAddr_le_u64)
        have ptr : raw.ptrWord ww l off = some w := by
          unfold RawHeap.ptrWord
          apply via get
          rw [decide_eq_true lt,decide_eq_true pos,decide_eq_true small]; rfl
        have resolve : Conc.resolvePtr raw w = some (.ptr l off) := by
          have yes : containsAddr w.toNat b = true := by
            rw [containsAddr,num,alive,decide_eq_true hi,decide_eq_true (Nat.le_add_right _ _)]; rfl
          unfold Conc.resolvePtr
          rw [show (raw.blocks.filter fun c => c.alive && c.baseAddr ≤ w.toNat &&
            w.toNat < c.baseAddr+c.size) = [b] from unique_block wf get yes]
          dsimp only
          rw [num,id,Nat.add_sub_cancel_left]; rfl
        cases rep with
        | word => cases slot
        | ptr => dsimp only; rw [← Option.some.inj (ptr.symm.trans slot)]; exact resolve
        | optPtr =>
          dsimp only
          rw [← Option.some.inj (ptr.symm.trans slot)]
          rw [ite_eq_right (fun bad : (w.toNat == 0) = true =>
            Nat.ne_of_gt (Nat.lt_of_lt_of_le pos (Nat.le_add_right _ off))
              (num.symm.trans (Nat.beq_eq.mp bad)))]
          exact resolve
      | _ => cases rep <;> cases slot

end Slots

def Payload (ww : WordWidth) (h g : RawHeap) (rs : List SlotRep) (xs ys : List UInt8) : Prop :=
  ∃ vs, Slots.Live h vs ∧ h.slotBytes ww rs vs = some xs ∧ g.slotBytes ww rs vs = some ys

theorem Payload.decode {raw raw' : RawHeap} {rs} (sh : Geometry ww raw raw')
    (pl : Payload ww raw raw' rs xs ys) :
    Conc.decodeSlotBytes ww raw rs xs = Conc.decodeSlotBytes ww raw' rs ys := by
  obtain ⟨vs,live,a,b⟩ := pl
  refine (Slots.decode sh.left live a).trans (Slots.decode sh.right ?_ b).symm
  intro l o mem
  obtain ⟨u,get,alive,lt⟩ := live l o mem
  have rel := sh.lookup l
  rw [get] at rel
  cases v : raw'.getBlock l <;> rw [v] at rel
  · cases rel
  obtain ⟨eq⟩ := rel
  exact ⟨_,rfl,eq.alive.symm.trans alive,eq.size ▸ lt⟩

def Layout (ww : WordWidth) (h g : RawHeap) (ty : E) (xs ys : List UInt8) : Prop :=
  match ty with
  | .pack _ _ rs => Payload ww h g rs xs ys
  | _ => xs = ys

private theorem decoded {raw raw' : RawHeap} {ty} (sh : Geometry ww raw raw')
    (pl : Layout ww raw raw' ty xs ys) : Conc.decode ww raw ty xs = Conc.decode ww raw' ty ys := by
  cases ty with
  | pack => exact Payload.decode sh pl
  | data => rfl
  | bits b => cases (show xs = ys from pl); cases b <;> rfl

variable {ft : FuncTypes} {r : ThreadState} {ptr : Nat}

def LoadLayout (ww : WordWidth) (h g : ViewHeap) (ft : FuncTypes) (r : ThreadState) (ptr : Nat) :=
  ∀ ty owner lo hi l o n, ft.valTy ptr = some (.ptr ty owner lo hi) →
    r.ptr ptr = some (l,o) → ty.byteSize? ww [] = some n →
    Option.Rel (Layout ww h.raw g.raw ty)
      (h.readBytesAtView (r.effView ptr) l o n) (g.readBytesAtView (r.effView ptr) l o n)

private theorem load (e : PlacementSim p s t) (sh : Geometry p.wordWidth s.heap.raw t.heap.raw)
    (pl : LoadLayout p.wordWidth s.heap t.heap ft r ptr) (ds) :
    Option.Rel (Changed p) (Conc.load p.wordWidth ft s r ptr ds) (Conc.load p.wordWidth ft t r ptr ds) := by
  apply same
  intro v hv
  cases v <;> try exact .none
  apply same
  rintro ⟨l,o⟩ get
  apply same
  intro n size
  apply bind (pl _ _ _ _ l o n hv get size)
  intro x y rel
  apply rewriteBind (decoded sh rel)
  intros
  apply same
  intros
  refine .some ⟨e,?_⟩
  dsimp
  rw [e.heap.slices,e.heap.origins]

private theorem put (e : PlacementSim p s t) (sh : Geometry p.wordWidth s.heap.raw t.heap.raw)
    (ft : FuncTypes) (r : ThreadState) (ptr : Nat) (vs : List VReg) :
    Option.Rel (Changed p) (Conc.memory p ft 0 {} s r (.store ptr 0 0 [] none vs))
      (Conc.memory p ft 0 {} t r (.store ptr 0 0 [] none vs)) := by
  apply same
  intro v _
  cases v <;> try exact .none
  apply same
  intro vals _
  apply bind (encode sh _ vals)
  intro x y rel
  exact store e rel _ _ _

def MemLayout (ww : WordWidth) (s t : ConcState) (ft : FuncTypes) (c d : SchedChoice) (r : ThreadState) :
    MemOp → Prop
  | .load i .. | .take i .. => LoadLayout ww s.heap t.heap ft r i
  | .pushStack n a .. => Allocation ww s t c d n a true
  | _ => True

private theorem memory (e : PlacementSim p s t) (sh : Geometry p.wordWidth s.heap.raw t.heap.raw)
    (limit) (op : MemOp) (pl : MemLayout p.wordWidth s t ft c d r op) :
    Option.Rel (Changed p) (Conc.memory p ft limit c s r op) (Conc.memory p ft limit d t r op) := by
  cases op with
  | load | take => exact load e sh pl _
  | store | put => exact put e sh _ _ _ _
  | popStack | freeCell => exact free e _ _ _
  | pushStack n a =>
    have compat : Allocation p.wordWidth s t c d n a true := pl
    unfold Conc.memory
    dsimp only
    have eq : decide (candidate s c a + n ≥ p.wordWidth.maxAddr) =
        decide (candidate t d a + n ≥ p.wordWidth.maxAddr) := decide_eq_decide.mpr (compat.2 rfl)
    unfold candidate at eq
    rw [eq]
    split
    · exact .some ⟨{e with status := rfl},rfl⟩
    exact allocate e compat _ _ _ _
  | putTag =>
    apply same
    intro cl _
    dsimp only
    split
    · exact .some ⟨e,rfl⟩
    exact store e (.plain _) _ _ _
  | staticPtr _ _ _ _ sid =>
    apply same
    intros
    apply rewriteBind (congrArg (fun ls : StaticMap => ls.lookup sid) e.heap.image.shape.statics)
    intros
    repeat' (apply same; intros)
    exact .some ⟨e,rfl⟩
  | mkFnPtr _ fn =>
    apply rewriteBind (congrArg (fun ls : List (FuncId × PhysAddr) => ls.lookup fn) e.heap.image.shape.code)
    intros
    exact .some ⟨e,rfl⟩
  | _ =>
    repeat' (apply same; intros)
    exact .some ⟨e,rfl⟩


def Promotion (ww : WordWidth) (h g : ViewHeap) (r : ThreadState) (ptr : Nat) (ty : AtomicTy PoolRef) :=
  ∀ l o, r.ptr ptr = some (l,o) →
    ∃ a b xs ys, Conc.address h.raw r ptr = some a ∧ Conc.address g.raw r ptr = some b ∧
      a % (ty.byteWidth ww) = 0 ∧ b % (ty.byteWidth ww) = 0 ∧
      h.readBytesAtView r.curView l o (ty.byteWidth ww) = some xs ∧
      g.readBytesAtView r.curView l o (ty.byteWidth ww) = some ys ∧
      h.raw.readBytes l o (ty.byteWidth ww) = some xs ∧ g.raw.readBytes l o (ty.byteWidth ww) = some ys

def GhostLayout (ww : WordWidth) (s t : ConcState) (ft : FuncTypes) (r : ThreadState) : GhostOp → Prop
  | .promoteAtomic i _ _ _ dst =>
    ∀ ty cell lo hi q, ft.capTy dst = some (.atomic ty cell lo hi q) → Promotion ww s.heap t.heap r i ty
  | _ => True

private theorem promote (e : Heap p h g) {v l o width} (pos : 0 < width)
    (x : h.readBytesAtView v l o width = some xs) (y : g.readBytesAtView v l o width = some ys)
    (rx : h.raw.readBytes l o width = some xs) (ry : g.raw.readBytes l o width = some ys)
    (tid) :
    Option.Rel (fun a b : ViewHeap × MemMsg × Nat => Heap p a.1 b.1 ∧ a.2.1.stamp = b.2.1.stamp)
      (h.promoteAtomic tid l o width v pos) (g.promoteAtomic tid l o width v pos) := by
  have look := e.image.shape.lookup l
  unfold ViewHeap.promoteAtomic
  rw [x,y]
  generalize h.raw.getBlock l = a at look ⊢
  generalize g.raw.getBlock l = b at look ⊢
  cases look with
  | none => exact .none
  | some eq =>
    dsimp only
    have len := Provenance.readSize rx
    have len' := Provenance.readSize ry
    have size := len.trans len'.symm
    rw [dite_eq_left len,dite_eq_left len',eq.alive,eq.static,rx,ry,e.phases]
    split
    · rename_i ok
      rw [ite_eq_left ⟨ok.1,ok.2.1,rfl,ok.2.2.2⟩]
      have m := message e (x := len.symm ▸ pos) (y := len'.symm ▸ pos) size tid l o
        true (g.phases.generation+1) v
      obtain ⟨rawAbs,msgAbs,ax,ay,mx,my⟩ := e.provenance
      rw [← len] at rx ry
      obtain ⟨ds,_,left,right⟩ := Provenance.read ax ay size rx ry
      refine .some ⟨{e with
        phases := ?_,msgs := ⟨m,e.msgs⟩
        provenance := ⟨rawAbs,ds::msgAbs,ax,ay,⟨left,mx⟩,right,my⟩},m.stamp⟩
      dsimp
      rw [m.ts]
    · rename_i no
      rw [ite_eq_right (fun k => no ⟨k.1,k.2.1,rfl,k.2.2.2⟩)]
      exact .none

private theorem ghost (e : PlacementSim p s t) (op : GhostOp) (pl : GhostLayout p.wordWidth s t ft r op) :
    Option.Rel (Changed p) (Conc.ghost p.wordWidth ft s r op) (Conc.ghost p.wordWidth ft t r op) := by
  cases op with
  | promoteAtomic i _ _ _ dst =>
    apply same
    intro cap hit
    cases cap <;> try exact .none
    apply same
    rintro ⟨l,o⟩ ptr
    obtain ⟨a,b,x,y,ax,ay,z,w,hx,hy,rx,ry⟩ := pl _ _ _ _ _ hit l o ptr
    rw [ax,ay]
    dsimp only [Option.bind_eq_bind,Option.bind_some]
    rw [z,w]
    apply same
    intros
    split
    · rename_i pos
      apply bind (promote e.heap pos hx hy rx ry r.tid)
      rintro ⟨_,_,_⟩ ⟨_,_,_⟩ ⟨heap,stamp⟩
      refine .some ⟨{e with heap},?_⟩
      dsimp at stamp ⊢
      rw [stamp]
    exact .none
  | demoteAtomic =>
    apply same
    intro cap _
    cases cap <;> try exact .none
    apply same
    rintro ⟨l,o⟩ _
    unfold ViewHeap.demoteAtomic
    rw [e.heap.phases]
    dsimp only
    generalize t.heap.phases.lookupObject l o _ = opt
    cases opt
    · exact .none
    exact .some ⟨{e with heap := {e.heap with phases := rfl}},rfl⟩
  | _ =>
    repeat' (apply same; intros)
    exact .some ⟨e,rfl⟩


def Disc (ww : WordWidth) (d : DiscSpec) (xs ys : List UInt8) : Prop :=
  match d with
  | .nicheZero _ => xs.length = ww.byteWidth ∧ ys.length = ww.byteWidth ∧ (decodeBytesNat xs = 0 ↔ decodeBytesNat ys = 0)
  | _ => xs = ys

theorem niche {i} (len : xs.length = ww.byteWidth) :
    Conc.discArm ww (.nicheZero i) xs = some (if decodeBytesNat xs = 0 then 0 else 1) := by
  let b : AllocBlock := ⟨0,ww.byteWidth,xs.length,ww.byteWidth,xs.map some,false,false,true⟩
  let image : RawHeap := {blocks := [b], nextLoc := 1}
  have rd : image.readBytes 0 0 ww.byteWidth = some xs := by
    unfold RawHeap.readBytes
    rw [show image.getBlock 0 = some b from rfl]
    dsimp [b]
    rw [ite_eq_left ⟨rfl,Nat.le_of_eq ((Nat.zero_add _).trans len.symm),List.length_map _⟩,List.drop_zero,List.take_of_length_le
      (by rw [List.length_map,len]; exact Nat.le_refl _)]
    exact RawHeap.collect_map xs
  change image.discArm ww 0 0 (.nicheZero 0) = _
  rw [RawHeap.discArm,rd]
  rfl

theorem Disc.eq {disc} (rel : Disc ww disc xs ys) :
    Conc.discArm ww disc xs = Conc.discArm ww disc ys := by
  cases disc with
  | nicheZero =>
    obtain ⟨a,b,e⟩ := rel
    rw [niche a,niche b]
    split
    · rename_i h; rw [ite_eq_left (e.mp h)]
    · rename_i h; rw [ite_eq_right (fun k => h (e.mpr k))]
  | _ => rw [show xs = ys from rel]

def MatchLayout (p : Prog) (s t : ConcState) (r : ThreadState) (k ptr : Nat) :=
  ∀ cl l o, p.schema.lookup? k = some cl → r.ptr ptr = some (l,o) →
    let range := discRange p.wordWidth cl.disc 0
    Option.Rel (Disc p.wordWidth cl.disc)
      (s.heap.readBytesAtView (r.effView ptr) l (o+range.1) range.2)
      (t.heap.readBytesAtView (r.effView ptr) l (o+range.1) range.2)

private theorem matchArm (e : PlacementSim p s t) {k} (pl : MatchLayout p s t r k ptr) (ft specs) :
    Option.Rel (Arm p) (Conc.matchArm p ft s r k ptr specs) (Conc.matchArm p ft t r k ptr specs) := by
  apply same
  intro v hv
  clear hv
  cases v <;> try exact .none
  rename_i ty owner _ _
  cases ty <;> try exact .none
  apply same
  intros
  apply same
  intro cl get
  apply same
  rintro ⟨l,o⟩ loc
  have data := pl _ _ _ get loc
  dsimp only at data ⊢
  generalize discRange p.wordWidth cl.disc 0 = range at data ⊢
  obtain ⟨delta,n⟩ := range
  apply bind data
  intro xs ys rel
  apply rewriteBind rel.eq
  intros
  apply same
  intros
  cases owner <;> cases specs <;> try exact .none
  all_goals
    repeat' (apply same; intros)
    exact .some ⟨rfl,e,rfl⟩

private theorem spawn (e : PlacementSim p s t) (r fn rs dst) :
    Option.Rel (Changed p) (Conc.spawn p s r fn rs dst) (Conc.spawn p t r fn rs dst) := by
  unfold Conc.spawn
  rw [e.tid,e.threads]
  repeat' (apply same; intros)
  exact .some ⟨{e with tid := rfl, threads := rfl},rfl⟩

def BranchLayout (p : Prog) (s t : ConcState) (r : ThreadState) : NarrowCond → Prop
  | .brMatch k i .. => MatchLayout p s t r k i
  | .brAligned .. | .brAdj .. => False
  | .brPoolCastPod ty .. => ty.isAlign1 = true
  | _ => True

private theorem branch (e : PlacementSim p s t) (cond : NarrowCond) (ft)
    (sched : {c with allocAddr := d.allocAddr} = d)
    (req : Request p.wordWidth s t c d {r with expr := .branch cond []})
    (pl : BranchLayout p s t r cond) :
    Option.Rel (Arm p) (Conc.narrow p ft c s r cond) (Conc.narrow p ft d t r cond) := by
  have alloc : c.allocSuccess = d.allocSuccess := by exact congrArg (a₁ := {c with allocAddr := d.allocAddr}) SchedChoice.allocSuccess sched
  have fork : c.spawnSuccess = d.spawnSuccess := by exact congrArg (a₁ := {c with allocAddr := d.allocAddr}) SchedChoice.spawnSuccess sched
  cases cond with
  | brHasFeat => unfold Conc.narrow; dsimp only; rw [e.caps]; exact .some ⟨rfl,e,rfl⟩
  | brAligned | brAdj => cases pl
  | brPoolCastPod ty _ _ _ _ =>
    have al := ElemTy.align?_of_isAlign1 (ww := p.wordWidth) (ty := ty) (schema := p.schema) pl
    rw [Conc.narrow,Conc.narrow,al]
    apply same; intro _ _
    dsimp only [Option.bind_eq_bind,Option.bind_some,ite_eq_left (show (1 == 1) = true by rfl)]
    apply same; intro _ _
    apply same; intro _ _
    split <;> exact .some ⟨rfl,e,rfl⟩
  | brMatch => exact matchArm e pl _ _
  | brSpawn =>
    unfold Conc.narrow
    dsimp only
    rw [fork,e.tid]
    split
    · exact .some ⟨rfl,e,rfl⟩
    apply bind (spawn e _ _ _ _)
    intro x y h
    exact .some ⟨rfl,h⟩
  | brAllocCell size ar minA _ _ _ len ptr al =>
    apply same
    intro a ha
    rw [← alloc]
    split
    · exact .some ⟨rfl,e,rfl⟩
    rename_i no
    apply same
    intro n hn
    have comp := req a n ha hn (Bool.eq_false_iff.mpr no)
    have aloc := allocate e comp r len ptr al
    unfold candidate at aloc
    generalize Conc.allocate p.wordWidth s _ _ _ _ _ _ _ _ = left at aloc ⊢
    generalize Conc.allocate p.wordWidth t _ _ _ _ _ _ _ _ = right at aloc ⊢
    cases aloc with
    | none => exact .some ⟨rfl,e,rfl⟩
    | some h => exact .some ⟨rfl,h⟩
  | brNz =>
    apply same
    intros
    apply same
    intro v hv
    clear hv
    cases v <;> try exact .none
    case' bits b => cases b <;> try exact .none
    all_goals
      repeat' (apply same; intros)
      dsimp only
      split <;> exact .some ⟨rfl,e,rfl⟩
  | _ =>
    repeat' (apply same; intros)
    first | exact .some ⟨rfl,e,rfl⟩
          | (try dsimp only); split <;> exact .some ⟨rfl,e,rfl⟩


variable {m n' : MemMsg}

private theorem matchesMsg (e : Message m n') (l o w k) :
    m.matchesObject l o w k = n'.matchesObject l o w k := by
  rw [MemMsg.matchesObject,MemMsg.matchesObject,e.atom,e.loc,e.off,e.len,e.phase]

private theorem eligible (e : Heap p h g) (mn : Message m n') (v l o w k sc) :
    h.eligibleAtomicMsg v l o w k sc m = g.eligibleAtomicMsg v l o w k sc n' := by
  rw [ViewHeap.eligibleAtomicMsg,ViewHeap.eligibleAtomicMsg,matchesMsg mn,mn.ts,e.sc,e.fence]

private theorem find {ms ns : List MemMsg} (rel : ListMatches Message ms ns)
    {f g : MemMsg → Bool} (k : ∀ a b, Message a b → f a = g b) :
    Option.Rel Message (ms.find? f) (ns.find? g) := by
  induction ms generalizing ns with
  | nil => cases ns <;> first | exact .none | cases rel
  | cons m ms ih =>
    cases ns with
    | nil => cases rel
    | cons n ns =>
      obtain ⟨eq,tail⟩ := rel
      rw [List.find?_cons,List.find?_cons,k _ _ eq]
      split
      · exact .some eq
      exact ih tail

private theorem pick (e : Heap p h g) (r ptr w ts ord) :
    Option.Rel Message (Conc.pick h r ptr w ts ord) (Conc.pick g r ptr w ts ord) := by
  apply same
  rintro ⟨l,o⟩ _
  rw [e.phases]
  apply same
  intro ph _
  dsimp only
  split
  · apply find e.msgs; exact fun _ _ mn => eligible e mn _ _ _ _ _ _
  unfold ViewHeap.findAtomicMsg
  apply bind (find e.msgs ?_)
  · intro m n mn
    rw [eligible e mn]
    apply same
    intros
    exact .some mn
  intro m n mn
  rw [matchesMsg mn,mn.ts]

def Observed (p : Prog) (a b : ConcState × ThreadState) :=
  PlacementSim p a.1 b.1 ∧ a.2 = b.2

private theorem observe (e : PlacementSim p s t) (mn : Message m n') (r ptr ord ds vs) :
    Option.Rel (fun a b => PlacementSim p a.1 b.1 ∧ a.2 = b.2 ∧ a.1.heap.raw = s.heap.raw ∧
      b.1.heap.raw = t.heap.raw) (Conc.observe s r ptr ord m ds vs) (Conc.observe t r ptr ord n' ds vs) := by
  unfold Conc.observe
  rw [mn.stamp,mn.rel]
  apply same
  intros
  cases ord <;> try exact .some ⟨e,rfl,rfl,rfl⟩
  refine .some ⟨{e with heap := {e.heap with sc := ?_,fence := ?_}},?_,rfl,rfl⟩ <;>
    dsimp <;> first | rw [e.heap.sc] | rw [e.heap.fence]

private theorem atomicWrite (e : Heap p h g) (bs : Encoded p.wordWidth h.raw g.raw enc xs ys)
    (x : 0 < xs.length) (y : 0 < ys.length) (tid l o pid rel sc) :
    Option.Rel (fun a b : ViewHeap × MemMsg => Heap p a.1 b.1 ∧ Message a.2 b.2)
      (h.writeAtomic tid l o xs x pid rel sc) (g.writeAtomic tid l o ys y pid rel sc) := by
  unfold ViewHeap.writeAtomic
  have check : h.phases.lookupObject l o xs.length = g.phases.lookupObject l o ys.length := by
    rw [e.phases,bs.length]
  rw [check]
  split
  · have w := written e l o bs
    generalize h.raw.writeBytes l o xs = r at w ⊢
    generalize g.raw.writeBytes l o ys = q at w ⊢
    cases w with
    | none => exact .none
    | some im =>
      have m := message e (x := x) (y := y) bs.length tid l o true pid rel
      exact .some ⟨published e m bs im sc,m⟩
  exact .none

private theorem release (e : PlacementSim p s t) (bs : Encoded p.wordWidth s.heap.raw t.heap.raw enc xs ys)
    (r ptr ord) :
    Option.Rel (fun a b : ConcState × ThreadState × MemMsg =>
      PlacementSim p a.1 b.1 ∧ a.2.1 = b.2.1 ∧ Message a.2.2 b.2.2)
      (Conc.publish s r ptr ord xs) (Conc.publish t r ptr ord ys) := by
  apply same
  rintro ⟨l,o⟩ _
  have check : s.heap.phases.lookupObject l o xs.length = t.heap.phases.lookupObject l o ys.length := by
    rw [e.heap.phases,bs.length]
  apply rewriteBind check
  intro ph _
  dsimp only
  rw [e.heap.fence]
  by_cases pos : 0 < xs.length
  · have pos' : 0 < ys.length := bs.length ▸ pos
    rw [dite_eq_left pos,dite_eq_left pos']
    apply bind (atomicWrite e.heap bs pos pos' _ l o ph.phaseId _ _)
    rintro ⟨_,m⟩ ⟨_,n⟩ ⟨hg,mn⟩
    refine .some ⟨{e with heap := hg},?_,mn⟩
    dsimp at mn ⊢
    rw [mn.stamp]
  have neg : ¬0 < ys.length := bs.length ▸ pos
  rw [dite_eq_right pos,dite_eq_right neg]
  exact .none

def AtomicLayout (ww : WordWidth) (h g : RawHeap) (ft : FuncTypes) (ptr : Nat) (ty : AtomicTy PoolRef)
    (xs ys : List UInt8) : Prop :=
  match ty with
  | .ptr .. => ∀ rs, Conc.atomSlots ft ptr ty = some rs → Payload ww h g rs xs ys
  | _ => xs = ys

private theorem atomRead {raw raw' : RawHeap} (sh : Geometry ww raw raw') {ty}
    (pl : AtomicLayout ww raw raw' ft ptr ty xs ys) :
    Conc.atomRead ww ft raw ptr ty xs = Conc.atomRead ww ft raw' ptr ty ys := by
  cases ty with
  | scalar => rw [show xs = ys from pl]; rfl
  | pair128 => rw [show xs = ys from pl]; rfl
  | ptr =>
    unfold Conc.atomRead
    cases eq : Conc.atomSlots ft ptr _ with
    | none => rfl
    | some rs => exact Payload.decode sh (pl rs eq)

theorem atomBytes {raw raw' : RawHeap} (sh : Geometry ww raw raw') (ft ptr ty vs) :
    Option.Rel (Encoded ww raw raw' (.atomic ft ptr ty vs)) (Conc.atomBytes ww ft raw ptr ty vs) (Conc.atomBytes ww ft raw' ptr ty vs) := by
  cases ty with
  | scalar | pair128 =>
    have plain (x : Option (List UInt8)) : Option.Rel (Encoded ww raw raw' .plain) x x := by
      cases x <;> first | exact .none | exact .some (.plain _)
    exact plain _
  | ptr =>
    apply same
    intro rs hit
    unfold Encoding.atomic
    rw [hit]
    exact slots sh _ _


def PickLayout (ww : WordWidth) (s t : ConcState) (ft : FuncTypes) (r : ThreadState) (ptr : Nat)
    (ty : AtomicTy PoolRef) (ts : Nat) (ord : SyncOrder) :=
  ∀ m n, Conc.pick s.heap r ptr (ty.byteWidth ww) ts ord = some m →
    Conc.pick t.heap r ptr (ty.byteWidth ww) ts ord = some n →
    AtomicLayout ww s.heap.raw t.heap.raw ft ptr ty m.bytes n.bytes

def EffLayout (ww : WordWidth) (s t : ConcState) (ft : FuncTypes) (r : ThreadState) (c : SchedChoice) :
    EffectOp → Prop
  | .atomicLoad ty ord _ i .. => PickLayout ww s t ft r i ty c.pickTs ord
  | .atomicCas ty _ _ _ _ i .. => PickLayout ww s t ft r i ty c.pickTs .relaxed
  | .atomicRmw _ w ord _ i .. => PickLayout ww s t ft r i (.scalar w) 0 ord
  | _ => True

private theorem reading {ty ts ord} (e : PlacementSim p s t)
    (pl : PickLayout p.wordWidth s t ft r ptr ty ts ord) :
    Option.Rel (fun m n => Message m n ∧ AtomicLayout p.wordWidth s.heap.raw t.heap.raw ft ptr ty m.bytes n.bytes)
      (Conc.pick s.heap r ptr (ty.byteWidth p.wordWidth) ts ord) (Conc.pick t.heap r ptr (ty.byteWidth p.wordWidth) ts ord) := by
  have rel := pick e.heap r ptr (ty.byteWidth p.wordWidth) ts ord
  generalize a : Conc.pick s.heap r ptr (ty.byteWidth p.wordWidth) ts ord = x at rel ⊢
  generalize b : Conc.pick t.heap r ptr (ty.byteWidth p.wordWidth) ts ord = y at rel ⊢
  cases rel with
  | none => exact .none
  | some h => exact .some ⟨h,pl _ _ a b⟩

private theorem cas (e : PlacementSim p s t) (sh : Geometry p.wordWidth s.heap.raw t.heap.raw)
    {ty} (pl : PickLayout p.wordWidth s t ft r ptr ty c.pickTs .relaxed) (weak succ fail exp des ds ok) :
    Option.Rel (Changed p) (Conc.cas p.wordWidth ft c s r ty weak succ fail ptr exp des ds ok)
      (Conc.cas p.wordWidth ft c t r ty weak succ fail ptr exp des ds ok) := by
  apply same
  rintro ⟨l,o⟩ _
  apply bind (reading e pl)
  rintro m n ⟨mn,data⟩
  apply rewriteBind (atomRead sh data)
  intro old _
  apply same
  intros
  dsimp only
  rw [mn.phase,eligible e.heap mn]
  apply same
  intros
  apply bind (observe e mn _ _ _ _ _)
  rintro ⟨u,i⟩ ⟨v,j⟩ ⟨uv,eq,raw⟩
  dsimp at eq uv raw
  subst j
  dsimp only
  split
  · exact .some ⟨uv,rfl⟩
  unfold ViewHeap.maxTsRange
  rw [mn.ts,uv.heap.max]
  apply same
  intros
  apply same
  intros
  apply bind (atomBytes (show Geometry p.wordWidth u.heap.raw v.heap.raw by rw [raw.1,raw.2]; exact sh) _ _ _ _)
  intro x y bs
  apply bind (release uv bs _ _ _)
  rintro ⟨_,_,_⟩ ⟨_,_,_⟩ ⟨next,eq,_⟩
  dsimp at eq
  cases eq
  exact .some ⟨next,rfl⟩

private theorem barrier (e : PlacementSim p s t) (r kind) :
    Observed p (Conc.barrier s r kind) (Conc.barrier t r kind) := by
  cases kind with
  | compiler => exact ⟨e,rfl⟩
  | globalExpedited =>
    unfold Conc.barrier
    rw [e.threads]
    exact ⟨{e with threads := rfl},rfl⟩
  | mem ord _ =>
    cases ord <;> try exact ⟨e,rfl⟩
    unfold Conc.barrier
    rw [e.heap.fence]
    exact ⟨{e with heap := {e.heap with fence := rfl}},rfl⟩

private theorem effect (e : PlacementSim p s t) (sh : Geometry p.wordWidth s.heap.raw t.heap.raw)
    (mmio) (op : EffectOp) (pl : EffLayout p.wordWidth s t ft r c op) :
    Option.Rel (Changed p) (Conc.effect p.wordWidth ft mmio c s r op) (Conc.effect p.wordWidth ft mmio c t r op) := by
  cases op with
  | ioEmit =>
    apply same; intros
    refine .some ⟨{e with heap := {e.heap with io := ?_}},rfl⟩
    dsimp [ViewHeap.appendIo]; rw [e.heap.io]
  | mmioLoad | mmioStore =>
    repeat' (apply same; intros)
    refine .some ⟨{e with heap := {e.heap with mmio := ?_}},?_⟩ <;>
      first | rfl | dsimp [ViewHeap.appendMmio]; rw [e.heap.mmio]
  | cpuRelax => exact .some ⟨e,rfl⟩
  | atomicWaitEq =>
    apply same
    rintro ⟨l,o⟩ _
    rw [e.heap.phases]
    apply same; intros; exact .some ⟨e,rfl⟩
  | atomicCas => exact cas e sh pl _ _ _ _ _ _ _
  | atomicLoad ty ord _ i =>
    apply bind (reading (ty := ty) (ptr := i) (ord := ord) (ts := c.pickTs) e pl)
    rintro m n ⟨mn,rel⟩
    apply rewriteBind (atomRead sh rel)
    intro vals _
    apply bind (observe e mn _ _ _ _ _)
    rintro ⟨_,_⟩ ⟨_,_⟩ ⟨next,eq,_⟩
    exact .some ⟨next,eq⟩
  | atomicStore =>
    apply same; intros
    apply bind (atomBytes sh _ _ _ _)
    intro x y bs
    apply bind (release e bs _ _ _)
    rintro ⟨_,_,_⟩ ⟨_,_,_⟩ ⟨next,eq,_⟩
    exact .some ⟨next,eq⟩
  | atomicRmw _ w ord _ i =>
    apply bind (reading (ty := .scalar w) (ptr := i) (ord := ord) (ts := 0) e pl)
    rintro m n ⟨mn,rel⟩
    unfold ViewHeap.maxTsRange
    have test : (m.ts == s.heap.maxView.maxRange m.loc m.off w.byteWidth) =
        (n.ts == t.heap.maxView.maxRange n.loc n.off w.byteWidth) := by
      rw [mn.ts,mn.loc,mn.off,e.heap.max]
    rw [test]
    apply same; intros
    apply rewriteBind (congrArg (decodeWidth w) (show m.bytes = n.bytes from rel))
    intros
    apply same; intros
    apply bind (observe e mn _ _ _ _ _)
    rintro ⟨u,i⟩ ⟨v,j⟩ ⟨uv,eq,_⟩
    dsimp at eq uv
    subst j
    apply bind (release uv (.plain _) _ _ _)
    rintro ⟨_,_,_⟩ ⟨_,_,_⟩ ⟨next,eq,_⟩
    exact .some ⟨next,eq⟩
  | fence kind =>
    apply same; intros
    have both := barrier e r kind
    generalize Conc.barrier s r kind = x at both ⊢
    generalize Conc.barrier t r kind = y at both ⊢
    obtain ⟨u,i⟩ := x
    obtain ⟨v,j⟩ := y
    obtain ⟨uv,eq⟩ := both
    dsimp at eq
    subst j
    repeat' (apply same; intros)
    exact .some ⟨uv,rfl⟩


def CodeLayout (ww : WordWidth) (h g : ViewHeap) (r : ThreadState) : CallTarget → Prop
  | .closure i => ∀ l o, r.ptr i = some (l,o) →
      h.readBytesAtView (r.effView i) l o ww.byteWidth = g.readBytesAtView (r.effView i) l o ww.byteWidth
  | _ => True

private theorem enter (e : Heap p h g) {k} (pl : CodeLayout p.wordWidth h g r k) (rs) :
    Conc.enter p h r k rs = Conc.enter p g r k rs := by
  cases k with
  | direct | extern => rfl
  | indirect => unfold Conc.enter Conc.codeId; rw [e.image.shape.code]
  | closure i =>
    unfold Conc.enter Conc.codeId
    rw [e.image.shape.code]
    dsimp only
    cases hit : r.ptr i with
    | none => rfl
    | some pair =>
      obtain ⟨l,o⟩ := pair
      dsimp only [Option.bind_eq_bind,Option.bind_some]
      rw [pl l o hit]

private theorem call (e : PlacementSim p s t) (ext limit) {k}
    (pl : CodeLayout p.wordWidth s.heap t.heap r k) (no : p.hasExtern = false) (rs ds next) :
    Option.Rel (Changed p) (Conc.call p ext limit s r k rs ds next)
      (Conc.call p ext limit t r k rs ds next) := by
  unfold Conc.call
  dsimp only
  by_cases over : r.stackUsed + callFrameOverhead p.wordWidth > limit
  · rw [ite_eq_left over,ite_eq_left over]
    exact .some ⟨{e with status := rfl},rfl⟩
  rw [ite_eq_right over,ite_eq_right over]
  cases k with
  | extern => rw [no]; exact .none
  | _ =>
    apply rewriteBind (enter e.heap pl rs)
    intros
    exact .some ⟨e,rfl⟩

private theorem resume (e : PlacementSim p s t) (r rs) :
    Option.Rel (Changed p) (Conc.resume p.wordWidth s r rs) (Conc.resume p.wordWidth t r rs) := by
  apply same; intros
  apply same; intros
  split
  · exact .some ⟨{e with status := rfl},rfl⟩
  apply same; intros
  exact .some ⟨e,rfl⟩

private abbrev armUses := Prog.usesArms Prog.Feature.addr

def Safe (expr : Expr) := Prog.uses Prog.Feature.addr expr = false

def ReadLayout (p : Prog) (s t : ConcState) (ft : FuncTypes) (r : ThreadState)
    (c : SchedChoice) : Expr → Prop
  | .step (.mem (.load i ..)) _ | .step (.mem (.take i ..)) _ => LoadLayout p.wordWidth s.heap t.heap ft r i
  | .step (.ghost op) _ => GhostLayout p.wordWidth s t ft r op
  | .step (.effect op) _ => EffLayout p.wordWidth s t ft r c op
  | .branch (.brMatch k i ..) _ => MatchLayout p s t r k i
  | .call k .. | .tailCall k .. => CodeLayout p.wordWidth s.heap t.heap r k
  | _ => True

private theorem changingHint (s : ConcState) (ft r mm op)
    (sched : {c with allocAddr := d.allocAddr} = d) :
    Conc.effect ww ft mm c s r op = Conc.effect ww ft mm d s r op := by
  obtain ⟨_,_,_,_,_,_⟩ := c
  obtain ⟨_,_,_,_,_,_⟩ := d
  cases sched
  cases op <;> first | rfl | unfold Conc.effect Conc.cas; rfl

private theorem transition (e : PlacementSim p s t) (sh : Geometry p.wordWidth s.heap.raw t.heap.raw)
    (no : p.hasExtern = false) (sched : {c with allocAddr := d.allocAddr} = d)
    (req : Request p.wordWidth s t c d r) (safe : Safe r.expr) (pl : ReadLayout p s t ft r c r.expr)
    (mm ext limit) :
    Option.Rel (Changed p) (Conc.transition p ft mm ext limit s r c)
      (Conc.transition p ft mm ext limit t r d) := by
  unfold Conc.transition
  cases pc : r.expr <;> rw [pc] at safe pl
  case step i next =>
    cases i with
    | pure op args dst =>
      have eq : Conc.evalPure p.wordWidth ft s.heap.raw r args op = Conc.evalPure p.wordWidth ft t.heap.raw r args op := by
        cases op <;> first | rfl | cases safe | skip
        all_goals
          cases args <;> try rfl
          rename_i tail
          cases tail <;> try rfl
          all_goals rename_i rest; cases rest <;> try rfl
          all_goals rename_i more; cases more <;> rfl
      apply rewriteBind eq
      intros
      exact .some ⟨e,rfl⟩
    | mem op =>
      unfold Request at req
      rw [pc] at req
      apply memory e sh
      cases op <;> first | exact pl | exact req | trivial
    | ghost op =>
      apply ghost e
      cases op <;> first | exact pl | trivial
    | effect op =>
      dsimp only
      rw [← changingHint t ft _ mm op sched]
      apply effect e sh
      cases op <;> first | exact pl | trivial
  case call => exact call e _ _ pl no _ _ _
  case tailCall =>
    apply same; intros
    apply rewriteBind (enter e.heap pl _)
    intros
    exact .some ⟨e,rfl⟩
  case threadJoin =>
    rw [e.threads]
    repeat' (apply same; intros)
    exact .some ⟨{e with threads := rfl},rfl⟩
  case branch cond arms =>
    unfold Request at req
    rw [pc] at req
    have rq : Request p.wordWidth s t c d {r with expr := .branch cond []} := by cases cond <;> exact req
    have bl : BranchLayout p s t r cond := by
      cases cond <;> first | trivial | exact pl | exact Prog.poolCast_align1 safe | cases safe
    apply bind (branch e cond ft sched rq bl)
    rintro ⟨i,u,x,a⟩ ⟨j,v,y,b⟩ ⟨ij,uv,xy⟩
    change i = j at ij
    change x = y at xy
    subst j; subst y
    apply same; intros
    exact .some ⟨uv,rfl⟩
  case ret => exact resume e _ _
  case exit => apply same; intros; exact .some ⟨{e with status := rfl},rfl⟩
  case trap => exact .some ⟨{e with status := rfl},rfl⟩
  case jp =>
    refine .some ⟨e,rfl⟩
  all_goals
    repeat' (apply same; intros)
    exact .some ⟨e,rfl⟩


def Reads (p : Prog) (types : ProgTypes) (s t : ConcState) (c : SchedChoice) :=
  ∀ r ft, s.threads.find? c.tid = some r → r.completed = none → r.joined = false →
    r.tid = c.tid → types.get r.funcId = some ft → ReadLayout p s t ft r c r.expr

inductive Steps (p : Prog) : StepResult → StepResult → Prop where
  | stuck : Steps p .stuck .stuck
  | ok {s t a b} : PlacementSim p s t → Steps p (.ok s a) (.ok t b)

variable {types : ProgTypes} {mmio : MmioOracle} {ext : ExternOracle} {limit : Nat}

theorem geometry (wf : ConcStateWf p types s) (run : s.status = .running) :
    s.heap.raw.wellFormed p.wordWidth = true := by
  obtain ⟨env,g,_,valid⟩ := wf.model run
  exact (valid.heap _ (packLogExt_refl _) valid.history).heap.geometry

end Placement

theorem stepConc_placement_sim {p : Prog} {types : ProgTypes} {s t : ConcState}
    {c d : SchedChoice} (mmio : MmioOracle) (ext : ExternOracle) (limit : Nat)
    (no : p.hasExtern = false) (e : PlacementSim p s t)
    (ws : ConcStateWf p types s) (wt : ConcStateWf p types t)
    (comp : AllocCompat p.wordWidth s t c d)
    (control : ∀ r, s.threads.find? c.tid = some r → Safe r.expr)
    (layout : Reads p types s t c) :
    Steps p (stepConc p types mmio ext limit s c) (stepConc p types mmio ext limit t d) := by
  have tid : c.tid = d.tid :=
    congrArg (a₁ := {c with allocAddr := d.allocAddr}) SchedChoice.tid comp.same
  unfold stepConc
  rw [← tid,← e.status,← e.threads]
  cases run : s.status <;> try exact .stuck
  cases hit : s.threads.find? c.tid with
  | none => exact .stuck
  | some r =>
    dsimp only
    split
    · exact .stuck
    rename_i active
    obtain ⟨pair,id⟩ := Bool.or_eq_false_iff.mp (Bool.eq_false_iff.mpr active)
    obtain ⟨ready,joined⟩ := Bool.or_eq_false_iff.mp pair
    have ready' : r.completed = none := by cases h : r.completed <;> rw [h] at ready <;> first | rfl | cases ready
    have id' : r.tid = c.tid := by
      apply Nat.beq_eq.mp
      change (!(r.tid == c.tid)) = false at id
      cases b : r.tid == c.tid <;> first | exact b | rw [b] at id; cases id
    cases get : types.get r.funcId with
    | none => exact .stuck
    | some ft =>
      dsimp only
      have sh : Geometry p.wordWidth s.heap.raw t.heap.raw :=
        ⟨e.heap.image.shape,geometry ws run,geometry wt (e.status.symm.trans run)⟩
      have rel := Placement.transition e sh no comp.same (comp.request _ hit) (control _ hit)
        (layout _ _ hit ready' joined id' get) mmio ext limit
      generalize Conc.transition p ft mmio ext limit s r c = x at rel ⊢
      generalize Conc.transition p ft mmio ext limit t r d = y at rel ⊢
      cases rel with
      | none => exact .stuck
      | @some a b eq =>
        obtain ⟨u,i,_⟩ := a
        obtain ⟨v,j,_⟩ := b
        obtain ⟨uv,ij⟩ := eq
        dsimp at uv ij
        refine .ok {uv with threads := ?_}
        dsimp; rw [uv.threads,ij]

namespace Placement
variable {p : Prog} {types : ProgTypes} {mmio : MmioOracle} {ext : ExternOracle} {limit : Nat}
variable {ww : WordWidth}
  {s t : ConcState} {c d : SchedChoice}

/-- The one-choice prefix of runSteps, including the absorbing terminal cases. -/
def advance (p : Prog) (types : ProgTypes) (mmio : MmioOracle) (ext : ExternOracle)
    (limit : Nat) (s : ConcState) (c : SchedChoice) :=
  runSteps p types mmio ext limit s [c]

theorem run_cons (cs) :
    runSteps p types mmio ext limit s (c::cs) =
      runSteps p types mmio ext limit (advance p types mmio ext limit s c) cs := by
  unfold advance
  conv => rhs; arg 6; rw [runSteps]
  rw [runSteps]
  cases run : s.status <;> dsimp only
  · cases stepConc p types mmio ext limit s c with
    | ok => rfl
    | stuck => cases cs <;> rfl
  all_goals cases cs <;> first | rfl | rw [runSteps,run]

theorem advance_sim (e : PlacementSim p s t) (step :
    Steps p (stepConc p types mmio ext limit s c) (stepConc p types mmio ext limit t d)) :
    PlacementSim p (advance p types mmio ext limit s c) (advance p types mmio ext limit t d) := by
  unfold advance
  conv => rhs; rw [runSteps]
  rw [runSteps,← e.status]
  cases s.status <;> try exact e
  dsimp only
  generalize stepConc p types mmio ext limit s c = x at step ⊢
  generalize stepConc p types mmio ext limit t d = y at step ⊢
  cases step with
  | stuck => exact {e with status := rfl}
  | ok h => exact h


/-- Pair the choices at each prefix, including any unused suffix. -/
def Along (p : Prog) (types : ProgTypes) (mmio : MmioOracle) (ext : ExternOracle) (limit : Nat)
    (P : ConcState → ConcState → SchedChoice → SchedChoice → Prop)
    (s t : ConcState) : List SchedChoice → List SchedChoice → Prop
  | [], [] => True
  | c::cs, d::ds => P s t c d ∧ Along p types mmio ext limit P
      (advance p types mmio ext limit s c) (advance p types mmio ext limit t d) cs ds
  | _, _ => False

def WellFormed (p : Prog) (types : ProgTypes) (s t : ConcState) (_ _ : SchedChoice) :=
  ConcStateWf p types s ∧ ConcStateWf p types t



private theorem bodySafe {k f} (addr : p.usesAddrObs = false) (hit : p.lookupFunc? k = some f) :
    Safe f.body := by
  have mem := List.mem_of_find?_eq_some hit
  clear hit
  unfold Prog.usesAddrObs at addr
  generalize p.funcs = fs at mem addr
  induction fs with
  | nil => cases mem
  | cons a fs ih =>
    rw [List.any_cons, Bool.or_eq_false_iff] at addr
    rcases List.mem_cons.mp mem with rfl|m
    · exact addr.1
    · exact ih m addr.2

private def Loop (o : Option JoinTarget) := ∀ j, o = some j → Safe j.2

private structure Ctrl (joins : SortedMap JoinId JoinTarget)
    (loops : SortedMap JoinId (Option JoinTarget)) (loop : Option JoinTarget) : Prop where
  jump : ∀ k j, joins.find? k = some j → Safe j.2
  saved : ∀ k, Loop ((loops.find? k).getD none)
  current : Loop loop

private theorem Ctrl.insert {js ls o} (h : Ctrl js ls o) (k ps body) (ok : Safe body) :
    Ctrl (js.insert k (ps,body)) (ls.insert k o) o := by
  refine ⟨?_,?_,h.current⟩
  · intro j a e
    by_cases eq : j = k
    · subst j; rw [SortedMap.find?_insert_same] at e; cases e; exact ok
    rw [SortedMap.find?_insert_ne _ _ eq] at e; exact h.jump _ _ e
  · intro j
    by_cases eq : j = k
    · subst j; rw [SortedMap.find?_insert_same]; exact h.current
    rw [SortedMap.find?_insert_ne _ _ eq]; exact h.saved _

private def Saved (f : ConcFrame) := Safe f.next ∧ Ctrl f.joins f.joinLoops f.loopTarget

private def Good (r : ThreadState) := Safe r.expr ∧ Ctrl r.joins r.joinLoops r.loopTarget ∧
  ∀ f ∈ r.callStack, Saved f

def GoodTable (ts : SortedMap Nat ThreadState) :=
  ∀ k r, ts.find? k = some r → Good r

private theorem GoodTable.insert {ts k r} (h : GoodTable ts) (ok : Good r) :
    GoodTable (ts.insert k r) := by
  intro j u find
  by_cases eq : j = k
  · subst j; rw [SortedMap.find?_insert_same] at find; cases find; exact ok
  rw [SortedMap.find?_insert_ne _ _ eq] at find; exact h _ _ find

private theorem foldGood {α : Type} {r : ThreadState} {f : ThreadState → α → ThreadState}
    {xs : List α} (g : Good r) (keep : ∀ u a, Good u → Good (f u a)) :
    Good (xs.foldl f r) := by
  induction xs generalizing r with
  | nil => exact g
  | cons a xs ih => exact ih (keep _ _ g)

variable {u : ThreadState}

private theorem Good.bindVals {ds vs} (g : Good r) (h : r.bindVals ds vs = some u) : Good u := by
  obtain ⟨_,_,h⟩ := option_bind_some h
  cases h
  exact foldGood g (by rintro _ ⟨_,_⟩ a; exact a)

private theorem Good.moves {ds rs} (g : Good r) (h : r.moves ds rs = some u) : Good u := by
  obtain ⟨_,_,h⟩ := option_bind_some h
  obtain ⟨_,_,h⟩ := option_bind_some h
  cases h; exact g

private theorem Good.unpack {ds rs zs} (g : Good r) (h : r.unpack rs ds zs = some u) : Good u := by
  obtain ⟨_,mv,h⟩ := option_bind_some h
  cases h
  exact foldGood (g.moves mv) (fun _ _ a => a)

private theorem startGood {k f i vs} (addr : p.usesAddrObs = false)
    (hit : p.lookupFunc? k = some f) (h : Conc.startThread i f vs = some u) : Good u := by
  unfold Conc.startThread at h
  refine Good.bindVals ?_ h
  refine ⟨bodySafe addr hit, ?_, ?_⟩
  · constructor
    · intro _ _ e; cases e
    · intro _ _ e; cases e
    · intro _ e; cases e
  · intro _ m; cases m

variable {α β : Type}

def Post (P : α → Prop) (x : Option α) := ∀ z, x = some z → P z

theorem postBind {P : β → Prop} {x : Option α} {k : α → Option β}
    (h : ∀ a, x = some a → Post P (k a)) : Post P (x >>= k) := by
  intro z eq
  obtain ⟨a,e,eq⟩ := option_bind_some eq
  exact h a e _ eq

theorem postSome {P : α → Prop} {a : α} (h : P a) : Post P (some a) := by
  intro z eq; cases eq; exact h

theorem postNone {P : α → Prop} : Post P none := by intros _ eq; cases eq

private def OK (x : Conc.Change) := GoodTable x.1.threads ∧ Good x.2.1


theorem GoodTable.init {args code start} (addr : p.usesAddrObs = false)
    (init : initConcState p args code start = some s) : GoodTable s.threads := by
  obtain ⟨_,_,init⟩ := option_bind_some init
  obtain ⟨_,hit,init⟩ := option_bind_some init
  obtain ⟨_,_,init⟩ := option_bind_some init
  obtain ⟨_,started,init⟩ := option_bind_some init
  cases init
  exact GoodTable.insert (by intro _ _ e; cases e) (startGood addr hit started)

private theorem Good.next {next} (g : Good r) (safe : Safe next) :
    Good {r with expr := next} := ⟨safe,g.2⟩

private theorem goodLoad (tab : GoodTable s.threads) (g : Good r) (ft i ds) :
    Post OK (Conc.load ww ft s r i ds) := by
  apply postBind
  intro ty _
  cases ty <;> try exact postNone
  apply postBind; rintro ⟨_,_⟩ _
  apply postBind; intro _ _
  apply postBind; intro _ _
  apply postBind; intro _ _
  apply postBind; intro u eq
  apply postSome
  exact ⟨tab,foldGood (g.bindVals eq) (by rintro _ ⟨_,_⟩ a; exact a)⟩

private theorem goodStore (tab : GoodTable s.threads) (g : Good r) (i delta bs) :
    Post OK (Conc.store s r i delta bs) := by
  apply postBind; rintro ⟨_,_⟩ _
  apply postBind; rintro ⟨_,_⟩ _
  exact postSome ⟨tab,g⟩

private theorem goodAlloc (tab : GoodTable s.threads) (g : Good r) (a n al len i dst stack) :
    Post OK (Conc.allocate ww s r a n al len i dst stack) := by
  apply postBind; rintro ⟨_,_⟩ _
  cases stack <;> exact postSome ⟨tab,g⟩

private theorem goodFree (tab : GoodTable s.threads) (g : Good r) (i stack) :
    Post OK (Conc.free s r i stack) := by
  apply postBind; rintro ⟨_,_|_⟩ _
  · apply postBind; intro _ _
    apply postBind; intro _ _
    apply postBind; intro _ _
    split
    · exact postSome ⟨tab,g⟩
    split
    · apply postBind; intro _ _; exact postSome ⟨tab,g⟩
    exact postNone
  exact postNone

private theorem goodMemory (tab : GoodTable s.threads) (g : Good r) (ft op) :
    Post OK (Conc.memory p ft limit c s r op) := by
  cases op with
  | load | take => exact goodLoad tab g _ _ _
  | popStack | freeCell => exact goodFree tab g _ _
  | pushStack =>
    unfold Conc.memory
    dsimp only
    split
    · exact postSome ⟨tab,g⟩
    exact goodAlloc tab g _ _ _ _ _ _ _
  | store | put =>
    apply postBind; intro ty _
    cases ty <;> try exact postNone
    apply postBind; intro _ _
    apply postBind; intro _ _
    exact goodStore tab g _ _ _
  | putTag =>
    apply postBind; intro _ _
    dsimp only
    split
    · exact postSome ⟨tab,g⟩
    exact goodStore tab g _ _ _
  | mkPack _ _ _ _ _ tag =>
    apply postBind; intro _ _
    apply postBind; intro _ _
    apply postBind; intro _ eq
    cases tag <;> apply postSome <;> exact ⟨tab,foldGood (g.moves eq) (fun _ _ a => a)⟩
  | openPack =>
    apply postBind; intro _ eq
    exact postSome ⟨tab,g.unpack eq⟩
  | ptrSplit =>
    apply postBind; rintro ⟨_,_⟩ _
    apply postBind; intro _ eq
    apply postBind; intro _ _
    have gu := g.moves eq
    exact postSome ⟨tab,gu⟩
  | ptrJoin | mkClosure =>
    apply postBind; intro _ eq
    exact postSome ⟨tab,g.moves eq⟩
  | ptrField | staticPtr =>
    apply postBind; intro _ _
    apply postBind; intro _ _
    apply postBind; intro _ _
    apply postBind; intro _ _
    exact postSome ⟨tab,g⟩
  | splitCut | splitIdxPos | lenJoin =>
    apply postBind; intro _ _
    apply postBind; intro _ _
    exact postSome ⟨tab,g⟩
  | lenBytes | mkFnPtr =>
    apply postBind; intro _ _
    exact postSome ⟨tab,g⟩
  | oneLen | zeroLen => exact postSome ⟨tab,g⟩

private theorem goodGhost (tab : GoodTable s.threads) (g : Good r) (ft op) :
    Post OK (Conc.ghost ww ft s r op) := by
  cases op with
  | castPosVal | castMem | uncastMem =>
    apply postBind; intro _ eq
    exact postSome ⟨tab,g.moves eq⟩
  | deposit =>
    apply postBind; intro _ _
    apply postBind; intro _ eq
    exact postSome ⟨tab,g.moves eq⟩
  | promoteAtomic =>
    apply postBind; intro cap _
    cases cap <;> try exact postNone
    apply postBind; rintro ⟨_,_⟩ _
    apply postBind; intro _ _
    apply postBind; intro _ _
    split
    · apply postBind; rintro ⟨_,_,_⟩ _
      exact postSome ⟨tab,g⟩
    exact postNone
  | demoteAtomic =>
    apply postBind; intro cap _
    cases cap <;> try exact postNone
    apply postBind; rintro ⟨_,_⟩ _
    apply postBind; intro _ _
    exact postSome ⟨tab,g⟩
  | _ => exact postSome ⟨tab,g⟩

private theorem goodObserve (tab : GoodTable s.threads) (g : Good r) (i ord m ds vs) :
    Post (fun x => GoodTable x.1.threads ∧ Good x.2) (Conc.observe s r i ord m ds vs) := by
  apply postBind; intro _ eq
  have good := Good.bindVals (r := r.advance _) g eq
  cases ord <;> apply postSome <;> first | exact ⟨tab,good⟩ |
    exact ⟨tab,foldGood (r := ThreadState.acquire _ _) good (fun _ _ a => a)⟩

private theorem goodWrite (g : Good r) (sc : Bool) (v w : View) :
    Good ((if sc then r.advance v else r).wrote w) := by
  cases sc <;> exact g

private theorem goodPublish (tab : GoodTable s.threads) (g : Good r) (i ord bs) :
    Post (fun x => GoodTable x.1.threads ∧ Good x.2.1) (Conc.publish s r i ord bs) := by
  apply postBind; rintro ⟨_,_⟩ _
  apply postBind; intro _ _
  dsimp only
  split
  · apply postBind; rintro ⟨_,_⟩ _
    exact postSome ⟨tab,goodWrite g _ _ _⟩
  exact postNone

private theorem goodCas (tab : GoodTable s.threads) (g : Good r) (ft ty weak succ fail i exp des ds ok) :
    Post OK (Conc.cas ww ft c s r ty weak succ fail i exp des ds ok) := by
  apply postBind; rintro ⟨_,_⟩ _
  apply postBind; intro _ _
  apply postBind; intro _ _
  apply postBind; intro _ _
  apply postBind; intro _ _
  apply postBind; rintro ⟨s',u⟩ obs
  obtain ⟨tab',gu⟩ := goodObserve tab g _ _ _ _ _ _ obs
  dsimp only at tab' gu ⊢
  split
  · exact postSome ⟨tab',gu⟩
  apply postBind; intro _ _
  apply postBind; intro _ _
  apply postBind; intro _ _
  apply postBind; rintro ⟨_,_,_⟩ pub
  exact postSome (goodPublish tab' gu _ _ _ _ pub)

private theorem goodBarrier (tab : GoodTable s.threads) (g : Good r) (kind) :
    GoodTable (Conc.barrier s r kind).1.threads ∧ Good (Conc.barrier s r kind).2 := by
  cases kind with
  | compiler => exact ⟨tab,g⟩
  | mem ord _ => cases ord <;> dsimp only [Conc.barrier, Verify.gaining, Good, ThreadState.advance, ThreadState.acquire] <;> exact ⟨tab,g⟩
  | globalExpedited =>
    dsimp only [Conc.barrier, Verify.gaining, Good, ThreadState.advance, ThreadState.acquire]
    suffices ∀ (xs : List (Nat × ThreadState)) (ts : SortedMap Nat ThreadState),
        (∀ x ∈ xs, Good x.2) → GoodTable ts →
        GoodTable (xs.foldl (fun a (k,b) => a.insert k (b.acquire (r.advance r.acqView).curView)) ts) by
      exact ⟨this (s.threads.entries.filter fun x => x.2.completed.isNone) _ (by
        rintro ⟨k,b⟩ mem
        exact tab k b ((SortedMap.find?_eq_some_iff_mem ..).mpr (List.mem_filter.mp mem).1)) tab,g⟩
    intro xs
    induction xs with
    | nil => exact fun _ _ h => h
    | cons x xs ih =>
      intro ts all h
      exact ih _ (fun _ m => all _ (.tail _ m)) (h.insert (all _ (.head _)))

private theorem goodEffect (tab : GoodTable s.threads) (g : Good r) (ft op) :
    Post OK (Conc.effect ww ft mmio c s r op) := by
  cases op with
  | atomicCas => exact goodCas tab g _ _ _ _ _ _ _ _ _ _
  | atomicLoad =>
    apply postBind; intro _ _
    apply postBind; intro _ _
    apply postBind; rintro ⟨_,_⟩ obs
    exact postSome (goodObserve tab g _ _ _ _ _ _ obs)
  | atomicStore =>
    apply postBind; intro _ _
    apply postBind; intro _ _
    apply postBind; rintro ⟨_,_,_⟩ pub
    exact postSome (goodPublish tab g _ _ _ _ pub)
  | atomicRmw =>
    apply postBind; intro _ _
    apply postBind; intro _ _
    apply postBind; intro _ _
    apply postBind; intro _ _
    apply postBind; rintro ⟨s',u⟩ obs
    obtain ⟨tab',gu⟩ := goodObserve tab g _ _ _ _ _ _ obs
    apply postBind; rintro ⟨_,_,_⟩ pub
    exact postSome (goodPublish (s := s') (r := u) tab' gu _ _ _ _ pub)
  | fence kind =>
    apply postBind; intro _ _
    apply postBind; intro _ _
    apply postBind; intro _ eq
    have pair := goodBarrier tab g kind
    exact postSome ⟨pair.1,pair.2.bindVals eq⟩
  | cpuRelax => exact postSome ⟨tab,g⟩
  | mmioStore | atomicWaitEq =>
    apply postBind; intro _ _
    apply postBind; intro _ _
    exact postSome ⟨tab,g⟩
  | _ => apply postBind; intro _ _; exact postSome ⟨tab,g⟩


private theorem goodMatch (tab : GoodTable s.threads) (g : Good r) (ft k i specs) :
    Post (fun x => OK x.2) (Conc.matchArm p ft s r k i specs) := by
  apply postBind; intro ty hit
  clear hit
  cases ty <;> try exact postNone
  rename_i ty owner _ _
  cases ty <;> try exact postNone
  apply postBind; intro _ _
  apply postBind; intro _ _
  apply postBind; rintro ⟨_,_⟩ _
  apply postBind; intro _ _
  apply postBind; intro _ _
  apply postBind; intro _ _
  cases owner <;> cases specs <;> try exact postNone
  all_goals
    apply postBind; intro _ _
    first
    | exact postSome ⟨tab,g⟩
    | apply postBind; intro _ _
      exact postSome ⟨tab,foldGood g (by rintro _ ⟨⟨_,_⟩,_⟩ a; exact a)⟩

private theorem goodNarrow (addr : p.usesAddrObs = false) (tab : GoodTable s.threads)
    (g : Good r) (ft cond) (safe : Safe (.branch cond [])) :
    Post (fun x => OK x.2) (Conc.narrow p ft c s r cond) := by
  cases cond with
  | brAligned | brAdj => cases safe
  | brPoolCastPod =>
    have al := ElemTy.align?_of_isAlign1 (ww := p.wordWidth) (schema := p.schema) (Prog.poolCast_align1 safe)
    rw [Conc.narrow,al]
    apply postBind; intro _ _
    dsimp only [Option.bind_eq_bind,Option.bind_some,ite_eq_left (show (1 == 1) = true by rfl)]
    apply postBind; intro _ _
    apply postBind; intro _ mv
    have moved := g.moves mv
    split
    · exact postSome ⟨tab,moved⟩
    exact postSome ⟨tab,g⟩
  | brHasFeat => exact postSome ⟨tab,g⟩
  | brSwitch => apply postBind; intro _ _; exact postSome ⟨tab,g⟩
  | brMatch => exact goodMatch tab g _ _ _ _
  | brOpenPack =>
    apply postBind; intro _ _
    apply postBind; intro _ _
    apply postBind; intro _ _
    apply postBind; intro _ eq
    exact postSome ⟨tab,g.unpack eq⟩
  | brSpawn =>
    unfold Conc.narrow
    dsimp only
    split
    · exact postSome ⟨tab,g⟩
    apply postBind; intro ch eq
    obtain ⟨_,hit,eq⟩ := option_bind_some eq
    obtain ⟨_,_,eq⟩ := option_bind_some eq
    obtain ⟨_,start,eq⟩ := option_bind_some eq
    cases eq
    have child := startGood addr hit start
    exact postSome ⟨tab.insert child,g⟩
  | brAllocCell =>
    apply postBind; intro _ _
    split
    · exact postSome ⟨tab,g⟩
    apply postBind; intro _ _
    split
    · exact postSome (goodAlloc tab g _ _ _ _ _ _ _ _ (by assumption))
    exact postSome ⟨tab,g⟩
  | brLt | brLe =>
    apply postBind; intro _ _
    apply postBind; intro _ _
    apply postBind; intro _ eq
    dsimp only
    split
    · exact postSome ⟨tab,g.moves eq⟩
    exact postSome ⟨tab,g⟩
  | brNz =>
    apply postBind; intro _ _
    apply postBind; intro ty hit
    clear hit
    cases ty <;> try exact postNone
    case' bits b => cases b <;> try exact postNone
    all_goals
      first
      | dsimp only; split <;> exact postSome ⟨tab,g⟩
      | apply postBind; intro _ eq
        dsimp only
        split
        · exact postSome ⟨tab,g.moves eq⟩
        exact postSome ⟨tab,g⟩
  | brLtIdx =>
    apply postBind; intro _ _
    apply postBind; intro _ _
    apply postBind; intro _ _
    dsimp only
    split <;> exact postSome ⟨tab,g⟩
  | brUnconsLen | brTakeBytes | brDivLen =>
    apply postBind; intro _ _
    dsimp only
    split <;> exact postSome ⟨tab,g⟩

private theorem goodEnter (addr : p.usesAddrObs = false) (g : Good r) (h k rs) :
    Post Good (Conc.enter p h r k rs) := by
  unfold Conc.enter
  cases k <;> dsimp only [Option.bind_eq_bind,Option.bind_some,pure]
  case extern => exact postNone
  case' indirect =>
    apply postBind; intro _ _
    apply postBind; intro _ _
  case' closure =>
    apply postBind; rintro ⟨_,_⟩ _
    apply postBind; intro _ _
    apply postBind; intro _ _
    apply postBind; intro _ _
  all_goals
    apply postBind; intro _ hit
    apply postBind; intro _ _
  case' closure =>
    split <;> try exact postNone
    apply postBind; intro _ _
  all_goals
    apply postBind; intro _ start
    have child := startGood addr hit start
    exact postSome ⟨child.1,child.2.1,g.2.2⟩

private theorem goodCall (addr : p.usesAddrObs = false) (no : p.hasExtern = false)
    (tab : GoodTable s.threads) (g : Good r) (k rs ds next) (ok : Safe next) :
    Post OK (Conc.call p ext limit s r k rs ds next) := by
  unfold Conc.call
  dsimp only
  split
  · exact postSome ⟨tab,g⟩
  cases k with
  | extern => rw [no]; exact postNone
  | _ =>
    apply postBind; intro _ enter
    have child := goodEnter addr g _ _ _ _ enter
    refine postSome ⟨tab,child.1,child.2.1,?_⟩
    intro f m
    cases m with
    | head => exact ⟨ok,g.2.1⟩
    | tail _ mem => exact g.2.2 _ mem

private theorem goodResume (tab : GoodTable s.threads) (g : Good r) (rs) :
    Post OK (Conc.resume ww s r rs) := by
  apply postBind; intro _ _
  apply postBind; intro _ _
  split
  · exact postSome ⟨tab,g⟩
  rename_i f fs eq
  have stack := g.2.2
  rw [eq] at stack
  obtain ⟨next,ctrl⟩ := stack _ (.head _)
  apply postBind; intro _ _
  exact postSome ⟨tab,next,ctrl,fun _ m => stack _ (.tail _ m)⟩

private theorem goodJump (tab : GoodTable s.threads) (g : Good r) (target rs)
    (safe : Safe target.2) : Post OK (Conc.jump s r target rs) := by
  apply postBind; intro _ eq
  exact postSome ⟨tab,(g.moves eq).next safe⟩

private theorem safeArm {arms i e} (safe : armUses arms = false)
    (get : listGet arms i = some e) : Safe e := by
  induction arms generalizing i with
  | nil => cases get
  | cons a es ih =>
    obtain ⟨hd,tl⟩ := Bool.or_eq_false_iff.mp safe
    cases i with
    | zero => cases get; exact hd
    | succ => exact ih tl get


private theorem goodTransition (addr : p.usesAddrObs = false) (no : p.hasExtern = false)
    (tab : GoodTable s.threads) (g : Good r) (ft) :
    Post OK (Conc.transition p ft mmio ext limit s r c) := by
  have safe := g.1
  have ctrl := g.2.1
  unfold Conc.transition
  cases pc : r.expr <;> rw [pc] at safe
  case step instr next =>
    have gn := g.next (next := next) (Bool.or_eq_false_iff.mp safe).2
    cases instr with
    | pure => apply postBind; intro _ _; exact postSome ⟨tab,gn⟩
    | ghost => exact goodGhost tab gn _ _
    | mem => exact goodMemory tab gn _ _
    | effect => exact goodEffect tab gn _ _
  case call =>
    rw [Safe, Prog.uses] at safe
    exact goodCall addr no tab g _ _ _ _ (Bool.or_eq_false_iff.mp safe).2
  case tailCall =>
    apply postBind; intro _ _
    apply postBind; intro _ eq
    exact postSome ⟨tab,goodEnter addr g _ _ _ _ eq⟩
  case ret => exact goodResume tab g _
  case threadJoin =>
    apply postBind; intro _ _
    apply postBind; intro _ hit
    apply postBind; intro _ _
    apply postBind; intro _ _
    apply postBind; intro _ eq
    have gu := Good.bindVals (r := r.advance _) g eq
    have child := tab _ _ hit
    rw [Safe, Prog.uses] at safe
    exact postSome ⟨tab.insert child,(Bool.or_eq_false_iff.mp safe).2,gu.2⟩
  case jp =>
    rw [Safe, Prog.uses] at safe
    obtain ⟨body,next⟩ := Bool.or_eq_false_iff.mp (Bool.or_eq_false_iff.mp safe).2
    exact postSome ⟨tab,next,ctrl.insert _ _ _ body,g.2.2⟩
  case jmp j _ _ _ =>
    apply postBind; intro _ hit
    apply goodJump tab _ _ _ (ctrl.jump _ _ hit)
    exact ⟨safe,{ctrl with current := ctrl.saved j},g.2.2⟩
  case loop =>
    have body := (Bool.or_eq_false_iff.mp (by rw [Safe, Prog.uses] at safe; exact safe)).2
    refine goodJump tab ?_ _ _ ?_
    · exact ⟨safe,{ctrl with current := by intro _ eq; cases eq; exact body},g.2.2⟩
    · exact body
  case contLoop =>
    apply postBind; intro _ hit
    exact goodJump tab g _ _ (ctrl.current _ hit)
  case branch cond arms =>
    obtain ⟨head,tail⟩ := Bool.or_eq_false_iff.mp safe
    have ok : Safe (.branch cond []) := by
      apply Bool.or_eq_false_iff.mpr
      exact ⟨by cases cond <;> exact head,rfl⟩
    apply postBind; rintro ⟨i,s',u,ev⟩ arm
    apply postBind; intro _ get
    have gu := goodNarrow addr tab g ft cond ok _ arm
    exact postSome ⟨gu.1,safeArm tail get,gu.2.2⟩
  case exit => apply postBind; intro _ _; exact postSome ⟨tab,g⟩
  case trap => exact postSome ⟨tab,g⟩

theorem GoodTable.step {ev} (tab : GoodTable s.threads) (addr : p.usesAddrObs = false)
    (no : p.hasExtern = false) (step : stepConc p types mmio ext limit s c = .ok t ev) :
    GoodTable t.threads := by
  unfold stepConc at step
  split at step <;> try contradiction
  rename_i r _ hit
  split at step <;> try contradiction
  split at step <;> try contradiction
  split at step <;> try contradiction
  rename_i eq
  have good := goodTransition addr no tab (tab _ r hit) _ _ eq
  cases step
  exact good.1.insert good.2

private theorem GoodTable.advance (tab : GoodTable s.threads) (addr : p.usesAddrObs = false)
    (no : p.hasExtern = false) :
    GoodTable (Placement.advance p types mmio ext limit s c).threads := by
  unfold Placement.advance
  rw [runSteps]
  cases s.status <;> try exact tab
  dsimp only
  cases step : stepConc p types mmio ext limit s c with
  | stuck => exact tab
  | ok => exact tab.step addr no step

def ReadObligation (p : Prog) (types : ProgTypes) (s t : ConcState) (c _ : SchedChoice) :=
  PlacementSim p s t → Reads p types s t c

private theorem runGood {cs ds} (addr : p.usesAddrObs = false) (no : p.hasExtern = false)
    (tab : GoodTable s.threads) (e : PlacementSim p s t)
    (comp : Along p types mmio ext limit (AllocCompat p.wordWidth) s t cs ds)
    (wf : Along p types mmio ext limit (WellFormed p types) s t cs ds)
    (reads : Along p types mmio ext limit (ReadObligation p types) s t cs ds) :
    PlacementSim p (runSteps p types mmio ext limit s cs) (runSteps p types mmio ext limit t ds) := by
  induction cs generalizing s t ds with
  | nil => cases ds with
    | nil => exact e
    | cons => exact False.elim comp
  | cons c cs ih =>
    cases ds with
    | nil => exact False.elim comp
    | cons d ds =>
      rw [Along] at comp wf reads
      have ctrl := fun r hit => (tab c.tid r hit).1
      rw [run_cons,run_cons (s := t)]
      exact ih (tab.advance addr no) (advance_sim e (stepConc_placement_sim mmio ext limit no e
        wf.1.1 wf.1.2 comp.1 ctrl (reads.1 e))) comp.2 wf.2 reads.2

theorem runSteps_placement_sim {cs ds code start args} (addr : p.usesAddrObs = false)
    (no : p.hasExtern = false) (init : initConcState p args code start = some s)
    (e : PlacementSim p s t)
    (comp : Along p types mmio ext limit (AllocCompat p.wordWidth) s t cs ds)
    (wf : Along p types mmio ext limit (WellFormed p types) s t cs ds)
    (reads : Along p types mmio ext limit (ReadObligation p types) s t cs ds) :
    PlacementSim p (runSteps p types mmio ext limit s cs) (runSteps p types mmio ext limit t ds) :=
  runGood addr no (GoodTable.init addr init) e comp wf reads

end Placement

-- Typed provenance
namespace Placement
variable {ww : WordWidth}

/-- Byte claims are independent of concrete placement. A book may record a
subset of the physical bytes, for instance after ownership is relinquished. -/
structure TagBook where
  byte : Loc → Nat → ByteVal → Prop
  msg : Nat → List ByteVal → Prop

abbrev MsgMap := List (List ByteVal)

structure TagBook.Realized (B : TagBook) (m : ByteMap) (z : MsgMap) : Prop where
  byte : ∀ l i d, B.byte l i d → m.find? (l,i) = some d
  msg : ∀ j ds, B.msg j ds → z[j]? = some ds

def TagBook.range (B : TagBook) (l o : Nat) (ds : List ByteVal) :=
  ∀ i d, ds[i]? = some d → B.byte l (o+i) d

/-- The pack witness fixes all byte labels of each pointer, including
its original logical target. Non-authorized stored pointers may be dead. -/
def ElemTags (ww : WordWidth) (h : RawHeap) (ty : ElemTy P) (live : Prop) (xs : List UInt8)
    (ds : List ByteVal) : Prop :=
  match ty with
  | .pack _ _ rs => ∃ vs, h.slotBytes ww rs vs = some xs ∧
      ds = Provenance.slotData ww rs vs ∧ (live → Slots.Live h vs)
  | _ => ds = xs.map .raw

def AtomTags (ww : WordWidth) (h : RawHeap) (ty : AtomicTy P) (rs : List SlotRep)
    (live : Prop) (xs : List UInt8) (ds : List ByteVal) : Prop :=
  match ty with
  | .ptr .. => ElemTags ww h (.pack 0 ([] : List Nat) rs) live xs ds
  | _ => ds = xs.map .raw

def PlainAt (B : TagBook) (h : RawHeap) (l o n : Nat) :=
  ∃ xs, h.readBytes l o n = some xs ∧ B.range l o (xs.map .raw)

/-- A zero niche can coincide with a non-null pointer field. Its
discriminator only distinguishes zero from nonzero. -/
def DiscTags (ww : WordWidth) (h : RawHeap) (disc : DiscSpec) (xs : List UInt8) (ds : List ByteVal) :=
  ds = xs.map ByteVal.raw ∨
    ∃ delta l o, disc = .nicheZero delta ∧ ds = Provenance.pointer ww (.ptr l o) ∧
      h.slotBytes ww [.ptr] [.ptr l o] = some xs

/- Traverse inline fields only in the selected variant. Padding does not
constitute an initialized value. A package also exposes its hidden resources. -/
mutual
  inductive TagCap (p : Prog) (s : ConcState) (g : ConcGhost) (B : TagBook) :
      Inst → C → Prop where
    | mem {i t c lo hi q r u} : i.byteRange c lo hi = some r →
        resolveElem i.poolId t = some u → TagRange p s g B r u →
        TagCap p s g B i (.mem t c lo hi (.read q))
    | reclaim {i pr t c lo hi q r u} : i.byteRange c lo hi = some r →
        resolveElem i.poolId t = some u → TagRange p s g B r u →
        TagCap p s g B i (.reclaim pr t c lo hi (.read q))
    | pack {i k ps pv e pd a} : LogRef g.log i k ps pv e →
        ConcEntrySat p s.heap.raw g.pools g.log e pd a →
        (∀ c ∈ e.caps a, TagCap p s g B e.armInst c) →
        TagCap p s g B i (.packCap k ps pv)
    | tag {i k j c lo hi off n q r} : i.byteRange c lo hi = some r →
        (0 < n → PlainAt B s.heap.raw r.loc (r.lo+off) n) →
        TagCap p s g B i (.tagTok k j c lo hi off n (.read q))
    | other {i cap} : (match cap with
        | .mem _ _ _ _ (.read _) | .reclaim _ _ _ _ _ (.read _)
        | .tagTok _ _ _ _ _ _ _ (.read _) | .packCap .. => False
        | _ => True) → TagCap p s g B i cap

  inductive TagRange (p : Prog) (s : ConcState) (g : ConcGhost) (B : TagBook) :
      ByteRange → ElemTy Nat → Prop where
    | nil {l o u} : TagRange p s g B ⟨l,o,o⟩ u
    | cons {l o hi u n} : u.byteSize? p.wordWidth p.schema = some n → 0 < n →
        TagElem p s g B l o u → TagRange p s g B ⟨l,o+n,hi⟩ u →
        TagRange p s g B ⟨l,o,hi⟩ u

  inductive TagElem (p : Prog) (s : ConcState) (g : ConcGhost) (B : TagBook) :
      Loc → Nat → ElemTy Nat → Prop where
    | bits {l o b a} : PlainAt B s.heap.raw l o b.byteSize → TagElem p s g B l o (.bits b a)
    | pack {l o ps rs j e pd a xs v} : listGet g.log j = some e →
        ConcEntrySat p s.heap.raw g.pools g.log e pd a →
        DomPoolsAt g.pools v ps e.pools → StoredDisc rs pd.disc → rs.length = pd.slotCount →
        s.heap.raw.slotBytes p.wordWidth rs e.slotVals = some xs →
        s.heap.raw.readBytes l o (rs.length*p.wordWidth.byteWidth) = some xs →
        B.range l o (Provenance.slotData p.wordWidth rs e.slotVals) →
        (∀ c ∈ e.caps a, TagCap p s g B e.armInst c) →
        TagElem p s g B l o (.pack e.pid ps rs)
    | data {l o k ps cl j arm} : p.schema.lookup? k = some cl → ps.length = cl.poolArity →
        ((ElemTy.data k ps).isPod p.schema = true → PlainAt B s.heap.raw l o cl.byteSize) →
        s.heap.raw.discArm p.wordWidth l o cl.disc = some j → listGet cl.arms j = some arm →
        (let d := discRange p.wordWidth cl.disc j
         0 < d.2 → PlainAt B s.heap.raw l (o+d.1) d.2) →
        (∀ f ∈ arm.fields, ∃ u, resolveElem (DeclPool.inst (poolKey .static) ps) f.ty = some u) →
        (∀ f ∈ arm.fields, ∀ u, resolveElem (DeclPool.inst (poolKey .static) ps) f.ty = some u →
          TagElem p s g B l (o+f.off) u) → TagElem p s g B l o (.data k ps)
end

/-- A typed projection of an initialized region, with visibility recorded
at the borrowing view. No expression or schedule is involved. -/
structure Loan (ww : WordWidth) (B : TagBook) (h : ViewHeap) (v : View) (l o n : Nat) (ty : E)
    (live : Prop) : Prop where
  caught : RangeVisible h ⟨l,o,o+n⟩ v
  bytes : ∃ xs ds, h.raw.readBytes l o n = some xs ∧ B.range l o ds ∧
    ElemTags ww h.raw ty live xs ds

def Backed (x : Ctx) (t : E) (lo hi : PosExpr) : Owner PoolRef → Prop
  | .cell cell => ∃ k q, x.cap k = some (.mem t cell lo hi (.read q))
  | .pool pr _ => ∃ k, x.pool k pr = true

def Authorized (env : Env) (x : Ctx) (ty : E) :=
  ∃ ts, authorities env x ty ts = true

structure ActivationTags (p : Prog) (s : ConcState) (g : ConcGhost) (B : TagBook)
    (a : Activation) (r : ThreadState) : Prop where
  owned : ∀ k cap, a.ctx.cap k = some cap → TagCap p s g B a.inst cap
  leaf : ∀ env, index p = some env → ∀ i one ty owner lo hi l o n,
    address env a.ctx i one = some ⟨ty,owner,lo,hi⟩ → Backed a.ctx ty lo hi owner →
    r.ptr i = some (l,o) → ty.byteSize? p.wordWidth [] = some n →
    Loan p.wordWidth B s.heap (r.effView i) l o n ty (Authorized env a.ctx ty)
  disc : ∀ env, index p = some env → ∀ i one k ps owner lo hi l o cl,
    address env a.ctx i one = some ⟨.data k ps,owner,lo,hi⟩ →
    Backed a.ctx (.data k ps) lo hi owner → r.ptr i = some (l,o) →
    p.schema.lookup? k = some cl →
    let d := discRange p.wordWidth cl.disc 0
    ∃ xs ds, RangeVisible s.heap ⟨l,o+d.1,o+d.1+d.2⟩ (r.effView i) ∧
      s.heap.raw.readBytes l (o+d.1) d.2 = some xs ∧ B.range l (o+d.1) ds ∧
      DiscTags p.wordWidth s.heap.raw cl.disc xs ds
  code : ∀ env, index p = some env → ∀ i pr sid idx extras l o σ sig fs vs cs y,
    a.ctx.val i = some (.closure pr sid idx extras) → r.ptr i = some (l,o) →
    Verify.resolve env a.ctx σ (.closure i) = some (sig,fs) →
    inputs a.ctx sig vs cs σ = some y →
    RangeVisible s.heap ⟨l,o,o+p.wordWidth.byteWidth⟩ (r.effView i) ∧ PlainAt B s.heap.raw l o p.wordWidth.byteWidth
  phase : ∀ env, index p = some env → ∀ i ty cell lo hi one l o atTy,
    a.ctx.val i = some (.ptr ty (.cell cell) lo hi) →
    Backed a.ctx ty lo hi (.cell cell) → r.ptr i = some (l,o) →
    atomicElem env atTy = some ty →
    (∃ n, env.sizeOfElem ty = some n ∧ a.ctx.isV one (.isOne n lo hi) = true) →
    ByteRange.aligned ⟨l,o,o+(atTy.byteWidth p.wordWidth)⟩ s.heap.raw (atTy.byteWidth p.wordWidth) ∧
    RangeVisible s.heap ⟨l,o,o+(atTy.byteWidth p.wordWidth)⟩ r.curView ∧
    ∃ xs, s.heap.raw.readBytes l o (atTy.byteWidth p.wordWidth) = some xs

/-- An atomic pointer can only be decoded while the target authority is
available. A stored pointer may outlive that authority. -/
def TargetHeld (p : Prog) (s : ConcState) (g : ConcGhost) (obj : AtomicObjectEntry) :=
  ∃ env tid tg r et, index p = some env ∧ g.threads.find? tid = some tg ∧
    s.threads.find? tid = some r ∧ r.completed = none ∧
    resolveElem tg.inst.poolId et = some obj.elem ∧ Authorized env tg.ctx et

def ObjectReps (a : AtomicObjectEntry) :=
  match a.elem with
  | .pack _ _ rs => rs
  | _ => []

structure OwnershipTags (p : Prog) (s : ConcState) (g : ConcGhost) (B : TagBook) : Prop where
  threads : ∀ tid tg r, g.threads.find? tid = some tg → s.threads.find? tid = some r →
    r.completed = none → ActivationTags p s g B tg.toActivation r ∧
      ∀ a ∈ tg.saved, ∀ k c, a.ctx.cap k = some c → TagCap p s g B a.inst c
  rw : ∀ pid pe, g.pools.find? pid = some pe → pe.alive = true →
    ∀ q ∈ pe.rwSlices, TagRange p s g B q.toByteRange q.ty
  ro : ∀ pid pe, g.pools.find? pid = some pe → ∀ q ∈ pe.roOwned,
    ∃ ty, TagElem p s g B q.range.loc q.range.lo ty ∧
      ty.byteSize? p.wordWidth p.schema = some (q.range.hi-q.range.lo)
  objects : ∀ k a, g.atoms.find? k = some a →
    ∃ xs ds, s.heap.raw.readBytes a.loc a.phase.off a.phase.width = some xs ∧
      B.range a.loc a.phase.off ds ∧ AtomTags p.wordWidth s.heap.raw a.ty (ObjectReps a) False xs ds
  messages : ∀ k a, g.atoms.find? k = some a → ∀ j m, s.heap.msgs[j]? = some m →
    m.matchesObject a.loc a.phase.off a.phase.width k = true →
    ∃ ds, B.msg j ds ∧ AtomTags p.wordWidth s.heap.raw a.ty (ObjectReps a) (TargetHeld p s g a) m.bytes ds

/-- Old ordinary writes can overlap a new object with a different type.
The current message of each byte carries exactly the heap label. -/
def LatestTags (ms : List MemMsg) (B : TagBook) :=
  ∀ j m, ms[j]? = some m → ∀ i, m.covers m.loc i = true →
    m.ts = (historyView ms).get (m.loc,i) →
    ∃ ds d, B.msg j ds ∧ ds[i-m.off]? = some d ∧ B.byte m.loc i d

/-- The relocation table classifies each slot of the selected static arm.
Zero mass excludes even a partial overlap with a relocation. -/
def StaticSlotTag (ww : WordWidth) (st : StaticDecl) (rs : Table StaticReloc) (j : Nat) (r : SlotRep) :=
  let ptr := ∃ id k, rs.get j = some (StaticReloc.staticPtr j id k)
  match r with
  | .word _ => Static.mass ww st.relocs j ww.byteWidth = 0 ∨ ∃ f, rs.get j = some (StaticReloc.fnPtr j f)
  | .ptr => ptr
  | .optPtr => ptr ∨ (Static.mass ww st.relocs j ww.byteWidth = 0 ∧
      Verify.Image.num ⟨st.bytes.toArray,rs⟩ j ww.byteWidth = 0)

private theorem checkedSlot {e st al n rs off a x y v j known sl r}
    (ch : Static.Checked e st al n rs)
    (step : staticSlot e ⟨st.bytes.toArray,rs⟩ off a x (v,j) = some y)
    (exactMass : y.2*e.wordWidth.byteWidth = x.2*e.wordWidth.byteWidth + Static.mass e.wordWidth st.relocs (off+j*e.wordWidth.byteWidth) e.wordWidth.byteWidth)
    (rep : Verify.slot known true a v = some sl) (fit : Widens sl.rep r) :
    StaticSlotTag e.wordWidth st rs (off+j*e.wordWidth.byteWidth) r := by
  have plain {b} (repr : sl.rep = .word b) (same : y = x) : StaticSlotTag e.wordWidth st rs (off+j*e.wordWidth.byteWidth) r := by
    subst y
    have zero := Nat.add_left_cancel ((Nat.add_zero _).trans exactMass)
    rw [repr] at fit
    rcases fit with rfl | ⟨_,rfl⟩ | ⟨bad,_⟩
    · exact Or.inl zero.symm
    · exact Or.inl zero.symm
    cases bad
  cases v <;> try contradiction
  case fnPtr =>
    obtain ⟨rel,get,run⟩ := option_bind_some step
    cases rel <;> try contradiction
    have pos := (ch.reloc get).2
    change _ = off+j*e.wordWidth.byteWidth at pos
    cases rep
    rw [show ∀ k f, atReloc (.fnPtr k f) = k from fun _ _ => rfl] at pos
    rw [pos] at get
    rcases fit with rfl | ⟨bad,_⟩ | ⟨bad,_⟩
    · exact Or.inr ⟨_,get⟩
    all_goals cases bad
  case ptr _ own _ _ =>
    cases own <;> try contradiction
    rename_i pool dep
    cases pool <;> cases dep <;> try contradiction
    obtain ⟨rel,get,run⟩ := option_bind_some step
    cases rel <;> try contradiction
    have pos := (ch.reloc get).2
    rw [show ∀ k t u, atReloc (.staticPtr k t u) = k from fun _ _ _ => rfl] at pos
    rw [pos] at get
    rw [Verify.slot] at rep
    split at rep <;> try contradiction
    cases rep
    rcases fit with rfl | ⟨bad,_⟩ | ⟨_,rfl⟩
    · exact ⟨_,_,get⟩
    · cases bad
    exact Or.inl ⟨_,_,get⟩
  case bits w =>
    cases w <;> try contradiction
    obtain ⟨_,_,endStep⟩ := option_bind_some step
    cases rep
    exact plain rfl (Option.some.inj endStep).symm
  case nz =>
    obtain ⟨_,_,endStep⟩ := option_bind_some step
    cases rep
    exact plain rfl (Option.some.inj endStep).symm
  all_goals cases rep; exact plain rfl (Option.some.inj step).symm

private def StaticUse (e : Env) (st : StaticDecl) (rs : Table StaticReloc) (off : Nat)
    (ty : ElemTy DeclPool) :=
  validElem e ty = true ∧ ∃ n fuel u, e.sizeOfElem ty = some n ∧
    staticElement e ⟨st.bytes.toArray,rs⟩ fuel off ty = some u ∧
    u*e.wordWidth.byteWidth = Static.mass e.wordWidth st.relocs off n

private theorem staticRoots {p e st al n rs fuel j acc used}
    (idx : index p = some e) (sc : schemaOK e = true) (pk : packsOK e = true)
    (ch : Static.Checked e st al n rs)
    (run : staticArray e ⟨st.bytes.toArray,rs⟩ st.elemTy n fuel (j*n) acc = some used)
    (eq : used*e.wordWidth.byteWidth = acc*e.wordWidth.byteWidth + Static.mass e.wordWidth st.relocs (j*n) (fuel*n)) :
    ∀ k, j ≤ k → k < j+fuel → StaticUse e st rs (k*n) st.elemTy := by
  induction fuel generalizing j acc with
  | zero =>
    intro k lo hi
    exact False.elim (Nat.not_lt_of_ge lo hi)
  | succ fuel ih =>
    rw [staticArray] at run
    obtain ⟨u,head,tail⟩ := option_bind_some run
    have le := (Verify.Static.element_mass idx sc pk ch ch.valid ch.size head).1
    rw [← Nat.succ_mul] at tail
    have upper := (Verify.Static.all_elements idx sc pk ch tail).1
    rw [Nat.add_mul,Nat.add_assoc,Nat.succ_mul] at upper
    rw [Nat.succ_mul,Nat.add_comm (fuel*n),Static.mass_add] at eq
    have big := Nat.add_le_add_left
      (Nat.add_le_add_right le (Static.mass e.wordWidth st.relocs (j*n+n) (fuel*n))) (acc*e.wordWidth.byteWidth)
    have mid := Nat.le_antisymm upper (Nat.le_trans big (Nat.le_of_eq eq.symm))
    intro k lo hi
    cases Nat.eq_or_lt_of_le lo with
    | inl same =>
      subst k
      exact ⟨ch.valid,_,_,_,ch.size,head,Nat.add_right_cancel (Nat.add_left_cancel (mid.symm.trans eq))⟩
    | inr lt =>
      exact ih tail (by rw [Nat.add_mul,Nat.add_assoc,Nat.succ_mul]; exact mid) k lt
        (by rw [Nat.succ_add]; exact hi)

theorem staticUse {p e st al n rs off ty}
    (idx : index p = some e) (sc : schemaOK e = true) (pk : packsOK e = true)
    (ch : Static.Checked e st al n rs)
    (site : Static.Site e ⟨st.bytes.toArray,rs⟩ st n off ty) :
    StaticUse e st rs off ty := by
  induction site with
  | @root j lt =>
    refine staticRoots idx sc pk ch (j := 0) (acc := 0) (fuel := st.bytes.length/n)
      (used := st.relocs.length) (by rw [Nat.zero_mul]; exact ch.array) ?_ j (Nat.zero_le _) (by rw [Nat.zero_add]; exact lt)
    rw [Nat.zero_mul,Nat.zero_mul,Nat.zero_add,Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero ch.whole),
      Static.mass_total e.wordWidth (fun r m => (ch.offsets r m).2)]
  | @field off t ps cl a f _ get arm mem ih =>
    obtain ⟨_,_,fuel,_,size,run,eq⟩ := ih
    cases fuel with
    | zero => cases run
    | succ fuel =>
      rw [staticElement] at run
      obtain ⟨_,decl,run⟩ := option_bind_some run
      cases decl.symm.trans get
      obtain ⟨_,ga,fields⟩ := option_bind_some run
      cases ga.symm.trans arm
      rw [Env.sizeOfElem,get] at size
      cases size
      obtain ⟨spans,len,points,part⟩ := geometry_sound
        (layout_arm (Static.layout_of_get idx sc get) arm).1
      have mapped (x : FieldLayout) (m) (atX : FieldAt e cl x (x.off,m)) :
          validElem e (Static.fieldTy ps x) = true ∧ e.sizeOfElem (Static.fieldTy ps x) = some m :=
        Verify.Static.mapped_elem atX.valid atX.size
      have inv := Verify.Static.fields_mass
        len points fields (fun x _ n u atX g => by
          have pair := mapped _ _ atX
          exact (Verify.Static.element_mass idx sc pk ch pair.1 pair.2 g).1)
      rw [Nat.zero_mul,Nat.zero_add] at inv
      rw [Verify.Static.sum_partition e.wordWidth part] at eq
      obtain ⟨_,_,atF,run,eq⟩ := inv.2 (Nat.le_antisymm inv.1
        (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq eq.symm))) _ mem
      have pair := mapped _ _ atF
      exact ⟨pair.1,_,_,_,pair.2,run,eq⟩

theorem staticBits {p e st al n rs off b a}
    (idx : index p = some e) (sc : schemaOK e = true) (pk : packsOK e = true)
    (ch : Static.Checked e st al n rs)
    (site : Static.Site e ⟨st.bytes.toArray,rs⟩ st n off (.bits b a)) :
    Static.mass e.wordWidth st.relocs off b.byteSize = 0 := by
  obtain ⟨_,_,fuel,_,size,run,eq⟩ := staticUse idx sc pk ch site
  cases size
  cases fuel <;> cases run <;> exact eq.symm.trans (Nat.zero_mul _)

private theorem staticSlots {p e st al n rs off k ps reps}
    (idx : index p = some e) (sc : schemaOK e = true) (pk : packsOK e = true)
    (ch : Static.Checked e st al n rs)
    (site : Static.Site e ⟨st.bytes.toArray,rs⟩ st n off (.pack k ps reps)) :
    ∀ (j : Nat) r, reps[j]? = some r → StaticSlotTag e.wordWidth st rs (off+j*e.wordWidth.byteWidth) r := by
  have v := (staticUse idx sc pk ch site).1
  cases site.accounted idx sc pk ch with
  | pack run total =>
    obtain ⟨pd,a,_,pack⟩ := Static.packed run
    obtain ⟨known,spec⟩ := Static.pack_storage idx pack.decl v
    obtain ⟨_,arms⟩ := Static.pack_valid idx pk pack.decl
    have arm := pack.arm
    rw [listGet_eq] at arm
    rw [spec.count] at total
    obtain ⟨usedMass,padMass⟩ := Verify.Static.Packed.slot_mass ch pack
      (arms _ (List.mem_of_getElem? arm)) total
    intro j r gr
    have fit := spec.fits _ (List.mem_of_getElem? arm) j r gr
    unfold SlotFits at fit
    cases gv : a.valTypes[j]? <;> rw [gv,pack.copy] at fit
    · have lo := List.getElem?_eq_none_iff.mp gv
      have hi := (List.getElem?_eq_some_iff.mp gr).1
      rw [spec.count] at hi
      have lt : j-a.valTypes.length < pd.slotCount-a.valTypes.length :=
        Nat.lt_sub_iff_add_lt.mpr (by rw [Nat.sub_add_cancel lo]; exact hi)
      have zero := pack.zeros _ (Verify.Static.range_mem lt)
      rw [Nat.add_sub_of_le lo] at zero
      rcases (show Zeroable r from fit) with rfl | rfl
      · exact Or.inl (padMass j lo hi)
      exact Or.inr ⟨padMass j lo hi,zero⟩
    obtain ⟨sl,repr,wd⟩ := fit
    rename_i u
    have mem : a.valTypes.zipIdx[j]? = some (u,j) := by
      rw [List.getElem?_zipIdx,gv,Nat.zero_add]; rfl
    obtain ⟨_,_,step,_,eq⟩ := Verify.Static.slot_at ch pack.slots (by
      dsimp only
      rw [Nat.zero_mul,Nat.zero_add,Nat.add_zero,usedMass]) (List.mem_of_getElem? mem)
    exact checkedSlot ch step eq repr wd

/-- Keep each static's checked, typed relocation plan as well as the actual
installation. This includes nested fields of the selected arms. -/
structure StaticTags (p : Prog) (h : RawHeap) (B : TagBook) : Prop where
  checked : ∃ env, index p = some env ∧ ∀ st ∈ p.statics,
    ∃ al n rs, Static.Checked env st al n rs ∧
      (∀ off ty, Static.Site env ⟨st.bytes.toArray,rs⟩ st n off ty →
        Static.Accounted env st ⟨st.bytes.toArray,rs⟩ off ty) ∧
      (∀ off b a, Static.Site env ⟨st.bytes.toArray,rs⟩ st n off (.bits b a) →
        Static.mass env.wordWidth st.relocs off b.byteSize = 0) ∧
      (∀ off k ps reps, Static.Site env ⟨st.bytes.toArray,rs⟩ st n off (.pack k ps reps) →
        ∀ (j : Nat) r, reps[j]? = some r → StaticSlotTag env.wordWidth st rs (off+j*env.wordWidth.byteWidth) r)
  installed : ∃ base m, Provenance.Installed p.wordWidth h.staticLocs base p.statics m ∧
    ∀ l i d, m.find? (l,i) = some d → (∃ b, h.getBlock l = some b ∧ b.isStatic = true) → B.byte l i d

def ByteTagWf (p : Prog) (s : ConcState) (g : ConcGhost) (m : ByteMap) (z : MsgMap) : Prop :=
  ∃ B : TagBook, B.Realized m z ∧ StaticTags p s.heap.raw B ∧ LatestTags s.heap.msgs B ∧ OwnershipTags p s g B

namespace ByteTagWf
variable {p : Prog} {types : ProgTypes} {env : Env} {s t : ConcState} {g : ConcGhost}
  {m : ByteMap} {z : MsgMap} {B : TagBook} {r : ThreadState} {ft : FuncTypes}

private theorem guarded {q : Bool} {v} (e : (guard q : Option Unit) = some v) : q = true := by
  cases q <;> first | rfl | cases e

/-- Both directions of the initialized cell cast use this verifier rule.
Uninitialized casts carry no claim on the old bytes. -/
theorem castPod {env : Env} {x y : Ctx} {t dst ptr i j proofs src c lo hi q}
    (edge : Verify.castMem env x t dst ptr i j proofs = some y)
    (read : x.cap i = some (.mem src c lo hi (.read q))) :
    src.isPod env.schema = true ∧ t.isPod env.schema = true := by
  obtain ⟨v,val,run⟩ := option_bind_some edge
  cases v <;> try contradiction
  case ptr _ owner _ _ =>
    cases owner <;> try contradiction
    obtain ⟨⟨cap,ctx⟩,used,run⟩ := option_bind_some run
    cases (Ctx.take_inv used).1.symm.trans read
    obtain ⟨_,ok,run⟩ := option_bind_some run
    obtain ⟨_,pod,_⟩ := option_bind_some run
    have same := of_decide_eq_true (Bool.and_eq_true_iff.mp
      (Bool.and_eq_true_iff.mp (guarded ok)).1).1
    rw [← same.1]
    exact Bool.and_eq_true_iff.mp (guarded pod)

theorem uncastPoolPod {env : Env} {x y : Ctx} {dst ptr}
    (edge : Verify.ghost env x (.uncastMem dst ptr none) = some y) :
    ∃ src pr dep lo hi, x.val ptr = some (.ptr src (.pool pr dep) lo hi) ∧ src.isPod env.schema = true := by
  obtain ⟨v,val,run⟩ := option_bind_some edge
  cases v <;> try contradiction
  case ptr _ owner _ _ =>
    cases owner <;> try contradiction
    obtain ⟨_,ok,_⟩ := option_bind_some run
    exact ⟨_,_,_,_,_,val,guarded ok⟩

theorem poolCastPod {env : Env} {x count t ptr len dst n y}
    (edge : Verify.narrow env x count (.brPoolCastPod t ptr len dst n) = some y) :
    t.isPod env.schema = true := by
  obtain ⟨v,val,run⟩ := option_bind_some edge
  cases v <;> try contradiction
  case ptr _ owner _ _ =>
    cases owner <;> try contradiction
    obtain ⟨_,ok,_⟩ := option_bind_some run
    exact (Bool.and_eq_true_iff.mp (guarded ok)).2

theorem pod {l o u n} (tag : TagElem p s g B l o u)
    (plain : u.isPod p.schema = true) (size : u.byteSize? p.wordWidth p.schema = some n) :
    PlainAt B s.heap.raw l o n := by
  cases tag with
  | bits bytes => cases size; exact bytes
  | pack => cases plain
  | data get _ bytes _ _ _ _ _ =>
    rw [ElemTy.byteSize?,get] at size
    cases size; exact bytes plain

theorem addrVal {x i j ty a lo hi}
    (addr : address env x i j = some ⟨ty,a,lo,hi⟩) :
    x.val i = some (.ptr ty a lo hi) := by
  obtain ⟨v,get,run⟩ := option_bind_some addr
  cases v <;> try contradiction
  obtain ⟨_,_,run⟩ := option_bind_some run
  obtain ⟨_,_,run⟩ := option_bind_some run
  cases run
  exact get

theorem atomicAddr {x i j k sync feat ty et}
    (ok : atom env x ty i j k sync feat = some et) :
    ∃ c lo hi q, address env x i j = some ⟨et,.cell c,lo,hi⟩ ∧
      x.cap k = some (.atomic ty c lo hi q) ∧ atomicElem env ty = some et := by
  obtain ⟨⟨u,a,l,h⟩,ad,run⟩ := option_bind_some ok
  cases a <;> try contradiction
  obtain ⟨cap,_,run⟩ := option_bind_some run
  cases cap <;> try contradiction
  obtain ⟨_,gd,run⟩ := option_bind_some run
  cases run
  obtain ⟨pair,elem⟩ := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (guarded gd)).1
  exact ⟨_,_,_,_,ad,of_decide_eq_true (Bool.and_eq_true_iff.mp pair).2,of_decide_eq_true elem⟩

private theorem emptyActivation {a : Activation}
    (empty : ∀ i v, a.ctx.val i = some v → False)
    (caps : ∀ i c, a.ctx.cap i = some c → c = .stackTop 0 0 ∨ c = .effect .sync) :
    ActivationTags p s g B a r := by
  constructor
  · intro i c hit
    cases caps i c hit with
    | inl e => rw [e]; exact .other trivial
    | inr e => rw [e]; exact .other trivial
  · intro _ _ _ _ _ _ _ _ _ _ _ ok; exact (empty _ _ (addrVal ok)).elim
  · intro _ _ _ _ _ _ _ _ _ _ _ _ ok; exact (empty _ _ (addrVal ok)).elim
  · intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hit; exact (empty _ _ hit).elim
  · intro _ _ _ _ _ _ _ _ _ _ _ hit; exact (empty _ _ hit).elim

private theorem initialOwnershipOf {x f i w log} (entry : ConcInit.EntryCtx env f x)
    (vals : f.paramVals = [])
    (caps : f.paramCaps = [] ∨ f.paramCaps = [(0, .effect .sync)]) :
    OwnershipTags p s (ConcInit.ghost f x i w log) B := by
  constructor
  · intro tid tg r hit _ _
    change (SortedMap.empty.insert 0 (ConcInit.ghostThread f x i w)).find? tid = some tg at hit
    by_cases zero : tid = 0
    · subst tid
      rw [SortedMap.find?_insert_same] at hit
      cases hit
      obtain ⟨_,_,_,regs,_,_,_,k,perm⟩ := (ConcInit.entry_context) entry
      rw [vals] at regs
      refine ⟨emptyActivation (fun _ _ h => nomatch regs _ _ h) ?_,fun _ h => nomatch h⟩
      intro i c hc
      have mem := perm.subset (Ctx.mem_liveCaps.mpr hc)
      cases caps with
      | inl hnil =>
        rw [hnil] at mem
        exact .inl (congrArg Prod.snd (List.mem_singleton.mp mem))
      | inr hsync =>
        rw [hsync] at mem
        rcases List.mem_cons.mp mem with eq | tail
        · exact .inl (congrArg Prod.snd eq)
        · exact .inr (congrArg Prod.snd (List.mem_singleton.mp tail))
    rw [SortedMap.find?_insert_ne _ _ zero,SortedMap.find?_empty] at hit
    cases hit
  · intro _ _ no; cases no
  · intro _ _ no; cases no
  · intro _ _ no; cases no
  · intro _ _ no; cases no

private theorem initialLatest : LatestTags [] B := by
  intro j _ no; cases j <;> cases no

/-- Explicit witnesses, shared across both initial heaps. -/
structure Shared (ww : WordWidth) (s t : ConcState) (m : ByteMap) (z : MsgMap) : Prop where
  left : RealizesHeap ww s.heap.raw m
  right : RealizesHeap ww t.heap.raw m
  first : RealizesMsgs ww s.heap.raw z s.heap.msgs
  second : RealizesMsgs ww t.heap.raw z t.heap.msgs

theorem initHeap {code start} (run : initConcState p [] code start = some s) :
    RawHeap.initStaticHeap p code start = some s.heap.raw ∧ s.heap.msgs = [] := by
  obtain ⟨_,_,run⟩ := option_bind_some run
  obtain ⟨_,_,run⟩ := option_bind_some run
  obtain ⟨_,h,run⟩ := option_bind_some run
  obtain ⟨_,_,run⟩ := option_bind_some run
  cases run
  unfold ViewHeap.initStatic at h
  cases hit : RawHeap.initStaticHeap p code start <;> rw [hit] at h <;> cases h
  exact ⟨rfl,rfl⟩

theorem initPairOf {code start start' f x i w log}
    (ok : verifyProg p = .ok ()) (idx : index p = some env)
    (_main : p.lookupFunc? p.main = some f) (entry : ConcInit.EntryCtx env f x)
    (vals : f.paramVals = [])
    (caps : f.paramCaps = [] ∨ f.paramCaps = [(0, .effect .sync)])
    (left : initConcState p [] code start = some s)
    (right : initConcState p [] code start' = some t) :
    let a := ConcInit.ghost f x i w log
    ∃ m, Shared p.wordWidth s t m [] ∧ ByteTagWf p s a m [] ∧ ByteTagWf p t a m [] := by
  obtain ⟨x₁,nil⟩ := initHeap left
  obtain ⟨x₂,nil'⟩ := initHeap right
  obtain ⟨sh,raw,ra,rb,base,inst⟩ := Provenance.initialTags x₁ x₂
  let book : TagBook := ⟨fun l j d => raw.find? (l,j) = some d,fun _ _ => False⟩
  have real : book.Realized raw [] := ⟨fun _ _ _ h => h,fun _ _ h => h.elim⟩
  obtain ⟨e,_,ix,sc,pk,st,_⟩ := (LambekSpec.checked_program) ok
  cases ix.symm.trans idx
  have checked : StaticTags p s.heap.raw book := by
    refine ⟨⟨_,ix,?_⟩,base,raw,inst,fun _ _ _ h _ => h⟩
    intro decl mem
    obtain ⟨_,_,_,ch⟩ := staticOK_inv (Slots.allTrue.mp st _ mem)
    exact ⟨_,_,_,ch,(fun _ _ site => site.accounted ix sc pk ch),
      (fun _ _ _ => staticBits ix sc pk ch),fun _ _ _ _ => staticSlots ix sc pk ch⟩
  have other : StaticTags p t.heap.raw book := by
    refine ⟨checked.checked,base,raw,?_,fun _ _ _ h _ => h⟩
    rw [← sh.statics]; exact inst
  exact ⟨raw,⟨ra,rb,by rw [nil]; trivial,by rw [nil']; trivial⟩,
    ⟨book,real,checked,by rw [nil]; exact initialLatest,initialOwnershipOf entry vals caps⟩,
    ⟨book,real,other,by rw [nil']; exact initialLatest,initialOwnershipOf entry vals caps⟩⟩

private theorem uniqueByte {h d x y} (a : RealizesByte ww h d x) (b : RealizesByte ww h d y) :
    x = y := by
  cases a with
  | raw => cases b; rfl
  | null => cases b; rfl
  | ptr get _ _ atByte =>
    cases b with
    | ptr hit _ _ atByte' =>
      cases get.symm.trans hit
      exact Option.some.inj (atByte.symm.trans atByte')

theorem uniqueBytes {h ds xs ys} (a : RealizesBytes ww h ds xs)
    (b : RealizesBytes ww h ds ys) : xs = ys := by
  induction ds generalizing xs ys with
  | nil => cases xs <;> cases ys <;> first | rfl | contradiction
  | cons d ds ih =>
    cases xs <;> cases ys <;> try contradiction
    rw [uniqueByte a.1 b.1,ih a.2 b.2]

theorem realized {l o n xs ys ds} (real : B.Realized m z)
    (shared : Shared ww s t m z) (labels : B.range l o ds) (len : ds.length = xs.length)
    (left : s.heap.raw.readBytes l o n = some xs)
    (right : t.heap.raw.readBytes l o n = some ys) : RealizesBytes ww t.heap.raw ds ys := by
  have a := Provenance.readSize left
  have b := Provenance.readSize right
  rw [← a] at left right
  obtain ⟨es,keys,x,y⟩ := Provenance.read shared.left shared.right (a.trans b.symm) left right
  have eq : ds = es := by
    apply List.ext_getElem?; intro i
    by_cases hi : i < ds.length
    · have h := List.getElem?_eq_getElem hi
      rw [keys i (len ▸ hi),real.byte _ _ _ (labels i _ h)]
      exact h
    have le := Nat.le_of_not_lt hi
    rw [List.getElem?_eq_none le,List.getElem?_eq_none
      (by rw [Provenance.length x,← len]; exact le)]
  rw [eq]; exact y

theorem slotPair {h u rs vs xs ys}
    (sh : Geometry ww h u) (enc : h.slotBytes ww rs vs = some xs)
    (tags : RealizesBytes ww u (Provenance.slotData ww rs vs) ys) :
    u.slotBytes ww rs vs = some ys := by
  have both := slots sh rs vs
  rw [enc] at both
  cases hit : u.slotBytes ww rs vs <;> rw [hit] at both
  · cases both
  exact congrArg some (uniqueBytes (Provenance.slotBytes hit) tags)

theorem taggedLayout {h u ty xs ds ys live} (sh : Geometry ww h u)
    (tag : ElemTags ww h ty live xs ds) (auth : live)
    (rel : RealizesBytes ww u ds ys) : Layout ww h u ty xs ys := by
  cases ty with
  | bits | data =>
    change ds = xs.map ByteVal.raw at tag
    subst ds; exact rel.raw.symm
  | pack =>
    obtain ⟨vs,enc,rfl,good⟩ := tag
    exact ⟨vs,good auth,enc,slotPair sh enc rel⟩

theorem tagLength {h ty xs ds live} (tag : ElemTags ww h (P := PoolRef) ty live xs ds) :
    ds.length = xs.length := by
  cases ty with
  | bits | data =>
    change ds = xs.map ByteVal.raw at tag
    subst ds; exact List.length_map _
  | pack =>
    obtain ⟨_,enc,rfl,_⟩ := tag
    exact Provenance.length (Provenance.slotBytes enc)

theorem ptrNonzero {h : RawHeap} {l o xs}
    (enc : h.slotBytes ww [.ptr] [.ptr l o] = some xs) : decodeBytesNat xs ≠ 0 := by
  obtain ⟨w,word,tail⟩ := option_bind_some enc
  obtain ⟨_,empty,eq⟩ := option_bind_some tail
  cases empty; cases eq
  change h.ptrWord ww l o = some w at word
  obtain ⟨b,_,step⟩ := option_bind_some word
  obtain ⟨_,guardedStep,step⟩ := option_bind_some step
  cases step
  obtain ⟨both,small⟩ := Bool.and_eq_true_iff.mp (guarded guardedStep)
  have pos : 0 < b.baseAddr := of_decide_eq_true (Bool.and_eq_true_iff.mp both).2
  change decodeBytesNat (encodeWidth ww.intWidth (UInt64.ofNat (b.baseAddr+o)) ++ []) ≠ 0
  rw [List.append_nil,encodeWidth,uint64_toNat_ofNat_lt (Nat.lt_of_lt_of_le (of_decide_eq_true small) ww.maxAddr_le_u64)]
  change decodeBytesNat (encodeBytesNat ww.byteWidth (b.baseAddr+o)) ≠ 0
  rw [decodeBytesNat_encodeBytesNat,Nat.mod_eq_of_lt (show b.baseAddr+o < 256^ww.byteWidth from of_decide_eq_true small)]
  exact Nat.ne_of_gt (Nat.lt_of_lt_of_le pos (Nat.le_add_right _ _))

variable {i : Nat} {ty : E} {xs : List UInt8}

private theorem completeBytes {bs : List (Option UInt8)}
    (ok : ∀ i, i < bs.length → ∃ x, bs[i]? = some (some x)) :
    ∃ xs, Provenance.collect bs = some xs := by
  induction bs with
  | nil => exact ⟨[],rfl⟩
  | cons b bs ih =>
    obtain ⟨x,h⟩ := ok 0 (Nat.zero_lt_succ _)
    cases h
    obtain ⟨xs,get⟩ := ih fun i lt => ok (i+1) (Nat.succ_lt_succ lt)
    refine ⟨x::xs,?_⟩
    change (Provenance.collect bs).map (x :: ·) = _
    rw [get]; rfl

theorem readOther {l o n v} (sim : PlacementSim p s t)
    (shared : Shared ww s t m z) (seen : RangeVisible s.heap ⟨l,o,o+n⟩ v)
    (left : s.heap.raw.readBytes l o n = some xs) :
    RangeVisible t.heap ⟨l,o,o+n⟩ v ∧ ∃ ys, t.heap.raw.readBytes l o n = some ys := by
  constructor
  · constructor
    intro k lo hi
    rw [ViewHeap.maxTs,← sim.heap.max]
    exact seen.caught k lo hi
  have initialized (i) (hi : i < n) : ∃ y, cell t.heap.raw l (o+i) = some y := by
    have x := shared.left l (o+i)
    have y := shared.right l (o+i)
    rw [Provenance.readCell left i hi,List.getElem?_eq_getElem
      (show i < xs.length from (Provenance.readSize left).symm ▸ hi)] at x
    generalize m.find? (l,o+i) = a at x y
    generalize cell t.heap.raw l (o+i) = b at y ⊢
    cases x; cases y; exact ⟨_,rfl⟩
  have pair := sim.heap.image.shape.lookup l
  unfold RawHeap.readBytes at left ⊢
  cases h : s.heap.raw.getBlock l <;> rw [h] at left pair <;> try contradiction
  cases h' : t.heap.raw.getBlock l <;> rw [h'] at pair <;> try contradiction
  obtain ⟨eq⟩ := pair
  dsimp only at left ⊢
  split at left <;> try contradiction
  rename_i valid
  rw [← eq.alive,← eq.length,← eq.size,ite_eq_left valid]
  apply completeBytes
  intro i hi
  rw [List.length_take] at hi
  have lt := Nat.lt_of_lt_of_le hi (Nat.min_le_left _ _)
  obtain ⟨y,atY⟩ := initialized i lt
  rw [cell,h'] at atY
  dsimp only [Option.bind] at atY
  rw [List.getElem?_take_of_lt lt,List.getElem?_drop]
  refine ⟨y,?_⟩
  rename_i b
  cases e : b.bytes[o+i]? <;> rw [e] at atY <;> first | contradiction | exact congrArg some atY

theorem atomicAlign {atTy} (idx : index p = some env)
    (elem : atomicElem env atTy = some ty) : ty.align? p.wordWidth p.schema = some (atTy.byteWidth p.wordWidth) := by
  cases atTy with
  | scalar => rw [atomicElem] at elem; split at elem <;> cases elem; rfl
  | ptr =>
    obtain ⟨_,_,run⟩ := option_bind_some elem
    obtain ⟨_,_,run⟩ := option_bind_some run
    obtain ⟨_,_,run⟩ := option_bind_some run
    split at run <;> try contradiction
    obtain ⟨_,_,eq⟩ := option_bind_some run
    cases eq; rfl
  | pair128 =>
    obtain ⟨cl,get,run⟩ := option_bind_some elem
    obtain ⟨_,ok,run⟩ := option_bind_some run
    cases run
    have align := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp
      (Bool.and_eq_true_iff.mp (guarded ok)).1).1).2
    rw [ElemTy.align?,← index_layouts idx,get,Option.map_some,Nat.beq_eq.mp align]
    rfl

/-- Only the alignment of the pointer is needed from the other typing
derivation. Its ghost and allocation history need not be the same. -/
def Aligned (p : Prog) (t : ConcState) (ft : FuncTypes) (r : ThreadState) :=
  ∀ i one cap target dst next ty own lo hi l o n,
    r.expr = .step (.ghost (.promoteAtomic i one cap target dst)) next →
    ft.valTy i = some (.ptr ty own lo hi) → r.ptr i = some (l,o) →
    ty.align? p.wordWidth p.schema = some n → ∃ b, t.heap.raw.getBlock l = some b ∧ (b.baseAddr+o) % n = 0

theorem aligned {tid} (valid : ConcGhost.Valid p types t env g)
    (hit : t.threads.find? tid = some r) (ready : r.completed = none)
    (get : types.get r.funcId = some ft) : Aligned p t ft r := by
  have rel := valid.threads _ (packLogExt_refl _) tid
  unfold ConcGhost.ThreadAt at rel
  rw [hit] at rel
  cases h : g.threads.find? tid <;> rw [h] at rel
  · cases rel
  obtain ⟨info⟩ := rel
  have body := info.2.2.1.body
  unfold ThreadBodyWf at body
  rw [ready] at body
  obtain ⟨_,act,⟨_,lookup,trace,_⟩,_⟩ := body
  cases get.symm.trans lookup
  intro i one cap target dst next ty own lo hi l o n expr table ptr align
  rw [expr] at trace
  cases trace with
  | terminal _ bad => contradiction
  | step agree edge _ =>
    rw [Verify.step,Verify.ghost,Verify.phase] at edge
    obtain ⟨v,val,_⟩ := option_bind_some edge
    cases (agree.values _ _ val).symm.trans table
    obtain ⟨x,reg,sat,_⟩ := act.regsSat _ _ val
    rw [ThreadState.ptr,reg] at ptr
    cases x <;> try contradiction
    cases ptr
    obtain ⟨b,_,_,_,block,_,_,_,_,_,al,ok,_⟩ := sat
    cases al.symm.trans align
    exact ⟨b,block,ok⟩

private theorem findAt {ms ns : List MemMsg} {f f' : MemMsg → Bool} {u v}
    (pairs : ListMatches Message ms ns) (agree : ∀ a b, Message a b → f a = f' b)
    (left : ms.find? f = some u) (right : ns.find? f' = some v) :
    ∃ j : Nat, ms[j]? = some u ∧ ns[j]? = some v := by
  induction ms generalizing ns with
  | nil => cases left
  | cons x ms ih =>
    cases ns with
    | nil => cases pairs
    | cons y ns =>
      rw [List.find?_cons,agree _ _ pairs.1] at left
      rw [List.find?_cons] at right
      split at left <;> rename_i cond
      · rw [cond] at right
        exact ⟨0,left,right⟩
      rw [cond] at right
      obtain ⟨j,l,h⟩ := ih pairs.2 left right
      exact ⟨j+1,l,h⟩

theorem selected {l o w ts ord ph u v}
    (sim : PlacementSim p s t) (ptr : r.ptr i = some (l,o))
    (lookup : s.heap.phases.lookupObject l o w = some ph)
    (left : Conc.pick s.heap r i w ts ord = some u)
    (right : Conc.pick t.heap r i w ts ord = some v) :
    u.matchesObject l o w ph.phaseId = true ∧
      ∃ j : Nat, s.heap.msgs[j]? = some u ∧ t.heap.msgs[j]? = some v := by
  obtain ⟨_,e,left⟩ := option_bind_some left
  obtain ⟨_,e',right⟩ := option_bind_some right
  rw [ptr] at e e'; cases e; cases e'
  obtain ⟨_,eq,left⟩ := option_bind_some left
  obtain ⟨_,eq',right⟩ := option_bind_some right
  rw [← sim.heap.phases] at eq'
  rw [lookup] at eq eq'; cases eq; cases eq'
  have matchEq (a b : MemMsg) (h : Message a b) :
      a.matchesObject l o w ph.phaseId = b.matchesObject l o w ph.phaseId := by
    rw [MemMsg.matchesObject,MemMsg.matchesObject,h.atom,h.loc,h.off,h.len,h.phase]
  dsimp only at left right
  split at left <;> rename_i cond
  · rw [ite_eq_left cond] at right
    have ok := List.find?_some left
    refine ⟨(Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).1,
      findAt sim.heap.msgs ?_ left right⟩
    intro x y h
    rw [ViewHeap.eligibleAtomicMsg,ViewHeap.eligibleAtomicMsg,matchEq x y h,h.ts,
      sim.heap.sc,sim.heap.fence]
  rw [ite_eq_right cond] at right
  obtain ⟨_,f,left⟩ := option_bind_some left
  obtain ⟨_,f',right⟩ := option_bind_some right
  obtain ⟨_,_,left⟩ := option_bind_some left
  obtain ⟨_,_,right⟩ := option_bind_some right
  cases left; cases right
  unfold ViewHeap.findAtomicMsg at f f'
  have ok := List.find?_some f
  refine ⟨(Bool.and_eq_true_iff.mp ok).1,findAt sim.heap.msgs ?_ f f'⟩
  intro x y h; rw [matchEq x y h,h.ts]

end ByteTagWf

/-- The footprint of a publication is expressed in logical coordinates.
A promotion has a message effect but no raw write. -/
inductive TagEdit where
  | keep
  | publish (l o : Nat) (ds : List ByteVal)
  | write (l o : Nat) (ds : List ByteVal)

def TagEdit.bytes (ed : TagEdit) (m : ByteMap) : ByteMap :=
  match ed with
  | .write l o ds => Provenance.put m l o ds
  | _ => m

def TagEdit.messages (ed : TagEdit) (z : MsgMap) : MsgMap :=
  match ed with
  | .keep => z
  | .write _ _ ds | .publish _ _ ds => ds :: z

def Published (l o n : Nat) (atomic : Bool) : ConcAction → Prop
  | .ordStore k j w _ => atomic = false ∧ k = l ∧ j = o ∧ w = n
  | .atomicStore k j w .. | .atomicRmw k j w .. | .atomicCas k j w _ _ true .. =>
    atomic = true ∧ k = l ∧ j = o ∧ w = n
  | _ => False

namespace ByteTagWf

theorem latestPush {B : TagBook} {ms : List MemMsg} {msg : MemMsg} {ds}
    (prior : LatestTags ms B) (order : ViewHeap.MsgsOrdered (msg :: ms))
    (len : List.length ds = msg.bytes.length)
    {C : TagBook} (add : C.msg 0 ds)
    (tail : ∀ i xs, B.msg i xs → C.msg (i+1) xs)
    (new : C.range msg.loc msg.off ds)
    (frame : ∀ l i d, msg.covers l i ≠ true → B.byte l i d → C.byte l i d) :
    LatestTags (msg :: ms) C := by
  rintro (_|j) m get i cov mx
  · cases get
    obtain ⟨_,lo,hi⟩ := MemMsg.covers_iff.mp cov
    have lt : i-msg.off < ds.length := by
      rw [len]
      exact Nat.sub_lt_left_of_lt_add lo hi
    have ix := List.getElem?_eq_getElem lt
    refine ⟨_,_,add,ix,?_⟩
    have hit := new _ _ ix
    rw [Nat.add_sub_of_le lo] at hit
    exact hit
  change ms[j]? = some m at get
  have before := historyView_get_ge_of_mem (List.mem_of_getElem? get) cov
  have eq := Nat.le_antisymm before (Nat.le_trans
    (View.left (historyView ms) msg.stamp (m.loc,i)) (Nat.le_of_eq mx.symm))
  have outside : msg.covers m.loc i ≠ true := by
    intro overlap
    cases order with
    | cons _ after =>
      have lt := Nat.lt_of_le_of_lt before (after _ _ overlap)
      have le := historyView_get_ge_of_mem (List.Mem.head ms) overlap
      exact Nat.not_lt_of_ge (Nat.le_trans le (Nat.le_of_eq mx.symm)) lt
  obtain ⟨xs,d,old,atD,byte⟩ := prior _ _ get _ cov eq
  exact ⟨xs,d,tail _ _ old,atD,frame _ _ _ outside byte⟩

end ByteTagWf

theorem stopped {p types mmio ext limit s cs} (done : s.status ≠ .running) :
    runSteps p types mmio ext limit s cs = s := by
  cases cs with
  | nil => rfl
  | cons =>
    rw [runSteps]
    cases e : s.status <;> first | rfl | exact False.elim (done e)

theorem advanced {p types mmio ext limit s c u ev}
    (running : s.status = .running) (ok : stepConc p types mmio ext limit s c = .ok u ev) :
    advance p types mmio ext limit s c = u := by
  rw [advance,runSteps,running,ok]; rfl

end Placement

end LambekSpec
