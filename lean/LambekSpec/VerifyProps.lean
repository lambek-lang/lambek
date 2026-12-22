import LambekSpec.Base
import LambekSpec.PCM
import LambekSpec.Index
import LambekSpec.Syntax
import LambekSpec.Verify
import LambekSpec.PackSemantics
import LambekSpec.ConcMemory

/-! Structural inversion for the sparse declaration indices, dense SSA contexts
and separating interpretations used by the verifier. -/
namespace LambekSpec
namespace Verify
namespace Table

-- Unroll exactly one step at fuel two. The first operand of the mask is 1.
private theorem go {α : Sort u} {C : α → Sort v} (h : α → Nat)
    (F : (x : α) → ((y : α) → h y < h x → C y) → C x) (n : Nat) (x : α) (e : h x < n+1) :
    WellFounded.Nat.fix.go (motive := C) h F (n+1) x e =
      F x (fun y hy => WellFounded.Nat.fix.go (motive := C) h F n y
        (Nat.lt_of_lt_of_le hy (Nat.le_of_lt_succ e))) := rfl
private theorem bitOne (n : Nat) : (1 &&& n) = if decide (n % 2 = 1) then 1 else 0 := by
  change Nat.bitwise and 1 n = _
  delta Nat.bitwise Nat.bitwise._unary WellFounded.Nat.fix
  refine Eq.trans (go _ _ 1 _ _) ?_
  dsimp only
  cases n with
  | zero => rfl
  | succ n =>
    rcases Nat.mod_two_eq_zero_or_one (n+1) with h | h <;> simp only [h] <;> rfl

private theorem parity (k i : Nat) :
    k.testBit i = decide (k / 2^i % 2 = 1) := by
  rw [Nat.testBit, Nat.shiftRight_eq_div_pow, bitOne]
  cases decide (k / 2^i % 2 = 1) <;> rfl

private theorem leading {k : Nat} (h : k ≠ 0) : k / 2^k.log2 = 1 := by
  apply Nat.div_eq_of_lt_le
  · rw [Nat.one_mul]; exact Nat.log2_self_le h
  · rw [Nat.mul_comm, ← Nat.pow_succ]; exact Nat.lt_log2_self

private theorem path {a b d : Nat} (hi : a / 2^d = b / 2^d)
    (lo : ∀ i, i < d → a.testBit i = b.testBit i) : a = b := by
  induction d with
  | zero => simpa only [Nat.pow_zero, Nat.div_one] using hi
  | succ d ih =>
    have bit := lo d (Nat.lt_succ_self _)
    rw [parity, parity] at bit
    rw [Nat.pow_succ, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul] at hi
    apply ih _ (fun i lt => lo i (Nat.lt_succ_of_lt lt))
    rw [← Nat.mod_add_div (a / 2^d) 2, ← Nat.mod_add_div (b / 2^d) 2, hi]
    rcases Nat.mod_two_eq_zero_or_one (a / 2^d) with l | l <;>
      rcases Nat.mod_two_eq_zero_or_one (b / 2^d) with r | r <;>
      rw [l,r] at bit ⊢ <;> first | rfl | cases bit

variable {α : Type}

private theorem read_nil (k n : Nat) : read (α := α) k n .nil = none := by cases n <;> rfl

private theorem same (k n : Nat) (v : α) (t : Table α) :
    read k n (insertAt k v n t) = some v := by
  induction n generalizing t with
  | zero => cases t <;> rfl
  | succ n ih =>
    cases t <;> cases b : k.testBit n <;>
      simp only [insertAt,b,Bool.false_eq_true,↓reduceIte,read,ih]

private theorem other (a b m n : Nat) (v : α) (t : Table α)
    (ne : m = n → (∀ i, i < m → a.testBit i = b.testBit i) → False) :
    read a m (insertAt b v n t) = read a m t := by
  induction n generalizing t m with
  | zero =>
    cases m with
    | zero => exact False.elim (ne rfl fun _ h => nomatch h)
    | succ m => cases t <;> cases h : a.testBit m <;> simp only [insertAt,read,h,↓reduceIte,
        Bool.false_eq_true,read_nil]
  | succ n ih =>
    cases m with
    | zero => cases t <;> cases h : b.testBit n <;>
        simp only [insertAt,h,Bool.false_eq_true,↓reduceIte,read]
    | succ m =>
      have recStep (eq : a.testBit m = b.testBit n) (u : Table α) :
          read a m (insertAt b v n u) = read a m u := by
        apply ih
        intro he low
        subst n
        apply ne rfl
        intro i lt
        by_cases e : i = m
        · subst i; exact eq
        exact low i (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ lt) e)
      cases t <;> cases ha : a.testBit m <;> cases hb : b.testBit n <;>
        simp only [insertAt,read,ha,hb,Bool.false_eq_true,↓reduceIte,read_nil] <;>
        rw [recStep (ha.trans hb.symm)] <;> first | rfl | apply read_nil

theorem get_put_same (t : Table α) (k : Nat) (v : α) : (t.put k v).get k = some v :=
  same _ _ _ _

theorem get_put_ne (t : Table α) {j k : Nat} (v : α) (ne : j ≠ k) :
    (t.put k v).get j = t.get j := by
  apply other
  intro eq low
  apply ne
  apply Nat.succ.inj
  apply path _ low
  rw [leading (Nat.succ_ne_zero j),eq,leading (Nat.succ_ne_zero k)]

private def fill (t : Table α) (xs : List (Nat × α)) : Option (Table α) :=
  xs.foldlM (fun u (k,v) => do guard (u.get k).isNone; return u.put k v) t

private theorem filled {t u : Table α} {xs : List (Nat × α)} (h : fill t xs = some u) :
    (xs.map Prod.fst).Nodup ∧ (∀ k ∈ xs.map Prod.fst, t.get k = none) ∧
    ∀ k v, u.get k = some v ↔ (k,v) ∈ xs ∨ t.get k = some v := by
  induction xs generalizing t with
  | nil =>
    change some t = some u at h
    cases h
    exact ⟨.nil,(fun _ e => nomatch e),fun _ _ => ⟨Or.inr, fun z => z.elim (fun e => nomatch e) id⟩⟩
  | cons kv xs ih =>
    obtain ⟨i,a⟩ := kv
    unfold fill at h
    rw [List.foldlM_cons] at h
    dsimp only at h
    cases hi : t.get i with
    | some b => rw [hi] at h; cases h
    | none =>
      rw [hi] at h
      obtain ⟨nd,empty,mem⟩ := ih (t := t.put i a) h
      have fresh : i ∉ xs.map Prod.fst := fun hn => by
        have e := empty i hn
        rw [get_put_same] at e; cases e
      refine ⟨List.nodup_cons.mpr ⟨fresh,nd⟩,?_,?_⟩
      · intro k hk
        rcases List.mem_cons.mp hk with rfl | m
        · exact hi
        exact (get_put_ne t a (fun (e : k = i) => fresh (e ▸ m))).symm.trans (empty k m)
      intro k v
      rw [mem,List.mem_cons]
      by_cases e : k = i
      · subst k
        rw [get_put_same,hi]
        exact ⟨fun z => z.elim (fun m => .inl (.inr m))
            (fun he => .inl (.inl (by cases he; rfl))),
          fun z => z.elim (fun m => m.elim (fun he => by cases he; exact .inr rfl) Or.inl)
            (fun he => nomatch he)⟩
      rw [get_put_ne _ _ e]
      exact ⟨fun z => z.imp_left Or.inr, fun z => z.imp_left
        (fun m => m.resolve_left fun he => e (congrArg Prod.fst he))⟩

variable {xs : List (Nat × α)} {t : Table α}

theorem make_keys_unique (h : make xs = some t) : (xs.map Prod.fst).Nodup :=
  (filled (t := .nil) (xs := xs) h).1

theorem make_get_mem (h : make xs = some t) (k : Nat) (v : α) :
    t.get k = some v ↔ (k,v) ∈ xs := by
  rw [(filled (t := .nil) (xs := xs) h).2.2]
  exact ⟨fun e => e.resolve_right (fun he => by unfold get at he; rw [read_nil] at he; cases he),Or.inl⟩

theorem make_lookup (h : make xs = some t) (k : Nat) : t.get k = xs.lookup k := by
  have nd := make_keys_unique h
  have mem := make_get_mem h k
  clear h
  induction xs with
  | nil =>
    cases e : t.get k with
    | none => rfl
    | some v => cases (mem v).mp e
  | cons kv xs ih =>
    obtain ⟨i,v⟩ := kv
    rw [List.lookup_cons]
    cases he : k == i with
    | true => exact (mem v).mpr (by rw [Nat.beq_eq.mp he]; exact .head _)
    | false =>
      apply ih (List.nodup_cons.mp nd).2
      intro w
      rw [mem,List.mem_cons]
      exact ⟨fun z => z.resolve_left (by
        intro e; cases e; rw [nat_beq_self] at he; cases he),Or.inr⟩

theorem make_find {ys : List α} (f : α → Nat)
    (h : make (ys.map fun v => (f v,v)) = some t) (k : Nat) :
    t.get k = ys.find? (fun v => f v == k) := by
  rw [make_lookup h]
  clear h
  induction ys with
  | nil => rfl
  | cons v ys ih =>
    rw [List.map_cons,List.lookup_cons,List.find?_cons,ih]
    have eq : (k == f v) = (f v == k) := by
      cases a : k == f v <;> cases b : f v == k <;> try rfl
      · rw [Nat.beq_eq.mp b,nat_beq_self] at a; cases a
      · rw [Nat.beq_eq.mp a,nat_beq_self] at b; cases b
    rw [eq]
end Table

structure Indexed (p : Prog) (e : Env) : Prop where
  prog : e.toProg = p
  layouts : Table.make p.schema = some e.layouts
  packs : Table.make p.packs = some e.packIndex
  sigs : Table.make p.sigs = some e.sigIndex
  funcs : Table.make (p.funcs.map fun f => (f.id,f)) = some e.functions
  externs : Table.make (p.externs.map fun f => (f.id,f)) = some e.foreign
  statics : Table.make (p.statics.map fun s => (s.id,s)) = some e.constants

variable {p : Prog} {e : Env}
theorem index_sound (h : index p = some e) : Indexed p e := by
  unfold index at h
  obtain ⟨_,ds,h⟩ := option_bind_some h
  obtain ⟨_,_,h⟩ := option_bind_some h
  obtain ⟨_,sc,h⟩ := option_bind_some h
  obtain ⟨_,gs,h⟩ := option_bind_some h
  obtain ⟨_,fs,h⟩ := option_bind_some h
  obtain ⟨_,es,h⟩ := option_bind_some h
  obtain ⟨_,ss,h⟩ := option_bind_some h
  cases h
  exact ⟨rfl,sc,ds,gs,fs,es,ss⟩

theorem index_layouts (h : index p = some e) (k) : e.layouts.get k = p.schema.lookup? k :=
  Table.make_lookup (index_sound h).layouts k
theorem index_packs (h : index p = some e) (k) : e.packIndex.get k = p.packs.lookup? k :=
  Table.make_lookup (index_sound h).packs k
theorem index_sigs (h : index p = some e) (k) : e.sigIndex.get k = p.sigs.lookup? k :=
  Table.make_lookup (index_sound h).sigs k
theorem index_functions (h : index p = some e) (k) : e.functions.get k = p.lookupFunc? k :=
  Table.make_find Func.id (index_sound h).funcs k
theorem index_constants (h : index p = some e) (k) : e.constants.get k = p.lookupStatic? k :=
  Table.make_find StaticDecl.id (index_sound h).statics k
theorem index_foreign (h : index p = some e) (k) : e.foreign.get k = p.lookupExtern? k :=
  Table.make_find ExternDecl.id (index_sound h).externs k
theorem index_sizeOfElem {P} (h : index p = some e) (t : ElemTy P) :
    e.sizeOfElem t = t.byteSize? p.wordWidth p.schema := by
  have eq := (index_sound h).prog
  subst p
  cases t <;> first | rfl | exact congrArg (Option.map _) (index_layouts h _)
theorem index_alignOfElem {P} (h : index p = some e) (t : ElemTy P) :
    e.alignOfElem t = t.align? p.wordWidth p.schema := by
  have eq := (index_sound h).prog
  subst p
  cases t <;> first | rfl | exact congrArg (Option.map _) (index_layouts h _)
end Verify

/-! ## Splitting and permuting worlds -/

theorem PCM.op_assoc_swap {α : Type u} [PCM α] {a b c bc total : α}
    (inner : op b c = some bc) (outer : op a bc = some total) :
    ∃ ac, op a c = some ac ∧ op b ac = some total := by
  obtain ⟨ab,h,k⟩ := op_assoc_left inner outer
  rw [op_comm] at h
  exact op_assoc_right h k

namespace WorldPerm
variable {a b d : PosDyadic}

private theorem shares (h : a.add? b = some d) :
    PCM.op (Perm.share a) (.share b) = some (.share d) :=
  congrArg (Option.map Perm.share) h

theorem slotRange_share_split (l lo hi : Nat) (h : a.add? b = some d) :
    PCM.op (slotRange l lo hi (.share a)) (slotRange l lo hi (.share b)) =
      some (slotRange l lo hi (.share d)) := slotRange_op (shares h)

theorem poolCap_share_split (r : Nat) (h : a.add? b = some d) :
    PCM.op (poolCapPerm r (.share a)) (poolCapPerm r (.share b)) =
      some (poolCapPerm r (.share d)) :=
  SortedFinMap.op_singleton_same _ (shares h)

theorem opaque_share_split (oid tag : Nat) (h : a.add? b = some d) :
    PCM.op (opaquePerm oid tag (.share a)) (opaquePerm oid tag (.share b)) =
      some (opaquePerm oid tag (.share d)) :=
  SortedFinMap.op_singleton_same _ (shares h)

theorem atomic_share_split (l lo hi : Nat) (obj : Nat × Nat) (h : a.add? b = some d) :
    PCM.op (slotRange l lo hi (.atomic a obj)) (slotRange l lo hi (.atomic b obj)) =
      some (slotRange l lo hi (.atomic d obj)) := by
  apply slotRange_op
  change Perm.op _ _ = _
  rw [Perm.op,ite_eq_left rfl,h]; rfl

theorem imm_dup (l lo hi : Nat) :
    PCM.op (slotRange l lo hi .imm) (slotRange l lo hi .imm) = some (slotRange l lo hi .imm) :=
  slotRange_op Perm.imm_idem

/-- The specialised reclaimRange in PCM uses full ownership. Reclaim tickets
also carry uninitialised or fractional permissions. -/
theorem reclaimRange_split_mode (r l : Nat) {lo mid hi : Nat} (m : Perm)
    (a : lo ≤ mid) (b : mid ≤ hi) :
    let range := SortedFinMap.range (Key.reclaim r l) (Key.reclaim_strictMono r l) (V := Perm)
    PCM.op (range lo mid m) (range mid hi m) = some (range lo hi m) :=
  SortedFinMap.range_split _ _ a b m
end WorldPerm

section
variable {p : Prog} {h : RawHeap} {log : PackLog} {tid frame : Nat} {i : Inst}
  {cs ds : List (CapTy PoolRef)} {w : WorldPerm}

theorem CapListDenote_perm (perm : cs.Perm ds)
    (caps : CapListDenote p h log tid frame i cs w) :
    CapListDenote p h log tid frame i ds w := by
  induction perm generalizing w with
  | nil => exact caps
  | cons _ _ ih =>
    cases caps with
    | cons hd tl join => exact .cons hd (ih tl) join
  | swap =>
    cases caps with
    | cons hd tl join =>
      cases tl with
      | cons hd' tl' join' =>
        obtain ⟨_,u,v⟩ := PCM.op_assoc_swap join' join
        exact .cons hd' (.cons hd tl' u) v
  | trans _ _ left right => exact right (left caps)

theorem CapListDenote_append :
    CapListDenote p h log tid frame i (cs ++ ds) w ↔
      ∃ x y, CapListDenote p h log tid frame i cs x ∧
        CapListDenote p h log tid frame i ds y ∧ PCM.op x y = some w := by
  induction cs generalizing w with
  | nil =>
    constructor
    · exact fun caps => ⟨.empty,w,.nil,caps,PCM.op_unit_left w⟩
    · rintro ⟨_,y,l,r,j⟩
      cases l
      rw [show WorldPerm.empty = PCM.unit from rfl,PCM.op_unit_left] at j
      cases j; exact r
  | cons c cs ih =>
    rw [List.cons_append]
    constructor
    · intro caps
      cases caps with
      | cons hd tl j =>
        obtain ⟨x,y,l,r,k⟩ := ih.mp tl
        obtain ⟨_,a,b⟩ := PCM.op_assoc_left k j
        exact ⟨_,y,.cons hd l a,r,b⟩
    · rintro ⟨_,_,l,r,j⟩
      cases l with
      | cons hd tl k =>
        obtain ⟨_,a,b⟩ := PCM.op_assoc_right k j
        exact .cons hd (ih.mpr ⟨_,_,tl,r,a⟩) b
end

namespace Verify
private theorem guarded {P : Prop} [Decidable P] {u : Unit}
    (h : (guard P : Option Unit) = some u) : P := by
  unfold guard at h
  split at h
  · assumption
  · cases h

private theorem getD_eq {α} (xs : Array (Option α)) (i : Nat) :
    xs.getD i none = xs[i]?.join := by
  cases Nat.lt_or_ge i xs.size with
  | inl lt => rw [Array.getElem?_eq_getElem lt,Array.getD,dite_eq_left lt]; rfl
  | inr ge => rw [Array.getElem?_eq_none ge,Array.getD,dite_eq_right (Nat.not_lt_of_ge ge)]; rfl

private theorem pushed {α} (xs : Array (Option α)) (v : Option α) (j : Nat) :
    (xs.push v).getD j none = if j = xs.size then v else xs.getD j none := by
  rcases Nat.lt_or_ge j xs.size with lt | ge
  · rw [ite_eq_right (Nat.ne_of_lt lt),getD_eq,getD_eq,Array.getElem?_eq_getElem lt,
      Array.getElem?_eq_getElem (by rw [Array.size_push]; exact Nat.lt_succ_of_lt lt),
      Array.getElem_push_lt lt]
  rcases Nat.lt_or_eq_of_le ge with gt | eq
  · rw [ite_eq_right (Nat.ne_of_gt gt),getD_eq,getD_eq,Array.getElem?_eq_none ge,
      Array.getElem?_eq_none (by rw [Array.size_push]; exact gt)]
  · subst j
    rw [ite_eq_left rfl,getD_eq,Array.getElem?_eq_getElem (by rw [Array.size_push]
                                                              exact Nat.lt_succ_self _),
      Array.getElem_push_eq]; rfl

private theorem edited {α} (xs : Array (Option α)) (v : Option α) (i j : Nat) :
    (xs.setIfInBounds i v).getD j none =
      if i = j then (if i < xs.size then v else none) else xs.getD j none := by
  rw [getD_eq,getD_eq,Array.getElem?_setIfInBounds]
  by_cases e : i = j
  · rw [ite_eq_left e,ite_eq_left e]; split <;> rfl
  rw [ite_eq_right e,ite_eq_right e]

/-! ## Live ports and dense SSA updates -/

namespace Ctx
variable {x y : Ctx} {i j : Nat} {c : C} {v : V}

/-- Enumerate newest first, skipping consumed, hidden and reserved ports. -/
private def scan (f : Nat → Option C) : Nat → CapPorts
  | 0 => []
  | n+1 => match f n with
    | none => scan f n
    | some t => (n,t)::scan f n

def liveCaps (x : Ctx) : CapPorts := scan x.cap x.cs.size

theorem cap_bounds (h : x.cap i = some c) : x.floor ≤ i ∧ i < x.cs.size := by
  unfold cap at h
  split at h
  · cases h
  · rename_i ge
    refine ⟨Nat.le_of_not_lt ge,?_⟩
    rcases Nat.lt_or_ge i x.cs.size with lt | le
    · exact lt
    rw [getD_eq, Array.getElem?_eq_none le] at h; cases h

theorem mem_liveCaps : (i,c) ∈ x.liveCaps ↔ x.cap i = some c := by
  suffices ∀ n, (i,c) ∈ scan x.cap n ↔ i < n ∧ x.cap i = some c from
    (this _).trans ⟨And.right,fun e => ⟨(cap_bounds e).2,e⟩⟩
  intro n
  induction n with
  | zero => exact ⟨(fun e => nomatch e),fun e => nomatch e.1⟩
  | succ n ih =>
    rw [scan]
    cases e : x.cap n with
    | none =>
      refine ih.trans ⟨fun z => ⟨Nat.lt_succ_of_lt z.1,z.2⟩,?_⟩
      rintro ⟨lt,h⟩
      exact ⟨Nat.lt_of_le_of_ne (Nat.le_of_lt_succ lt) (fun eq => by
        subst i; rw [e] at h; cases h),h⟩
    | some t =>
      simp only [List.mem_cons,ih]
      constructor
      · rintro (eq | ⟨lt,h⟩)
        · cases eq; exact ⟨Nat.lt_succ_self _,e⟩
        · exact ⟨Nat.lt_succ_of_lt lt,h⟩
      · rintro ⟨lt,h⟩
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ lt) with l | eq
        · exact .inr ⟨l,h⟩
        · subst i; rw [e] at h; cases h; exact .inl rfl

private theorem scan_eq {f g : Nat → Option C} {n : Nat}
    (h : ∀ i, i < n → f i = g i) : scan f n = scan g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [scan,scan,h n (Nat.lt_succ_self _),ih (fun i l => h i (Nat.lt_succ_of_lt l))]

theorem bindV_inv (h : x.bindV i v = some y) :
    i = x.vs.size ∧ y.vs = x.vs.push (some v) ∧ y.cs = x.cs ∧ y.floor = x.floor ∧
    y.undo = .val i :: x.undo := by
  obtain ⟨_,g,h⟩ := option_bind_some h
  cases h; exact ⟨Nat.beq_eq.mp (guarded g),rfl,rfl,rfl,rfl⟩

theorem bindV_val_same (h : x.bindV i v = some y) : y.val i = some v := by
  obtain ⟨rfl',eq,_⟩ := bindV_inv h
  rw [val,eq,pushed,ite_eq_left rfl']

theorem bindV_val_ne (h : x.bindV i v = some y) (ne : j ≠ i) : y.val j = x.val j := by
  obtain ⟨rfl',eq,_⟩ := bindV_inv h
  rw [val,eq,pushed,← rfl',ite_eq_right ne]; rfl

theorem bindV_size (h : x.bindV i v = some y) : y.vs.size = x.vs.size + 1 := by
  rw [(bindV_inv h).2.1,Array.size_push]

theorem bindC_inv (h : x.bindC i c = some y) :
    i = x.cs.size ∧ y.cs = x.cs.push (some c) ∧ y.vs = x.vs ∧ y.floor = x.floor ∧
    y.live = x.live + 1 ∧ y.undo = .cap i none :: x.undo ∧
    (match c with
     | .stackTop .. => do guard x.top.isNone; some (some i)
     | _ => some x.top) = some y.top := by
  obtain ⟨_,g,h⟩ := option_bind_some h
  have key := Nat.beq_eq.mp (guarded g)
  cases c <;> dsimp only at h ⊢
  case stackTop =>
    obtain ⟨_,hg,h⟩ := option_bind_some h
    cases h
    have ht := guarded hg
    rw [ht]; exact ⟨key,rfl,rfl,rfl,rfl,rfl,rfl⟩
  all_goals cases h; exact ⟨key,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem bindC_cap_same (h : x.bindC i c = some y) (le : x.floor ≤ x.cs.size) :
    y.cap i = some c := by
  obtain ⟨eq,cs,_,fl,_⟩ := bindC_inv h
  rw [cap,fl,cs,pushed,eq,ite_eq_left rfl,ite_eq_right (Nat.not_lt_of_ge le)]

theorem bindC_cap_ne (h : x.bindC i c = some y) (ne : j ≠ i) : y.cap j = x.cap j := by
  obtain ⟨eq,cs,_,fl,_⟩ := bindC_inv h
  rw [cap,cap,fl,cs,pushed,← eq,ite_eq_right ne]

theorem bindC_live (h : x.bindC i c = some y) : y.live = x.live + 1 := (bindC_inv h).2.2.2.2.1

theorem bindC_size (h : x.bindC i c = some y) : y.cs.size = x.cs.size + 1 := by
  rw [(bindC_inv h).2.1,Array.size_push]

theorem bindC_liveCaps (h : x.bindC i c = some y) (le : x.floor ≤ x.cs.size) :
    y.liveCaps = (i,c)::x.liveCaps := by
  have eq := (bindC_inv h).1
  subst i
  rw [liveCaps,bindC_size h,scan,bindC_cap_same h le,
      scan_eq (g := x.cap) (fun _ l => bindC_cap_ne h (Nat.ne_of_lt l))]; rfl

theorem take_inv (h : x.take i = some (c,y)) :
    x.cap i = some c ∧ y.cs = x.cs.setIfInBounds i none ∧ y.vs = x.vs ∧ y.floor = x.floor ∧
    y.live = x.live-1 ∧ y.undo = .cap i (some c) :: x.undo ∧
    y.top = (if decide (x.top = some i) then none else x.top) := by
  obtain ⟨_,get,h⟩ := option_bind_some h
  cases h; exact ⟨get,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem take_cap_same (h : x.take i = some (c,y)) : y.cap i = none := by
  rw [cap,(take_inv h).2.1,edited,ite_eq_left rfl]
  split <;> first | rfl | (split <;> rfl)

theorem take_cap_ne (h : x.take i = some (c,y)) (ne : j ≠ i) : y.cap j = x.cap j := by
  obtain ⟨_,cs,_,fl,_⟩ := take_inv h
  rw [cap,cap,fl,cs,edited,ite_eq_right (Ne.symm ne)]

theorem take_live (h : x.take i = some (c,y)) : y.live = x.live-1 := (take_inv h).2.2.2.2.1
theorem take_preserves_vs (h : x.take i = some (c,y)) : y.vs = x.vs := (take_inv h).2.2.1
theorem take_size (h : x.take i = some (c,y)) : y.cs.size = x.cs.size := by
  rw [(take_inv h).2.1,Array.size_setIfInBounds]

theorem useC_iff : x.useC i c = some y ↔ x.take i = some (c,y) := by
  constructor
  · intro h
    obtain ⟨⟨t,z⟩,ht,h⟩ := option_bind_some h
    dsimp only at h
    obtain ⟨_,g,h⟩ := option_bind_some h
    cases h; rw [of_decide_eq_true (guarded g)]; exact ht
  · intro h
    rw [useC,h]
    change (do guard (decide (c = c)); pure y : Option Ctx) = some y
    rw [decide_eq_true rfl]; rfl

theorem take_liveCaps (h : x.take i = some (c,y)) :
    x.liveCaps.Perm ((i,c)::y.liveCaps) := by
  have hc := (take_inv h).1
  have lt := (cap_bounds hc).2
  rw [liveCaps,liveCaps,take_size h]
  generalize x.cs.size = n at lt ⊢
  induction n with
  | zero => cases lt
  | succ n ih =>
    rw [scan, scan]
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ lt) with l | eq
    · rw [take_cap_ne h (Nat.ne_of_gt l)]
      cases x.cap n with
      | none => exact ih l
      | some v => exact (List.Perm.cons (n,v) (ih l)).trans (.swap _ _ _)
    · subst n
      rw [hc,take_cap_same h,scan_eq (f := y.cap) (g := x.cap)
        (fun _ l => take_cap_ne h (Nat.ne_of_lt l))]

theorem useC_liveCaps (h : x.useC i c = some y) :
    x.liveCaps.Perm ((i,c)::y.liveCaps) := take_liveCaps (useC_iff.mp h)

theorem consume_liveCaps {ids ts} (h : x.consume ids ts = some y) :
    ids.length = ts.length ∧ x.liveCaps.Perm (ids.zip ts ++ y.liveCaps) := by
  obtain ⟨_,g,run⟩ := option_bind_some h
  clear h
  have h := run
  clear run
  refine ⟨Nat.beq_eq.mp (guarded g),?_⟩
  generalize ids.zip ts = args at h ⊢
  induction args generalizing x with
  | nil => cases h; exact .refl _
  | cons a rest ih =>
    obtain ⟨j,t⟩ := a
    rw [List.foldlM_cons] at h
    obtain ⟨z,op,h⟩ := option_bind_some h
    exact (useC_liveCaps op).trans (.cons _ (ih h))

theorem bindCs_liveCaps {ids ts} (h : x.bindCs ids ts = some y) (le : x.floor ≤ x.cs.size) :
    ids.length = ts.length ∧ y.liveCaps.Perm (ids.zip ts ++ x.liveCaps) := by
  obtain ⟨_,g,run⟩ := option_bind_some h
  clear h
  have h := run
  clear run
  refine ⟨Nat.beq_eq.mp (guarded g),?_⟩
  generalize ids.zip ts = args at h ⊢
  induction args generalizing x with
  | nil => cases h; exact .refl _
  | cons a rest ih =>
    obtain ⟨j,t⟩ := a
    rw [List.foldlM_cons] at h
    obtain ⟨z,op,h⟩ := option_bind_some h
    have le' : z.floor ≤ z.cs.size := by
      rw [(bindC_inv op).2.2.2.1,bindC_size op]; exact Nat.le_succ_of_le le
    have perm := ih le' h
    rw [bindC_liveCaps op le] at perm
    exact perm.trans (List.perm_cons_append_cons _ (.refl _)).symm

theorem bindVs_inv {ids ts} (h : x.bindVs ids ts = some y) :
    ids.length = ts.length ∧ y.vs.size = x.vs.size + ts.length ∧
    y.cs = x.cs ∧ y.floor = x.floor ∧
    ∀ j, y.val j = ((ids.zip ts).lookup j <|> x.val j) := by
  obtain ⟨_,g,h⟩ := option_bind_some h
  have len := Nat.beq_eq.mp (guarded g)
  refine ⟨len,?_⟩
  have l := congrArg List.length (List.map_snd_zip (l₁ := ids) (l₂ := ts) (Nat.le_of_eq len.symm))
  rw [List.length_map] at l
  rw [← l]
  generalize ids.zip ts = args at h ⊢
  clear l
  suffices ∀ x : Ctx, args.foldlM (fun z (k,t) => z.bindV k t) x = some y →
      y.vs.size = x.vs.size + args.length ∧ y.cs = x.cs ∧ y.floor = x.floor ∧
      (∀ j, y.val j = (args.lookup j <|> x.val j)) ∧ (∀ j, j < x.vs.size → args.lookup j = none) by
    obtain ⟨s,a,b,d,_⟩ := this x h
    exact ⟨s,a,b,d⟩
  clear h
  induction args with
  | nil => intro z hz; cases hz; exact ⟨rfl,rfl,rfl,fun _ => rfl,fun _ _ => rfl⟩
  | cons kv rest ih =>
    obtain ⟨k,t⟩ := kv
    intro z hz
    rw [List.foldlM_cons] at hz
    obtain ⟨u,op,hu⟩ := option_bind_some hz
    obtain ⟨s,a,b,d,low⟩ := ih u hu
    obtain ⟨key,_,cs,fl,_⟩ := bindV_inv op
    refine ⟨by rw [s,bindV_size op,List.length_cons,Nat.add_right_comm,Nat.add_assoc],a.trans cs,b.trans fl,?_,?_⟩
    · intro j
      rw [d,List.lookup_cons]
      cases he : j == k with
      | true =>
        have eq := Nat.beq_eq.mp he
        subst j
        rw [low k (by rw [bindV_size op,key]; exact Nat.lt_succ_self _),bindV_val_same op]; rfl
      | false =>
        rw [bindV_val_ne op (fun e => by subst j; rw [nat_beq_self] at he; cases he)]
    · intro j lt
      rw [List.lookup_cons]
      cases he : j == k with
      | true => exact False.elim (Nat.ne_of_lt lt ((Nat.beq_eq.mp he).trans key))
      | false => exact low j (by rw [bindV_size op]; exact Nat.lt_succ_of_lt lt)
end Ctx

structure CtxWf (x : Ctx) : Prop where
  floor : x.floor ≤ x.cs.size
  count : x.live = x.liveCaps.length
  top : ∀ i, x.top = some i ↔ x.floor ≤ i ∧ ∃ d s, x.cap i = some (.stackTop d s)
  closed : ∀ l h, (l,h) ∈ x.nonempty →
    x.names.closedPosExpr l = true ∧ x.names.closedPosExpr h = true

theorem CtxWf.unique_top {x : Ctx} (wf : CtxWf x) {i j d s d' s'}
    (a : x.cap i = some (.stackTop d s)) (b : x.cap j = some (.stackTop d' s')) : i = j :=
  Option.some.inj (((wf.top i).mpr ⟨(Ctx.cap_bounds a).1,d,s,a⟩).symm.trans
    ((wf.top j).mpr ⟨(Ctx.cap_bounds b).1,d',s',b⟩))

namespace Ctx
variable {x y : Ctx} {i : Nat} {c : C}

theorem fresh_inv {q} (h : x.fresh q = some y) :
    q.packs = List.range' x.nextPack q.packs.length ∧ extend x.names q = some y.names ∧
    y = {x with names := y.names, nextPack := x.nextPack + q.packs.length} := by
  obtain ⟨_,g,h⟩ := option_bind_some h
  obtain ⟨_,e,h⟩ := option_bind_some h
  cases h; exact ⟨of_decide_eq_true (guarded g),e,rfl⟩

private theorem absent {α} {xs : List α} {f : α → Bool} (h : (!xs.any f) = true) :
    ∀ a ∈ xs, f a ≠ true := by
  induction xs with
  | nil => exact fun _ e => nomatch e
  | cons a xs ih =>
    rw [List.any_cons] at h
    cases e : f a with
    | true => rw [e] at h; cases h
    | false =>
      rw [e] at h
      intro b hb
      rcases List.mem_cons.mp hb with rfl | m
      · rw [e]; exact Bool.false_ne_true
      · exact ih h b m

private theorem contains_nat {k : Nat} {xs : List Nat} (h : k ∈ xs) : xs.contains k = true := by
  induction h with
  | head => rw [List.contains, List.elem_cons,nat_beq_self]
  | tail _ _ ih =>
    unfold List.contains at *
    rw [List.elem_cons,ih]; split <;> rfl

theorem external_sound {σ} (h : x.external σ = true) :
    (∀ a c, (a,c) ∈ σ.cells → c ∉ x.names.stackCells) ∧
    (∀ a e, (a,e) ∈ σ.pos → e.baseVar ∉ x.stackPos) := by
  obtain ⟨hc,hp⟩ := (Bool.and_eq_true _ _).mp h
  exact ⟨fun a c m s => absent hc (a,c) m (contains_nat s),
    fun a e m s => absent hp (a,e) m (contains_nat s)⟩

theorem take_wf (wf : CtxWf x) (h : x.take i = some (c,y)) : CtxWf y := by
  obtain ⟨_,_,_,fl,_,_,top⟩ := take_inv h
  refine ⟨by rw [fl,take_size h]; exact wf.floor,?_,?_,?_⟩
  · rw [take_live h,wf.count,(take_liveCaps h).length_eq,List.length_cons,Nat.add_sub_cancel]
  · intro j
    rw [fl,top]
    by_cases eq : j = i
    · subst j
      rw [take_cap_same h]
      constructor
      · intro e
        split at e
        · cases e
        · rename_i ne; exact False.elim (ne (decide_eq_true e))
      · rintro ⟨_,_,_,e⟩; cases e
    · rw [take_cap_ne h eq,← wf.top]
      split
      · rename_i t; rw [of_decide_eq_true t]
        exact ⟨(fun e => nomatch e),fun e => False.elim (eq (Option.some.inj e.symm))⟩
      · exact Iff.rfl
  · obtain ⟨_,_,r⟩ := option_bind_some h
    cases r; exact wf.closed

theorem bindV_wf {v} (wf : CtxWf x) (h : x.bindV i v = some y)
    (valid : v.closedIn x.names = true) : CtxWf y := by
  obtain ⟨_,_,r⟩ := option_bind_some h
  cases r
  refine ⟨wf.floor,wf.count,wf.top,?_⟩
  cases v <;> try exact wf.closed
  all_goals
    intro l u m
    rcases List.mem_cons.mp m with eq | m
    · cases eq; exact (Bool.and_eq_true _ _).mp valid
    exact wf.closed _ _ m

private theorem top_change (h : x.bindC i c = some y) :
    y.names = x.names ∧ y.nonempty = x.nonempty ∧
      ((y.top = some i ∧ x.top = none ∧ ∃ d s, c = .stackTop d s) ∨
       (y.top = x.top ∧ ∀ d s, c ≠ .stackTop d s)) := by
  obtain ⟨_,_,h⟩ := option_bind_some h
  cases c <;> dsimp only at h
  case stackTop =>
    obtain ⟨_,hg,h⟩ := option_bind_some h
    cases h
    have old := guarded hg
    refine ⟨rfl,rfl,.inl ⟨rfl,?_,_,_,rfl⟩⟩
    cases eq : x.top <;> rw [eq] at old <;> cases old
  all_goals cases h; exact ⟨rfl,rfl,.inr ⟨rfl,fun _ _ eq => nomatch eq⟩⟩

theorem bindC_wf (wf : CtxWf x) (h : x.bindC i c = some y) : CtxWf y := by
  obtain ⟨key,_,_,fl,_⟩ := bindC_inv h
  obtain ⟨names,ne,change⟩ := top_change h
  refine ⟨by rw [fl,bindC_size h]; exact Nat.le_succ_of_le wf.floor,?_,?_,?_⟩
  · rw [bindC_live h,bindC_liveCaps h wf.floor,List.length_cons,wf.count]
  · intro j
    rw [fl]
    by_cases eq : j = i
    · subst j
      rw [bindC_cap_same h wf.floor]
      rcases change with ⟨top,_,d,s,rfl⟩ | ⟨top,other⟩
      · exact ⟨fun _ => ⟨key.symm ▸ wf.floor,d,s,rfl⟩,fun _ => top⟩
      rw [top,wf.top]
      constructor
      · rintro ⟨_,_,_,hit⟩
        exact False.elim (Nat.ne_of_lt (cap_bounds hit).2 key)
      · rintro ⟨_,d,s,hit⟩
        exact False.elim (other d s (Option.some.inj hit))
    rw [bindC_cap_ne h eq,← wf.top]
    rcases change with ⟨top,old,_⟩ | ⟨top,_⟩
    · rw [top,old]
      exact ⟨fun z => False.elim (eq (Option.some.inj z.symm)),fun z => nomatch z⟩
    rw [top]
  · rw [ne,names]; exact wf.closed

theorem fresh_wf {q} (wf : CtxWf x) (h : x.fresh q = some y) : CtxWf y := by
  obtain ⟨_,_,h⟩ := option_bind_some h
  obtain ⟨_,g,r⟩ := option_bind_some h
  obtain ⟨_,_,g⟩ := option_bind_some g
  obtain ⟨_,_,g⟩ := option_bind_some g
  cases g; cases r
  refine ⟨wf.floor,wf.count,wf.top,?_⟩
  have keep (k : Nat) (m : x.names.pos.contains k = true) :
      (q.pos ++ x.names.pos).contains k = true := by
    induction q.pos with
    | nil => exact m
    | cons j js ih =>
      unfold List.contains at *
      rw [List.cons_append,List.elem_cons,ih]; split <;> rfl
  intro l u m
  exact ⟨keep _ (wf.closed _ _ m).1,keep _ (wf.closed _ _ m).2⟩

end Ctx
end Verify

section
open Verify
variable {p : Prog} {h : RawHeap} {log : PackLog} {tid frame : Nat}
  {i : Inst} {x y : Ctx} {k : Nat} {c : C} {w u v : WorldPerm}

theorem CapListDenote_remove (take : x.take k = some (c,y))
    (caps : CapListDenote p h log tid frame i (x.liveCaps.map Prod.snd) w) :
    ∃ a b, CapDenote p h log tid frame i c a ∧
      CapListDenote p h log tid frame i (y.liveCaps.map Prod.snd) b ∧ PCM.op a b = some w := by
  have perm : ∀ {xs ys : CapPorts}, xs.Perm ys → (xs.map Prod.snd).Perm (ys.map Prod.snd) := by
    intro xs ys hp
    induction hp with
    | nil => exact .nil
    | cons _ _ ih => exact .cons _ ih
    | swap => exact .swap _ _ _
    | trans _ _ l r => exact .trans l r
  cases CapListDenote_perm (perm (Ctx.take_liveCaps take)) caps with
  | cons hd tl j => exact ⟨_,_,hd,tl,j⟩

theorem CapListDenote_insert (bind : x.bindC k c = some y) (le : x.floor ≤ x.cs.size)
    (cap : CapDenote p h log tid frame i c u)
    (caps : CapListDenote p h log tid frame i (x.liveCaps.map Prod.snd) v)
    (join : PCM.op u v = some w) :
    CapListDenote p h log tid frame i (y.liveCaps.map Prod.snd) w := by
  rw [Ctx.bindC_liveCaps bind le]; exact .cons cap caps join
end

namespace Verify
namespace Ctx
abbrev Arrays := Array (Option V) × Array (Option C)

def restore (a : Arrays) : Edit → Arrays
  | .val i => (a.1.setIfInBounds i none,a.2)
  | .cap i v => (a.1,a.2.setIfInBounds i v)

def arrays (x : Ctx) : Arrays := (x.vs,x.cs)

/-- Equality of visible entries, treating the unallocated suffix as absent.
Size inequalities allow reservation and fresh definitions between edits. -/
structure Extends (a b : Arrays) : Prop where
  vs : a.1.size ≤ b.1.size
  cs : a.2.size ≤ b.2.size
  vals : ∀ j, b.1.getD j none = a.1.getD j none
  caps : ∀ j, b.2.getD j none = a.2.getD j none

theorem Extends.refl (a) : Extends a a := ⟨Nat.le_refl _,Nat.le_refl _,fun _ => rfl,fun _ => rfl⟩

theorem Extends.trans {a b d} (h : Extends a b) (k : Extends b d) : Extends a d :=
  ⟨Nat.le_trans h.vs k.vs,Nat.le_trans h.cs k.cs,
    fun j => (k.vals j).trans (h.vals j),fun j => (k.caps j).trans (h.caps j)⟩

/-- Each undo entry records the previous value at an in-bounds index.
Reservation alone needs no undo entry. -/
inductive Recorded (outer : Ctx) : Arrays → List Edit → Prop where
  | start : Recorded outer outer.arrays []
  | reserve {a b es} : Recorded outer a es → Extends a b → Recorded outer b es
  | val {a b es i} : Recorded outer a es → i < b.1.size →
      Extends a (restore b (.val i)) → Recorded outer b (.val i :: es)
  | cap {a b es i old} : Recorded outer a es → i < b.2.size →
      Extends a (restore b (.cap i old)) → Recorded outer b (.cap i old :: es)

theorem edit_extends {α} {a b : Array (Option α)} (same : ∀ j, b.getD j none = a.getD j none)
    (le : a.size ≤ b.size) {i} (lt : i < a.size) (v : Option α) (j) :
    (b.setIfInBounds i v).getD j none = (a.setIfInBounds i v).getD j none := by
  rw [edited,edited,ite_eq_left lt,ite_eq_left (Nat.lt_of_lt_of_le lt le),same]

theorem Recorded.restore_all {outer a es} (r : Recorded outer a es)
    {b} (h : Extends a b) : Extends outer.arrays (es.foldl restore b) := by
  induction r generalizing b with
  | start => exact h
  | reserve _ ex ih => exact ih (ex.trans h)
  | val _ lt ex ih =>
    apply ih
    apply ex.trans
    exact ⟨by simp only [restore,Array.size_setIfInBounds]; exact h.vs,h.cs,
      edit_extends h.vals h.vs lt _,h.caps⟩
  | cap _ lt ex ih =>
    apply ih
    apply ex.trans
    exact ⟨h.vs,by simp only [restore,Array.size_setIfInBounds]; exact h.cs,
      h.vals,edit_extends h.caps h.cs lt _⟩

variable {outer x y : Ctx} {i : Nat} {v : V} {c : C}

private theorem undo_push {α} (a : Array (Option α)) (t : α) (j : Nat) :
    ((a.push (some t)).setIfInBounds a.size none).getD j none = a.getD j none := by
  rw [edited,pushed]
  by_cases e : a.size = j
  · subst j
    rw [ite_eq_left rfl,getD_eq,Array.getElem?_eq_none (Nat.le_refl _)]
    split <;> rfl
  rw [ite_eq_right e,ite_eq_right (Ne.symm e)]

theorem Recorded.bindV (r : Recorded outer x.arrays x.undo) (h : x.bindV i v = some y) :
    Recorded outer y.arrays y.undo := by
  obtain ⟨eq,a,b,_,u⟩ := bindV_inv h
  rw [arrays,a,b,u,eq]
  apply Recorded.val r
  · simp only [Array.size_push]; exact Nat.lt_succ_self _
  exact ⟨by simp only [arrays,restore,Array.size_setIfInBounds,Array.size_push]; exact Nat.le_succ _,
    Nat.le_refl _,undo_push _ _,fun _ => rfl⟩

theorem Recorded.bindC (r : Recorded outer x.arrays x.undo) (h : x.bindC i c = some y) :
    Recorded outer y.arrays y.undo := by
  obtain ⟨eq,b,a,_,_,u,_⟩ := bindC_inv h
  rw [arrays,a,b,u,eq]
  apply Recorded.cap r
  · simp only [Array.size_push]; exact Nat.lt_succ_self _
  exact ⟨Nat.le_refl _,by simp only [arrays,restore,Array.size_setIfInBounds,Array.size_push]
                          exact Nat.le_succ _,fun _ => rfl,undo_push _ _⟩

theorem Recorded.take (r : Recorded outer x.arrays x.undo) (h : x.take i = some (c,y)) :
    Recorded outer y.arrays y.undo := by
  obtain ⟨get,b,a,_,_,u,_⟩ := take_inv h
  obtain ⟨le,lt⟩ := cap_bounds get
  rw [Ctx.cap,ite_eq_right (Nat.not_lt_of_ge le)] at get
  rw [arrays,a,b,u]
  apply Recorded.cap r
  · simp only [Array.size_setIfInBounds]; exact lt
  refine ⟨Nat.le_refl _,by simp only [arrays,restore,Array.size_setIfInBounds]; exact Nat.le_refl _,
    fun _ => rfl,?_⟩
  intro j
  simp only [arrays,restore,edited,Array.size_setIfInBounds,ite_eq_left lt]
  by_cases e : i = j
  · subst j; rw [ite_eq_left rfl,get]
  rw [ite_eq_right e,ite_eq_right e]

theorem unwind_restores_val_cap (r : Recorded outer x.arrays x.undo) (prev : List Edit) :
    let y := x.unwind outer.toScope prev
    (∀ j, y.val j = outer.val j) ∧ (∀ j, y.cap j = outer.cap j) ∧
    (∀ j, outer.vs.size ≤ j → y.val j = none) ∧ (∀ j, outer.cs.size ≤ j → y.cap j = none) := by
  have ex := r.restore_all (.refl _)
  let y := x.unwind outer.toScope prev
  have vs : ∀ j, y.val j = outer.val j := ex.vals
  have cs : ∀ j, y.cap j = outer.cap j := by
    intro j
    change (if j < outer.floor then none else (x.undo.foldl restore x.arrays).2.getD j none) = _
    rw [ex.caps]; rfl
  refine ⟨vs,cs,?_,?_⟩
  · intro j ge; rw [vs,val,getD_eq,Array.getElem?_eq_none ge]; rfl
  · intro j ge; rw [cs,cap,getD_eq,Array.getElem?_eq_none ge]; split <;> rfl
end Ctx

private theorem reserve_array {α} {a b : Array (Option α)} {xs : List (Nat × α)}
    (h : xs.foldlM (fun ar (i,_) => do guard (ar.size == i); return ar.push none) a = some b) :
    b.size = a.size + xs.length ∧ ∀ j, b.getD j none = a.getD j none := by
  induction xs generalizing a with
  | nil => cases h; exact ⟨rfl,fun _ => rfl⟩
  | cons kv xs ih =>
    obtain ⟨i,t⟩ := kv
    rw [List.foldlM_cons] at h
    obtain ⟨_,step,rest⟩ := option_bind_some h
    obtain ⟨_,_,step⟩ := option_bind_some step
    cases step
    obtain ⟨sz,same⟩ := ih rest
    refine ⟨by rw [sz,Array.size_push,List.length_cons,Nat.add_right_comm,Nat.add_assoc],?_⟩
    intro j
    rw [same,pushed]
    split
    · rename_i e; subst j; rw [getD_eq,Array.getElem?_eq_none (Nat.le_refl _)]; rfl
    · rfl

theorem reserve_inv {x y a} (h : reserve x a = some y) :
    Ctx.Extends x.arrays y.arrays ∧ y.toScope = x.toScope ∧ y.undo = x.undo ∧
    (a.shared = true ∧ y = x ∨ a.shared = false ∧
      y.vs.size = x.vs.size + a.vs.length ∧ y.cs.size = x.cs.size + a.cs.length ∧
      y.nextPack = x.nextPack + a.q.packs.length) := by
  unfold reserve at h
  split at h
  · rename_i e; cases h; exact ⟨.refl _,rfl,rfl,.inl ⟨e,rfl⟩⟩
  · rename_i e
    obtain ⟨_,_,h⟩ := option_bind_some h
    obtain ⟨_,v,h⟩ := option_bind_some h
    obtain ⟨_,c,h⟩ := option_bind_some h
    cases h
    obtain ⟨sv,vv⟩ := reserve_array v
    obtain ⟨sc,cc⟩ := reserve_array c
    exact ⟨⟨sv.symm ▸ Nat.le_add_right _ _,sc.symm ▸ Nat.le_add_right _ _,vv,cc⟩,
      rfl,rfl,.inr ⟨(Bool.not_eq_true _).mp e,sv,sc,rfl⟩⟩

namespace Ctx
variable {x y : Ctx}

theorem Extends.liveCaps (ex : Extends x.arrays y.arrays) (fl : y.floor = x.floor) :
    y.liveCaps = x.liveCaps := by
  have same (j) : y.cap j = x.cap j := by
    rw [cap,cap,fl]; exact congrArg (fun z => if j < x.floor then none else z) (ex.caps j)
  rw [Ctx.liveCaps,Ctx.liveCaps,scan_eq (g := x.cap) (fun j _ => same j)]
  suffices ∀ n, x.cs.size ≤ n → scan x.cap n = scan x.cap x.cs.size from this _ ex.cs
  intro n
  induction n with
  | zero => intro le; rw [Nat.eq_zero_of_le_zero le]
  | succ n ih =>
    intro le
    rcases Nat.lt_or_eq_of_le le with lt | eq
    · have ge := Nat.le_of_lt_succ lt
      have empty : x.cap n = none := by
        cases g : x.cap n with
        | none => rfl
        | some => exact False.elim (Nat.not_lt_of_ge ge (cap_bounds g).2)
      rw [scan,empty]; exact ih ge
    rw [eq]

theorem Extends.wf (ex : Extends x.arrays y.arrays) (eq : y.toScope = x.toScope)
    (wf : CtxWf x) : CtxWf y := by
  have fl := congrArg Scope.floor eq
  refine ⟨by rw [fl]; exact Nat.le_trans wf.floor ex.cs,?_,?_,?_⟩
  · rw [ex.liveCaps fl,eq]; exact wf.count
  · intro j
    have same : y.cap j = x.cap j := by
      rw [cap,cap,fl]; exact congrArg (fun z => if j < x.floor then none else z) (ex.caps j)
    rw [same,eq]; exact wf.top j
  · rw [eq]; exact wf.closed

theorem reserve_wf {a} (wf : CtxWf x) (h : reserve x a = some y) : CtxWf y :=
  (reserve_inv h).1.wf (reserve_inv h).2.1 wf

theorem unwind_wf {outer : Ctx} (wf : CtxWf outer)
    (r : Recorded outer x.arrays x.undo) (prev : List Edit) :
    CtxWf (x.unwind outer.toScope prev) :=
  Extends.wf (r.restore_all (.refl _)) rfl wf

private theorem batch {op : Ctx → Nat → C → Option Ctx} {xs : CapPorts}
    (pres : ∀ {u v j t}, CtxWf u → op u j t = some v → CtxWf v)
    (wf : CtxWf x) (h : xs.foldlM (fun z (j,t) => op z j t) x = some y) : CtxWf y := by
  induction xs generalizing x with
  | nil => cases h; exact wf
  | cons hd xs ih =>
    cases hd
    rw [List.foldlM_cons] at h
    obtain ⟨_,g,h⟩ := option_bind_some h
    exact ih (pres wf g) h

theorem bindVs_wf {ids ts} (wf : CtxWf x) (h : x.bindVs ids ts = some y)
    (valid : ∀ t ∈ ts, t.closedIn x.names = true) : CtxWf y := by
  obtain ⟨_,len,run⟩ := option_bind_some h
  clear h len
  induction ids generalizing x ts with
  | nil => cases run; exact wf
  | cons j ids ih =>
    cases ts with
    | nil => cases run; exact wf
    | cons t ts =>
      rw [List.zip_cons_cons,List.foldlM_cons] at run
      obtain ⟨z,g,rest⟩ := option_bind_some run
      have names : z.names = x.names := by
        obtain ⟨_,_,last⟩ := option_bind_some (show x.bindV j t = some z from g)
        cases last; rfl
      exact ih (bindV_wf wf g (valid _ (.head _))) (fun u m => by
        rw [names]; exact valid u (.tail _ m)) rest

theorem bindCs_wf {ids ts} (wf : CtxWf x) (h : x.bindCs ids ts = some y) : CtxWf y := by
  obtain ⟨_,_,run⟩ := option_bind_some h
  exact batch (op := bindC) bindC_wf wf run

theorem consume_wf {ids ts} (wf : CtxWf x) (h : x.consume ids ts = some y) : CtxWf y := by
  obtain ⟨_,_,run⟩ := option_bind_some h
  exact batch (op := useC) (fun w g => take_wf w (useC_iff.mp g)) wf run

end Ctx

/-- Activation writes only the selected ports, after taking the moved resources. -/
def installPort {α} (ar : Array (Option α)) (port : Nat × α) :=
  ar.setIfInBounds port.1 (some port.2)

theorem activate_inv {x y a} (h : activate x a = some y) :
    ∃ z : Ctx, extend x.names a.q = some z.names ∧
      a.move.foldlM (fun u i => do return (← u.take i).2)
        {x with names := z.names, stackPos := a.stackPos ++ x.stackPos, undo := []} = some z ∧
      y.vs = a.vs.foldl installPort z.vs ∧ y.cs = a.cs.foldl installPort z.cs ∧
      y.live = z.live + a.cs.length ∧ y.floor = z.floor := by
  obtain ⟨ns,g,init⟩ := option_bind_some h
  clear h
  obtain ⟨z,run,h⟩ := option_bind_some init
  have names : z.names = ns := by
    suffices ∀ (u : Ctx) (is : List Nat), u.names = ns →
        is.foldlM (fun s i => do return (← s.take i).2) u = some z → z.names = ns from
      this _ _ rfl run
    intro u is
    induction is generalizing u with
    | nil => intro e r; cases r; exact e
    | cons i is ih =>
      intro e r
      rw [List.foldlM_cons] at r
      obtain ⟨_,step,r⟩ := option_bind_some r
      obtain ⟨_,take,step⟩ := option_bind_some step
      obtain ⟨_,_,take⟩ := option_bind_some take
      cases take; cases step; refine ih _ ?_ r; exact e
  refine ⟨z,names.symm ▸ g,by rw [names]; exact run,?_⟩
  cases h
  dsimp only
  generalize a.vs = vs
  generalize a.cs = cs
  clear run g names init
  induction vs generalizing z with
  | cons kv vs ih =>
    obtain ⟨j,t⟩ := kv
    rw [List.foldl_cons,List.foldl_cons]
    apply ih
  | nil =>
    simp only [List.foldl_nil]
    induction cs generalizing z with
    | nil => exact ⟨rfl,rfl,rfl,rfl⟩
    | cons kv cs ih =>
      obtain ⟨j,t⟩ := kv
      rw [List.foldl_cons,List.foldl_cons,List.length_cons,← Nat.add_assoc,Nat.add_right_comm]
      apply ih
end Verify

/-! ## Simultaneous substitution -/

namespace Verify

theorem mapM_cons {α β} (f : α → Option β) (a : α) (xs : List α) :
    (a :: xs).mapM f = (do return (← f a) :: (← xs.mapM f)) := by
  have loop (ys : List α) (acc : List β) :
      List.mapM.loop f ys acc = (ys.mapM f).map (acc.reverse ++ ·) := by
    induction ys generalizing acc with
    | nil => exact congrArg some (List.append_nil acc.reverse).symm
    | cons x ys ih =>
      unfold List.mapM
      rw [List.mapM.loop.eq_2,List.mapM.loop.eq_2]
      cases f x with
      | none => rfl
      | some b =>
        change List.mapM.loop f ys (b::acc) = (List.mapM.loop f ys [b]).map _
        rw [ih,ih,List.reverse_cons]
        cases ys.mapM f with
        | none => rfl
        | some zs => exact congrArg some (List.append_assoc _ _ _)
  rw [List.mapM,List.mapM.loop.eq_2]
  cases f a with
  | none => rfl
  | some b =>
    refine (loop xs [b]).trans ?_
    cases xs.mapM f <;> rfl

theorem replacePos_sound {i : Inst} {a b : PosExpr} (eq : i.evalPos a = i.evalPos b)
    (e : PosExpr) : i.evalPos (replacePos a b e) = i.evalPos e := by
  unfold replacePos
  split
  · rename_i h
    obtain ⟨base,le⟩ := (Bool.and_eq_true _ _).mp h
    rw [Inst.evalPos_shift,← eq,Inst.evalPos,Inst.evalPos,Nat.beq_eq.mp base]
    cases i.pos.find? e.baseVar with
    | none => rfl
    | some n => exact congrArg some (by dsimp only; rw [Nat.add_assoc,Nat.add_sub_of_le (of_decide_eq_true le)])
  · rfl
end Verify

namespace Inst
variable {i j : Inst} {σ : CallSubst}

theorem poolId_var (i : Inst) (r) : i.poolId (.var r) = i.evalNom .pool r := by
  rw [poolId,evalPoolRef]
  cases i.evalNom .pool r with
  | none => rfl
  | some n => cases n <;> rfl

theorem evalNom_extend {s : NomSort} {n : Nat} {Γ : NomScope}
    (fresh : Γ.freshNom s n = true) (i : Inst) (v) {t m} (mem : Γ.memNom t m = true) :
    (i.setNom s n v).evalNom t m = i.evalNom t m :=
  ((InstStable.set_fresh i v fresh).noms t m mem).symm

theorem evalPos_substPos {ps : List (PosVar × PosExpr)}
    (binds : ∀ v, i.evalPos ((ps.lookup v).getD (.var v)) = j.pos.find? v) (e : PosExpr) :
    i.evalPos (e.substPos ps) = j.evalPos e := by
  have h := binds e.baseVar
  unfold PosExpr.substPos
  cases get : ps.lookup e.baseVar with
  | none =>
    rw [get] at h
    have same : i.pos.find? e.baseVar = j.pos.find? e.baseVar := by
      change i.evalPos (.var _) = _ at h
      rw [evalPos,PosExpr.baseVar,PosExpr.delta] at h
      cases get' : i.pos.find? e.baseVar <;> rw [get'] at h <;> exact h
    unfold evalPos
    rw [same]
  | some t =>
    rw [get] at h
    change i.evalPos t = _ at h
    rw [evalPos_shift,h,evalPos]
    cases j.pos.find? e.baseVar <;> rfl

/-- Only mentioned variables need bindings. A total environment is used
for the dyadic calculation, with no defaulting of missing finite bindings. -/
theorem evalShare_substShare {ss : List (ShareVar × ShareExpr)} {s t : ShareExpr}
    (sub : substShare ss s = some t) (u v : ShareVar → PosDyadic)
    (src : ∀ k, s.mentions k = true → j.shares.find? k = some (v k))
    (dst : ∀ k, t.mentions k = true → i.shares.find? k = some (u k))
    (binds : ∀ k, s.mentions k = true →
      ((ss.lookup k).getD (.varExpr k)).eval u = some (v k)) :
    i.evalShare t = j.evalShare s := by
  rw [substShare_eq] at sub
  rw [evalShare_eq _ _ u dst,evalShare_eq _ _ v src]
  exact ShareExpr.eval_subst_of_mentions binds sub

/-- Caller i and callee j agree after simultaneous reindexing. The pool
column uses encoded identities, so a substitution may select static storage. -/
structure Realizes (i j : Inst) (σ : CallSubst) : Prop where
  cell : ∀ c, i.evalNom .cell (σ.substCell c) = j.evalNom .cell c
  brand : ∀ c, i.evalNom .brand (σ.substBrand c) = j.evalNom .brand c
  pack : ∀ c, i.evalNom .pack (σ.substPack c) = j.evalNom .pack c
  handle : ∀ c, i.evalNom .handle (σ.substHandle c) = j.evalNom .handle c
  pool : ∀ r, i.poolId ((PoolRef.var r).subst σ.pools) = j.evalNom .pool r
  pos : ∀ v, i.evalPos ((σ.pos.lookup v).getD (.var v)) = j.pos.find? v
  share : ∀ {s t}, substShare σ.shares s = some t → i.evalShare t = j.evalShare s

namespace Realizes
variable (h : Realizes i j σ)
include h

theorem poolId (r : PoolRef) : i.poolId (r.subst σ.pools) = j.poolId r := by
  cases r with
  | static => rfl
  | var r => rw [poolId_var j]; exact h.pool r

theorem poolRef (r : PoolRef) : i.evalPoolRef (r.subst σ.pools) = j.evalPoolRef r := by
  have eq := h.poolId r
  unfold Inst.poolId at eq
  generalize i.evalPoolRef (r.subst σ.pools) = a, j.evalPoolRef r = b at eq ⊢
  cases a <;> cases b <;> try rfl
  · cases eq
  · cases eq
  rename_i a b
  cases a <;> cases b <;> simp only [Option.map_some,poolKey] at eq <;> cases eq <;> rfl

theorem pools (rs : List PoolRef) :
    (rs.map (PoolRef.subst σ.pools)).mapM i.poolId = rs.mapM j.poolId := by
  induction rs with
  | nil => rfl
  | cons r rs ih => rw [List.map_cons,Verify.mapM_cons,Verify.mapM_cons,h.poolId,ih]

theorem elem (t) : resolveElem i.poolId (σ.substElem t) = resolveElem j.poolId t := by
  cases t <;> simp only [CallSubst.substElem,ElemTy.mapPool,resolveElem,h.pools]

theorem position (e) : i.evalPos (e.substPos σ.pos) = j.evalPos e := evalPos_substPos h.pos e

theorem range (c l u) :
    i.byteRange (σ.substCell c) (l.substPos σ.pos) (u.substPos σ.pos) = j.byteRange c l u := by
  unfold byteRange
  rw [h.cell,h.position,h.position]

theorem logRef (log k ps v e) :
    LogRef log i k (ps.map (PoolRef.subst σ.pools)) (σ.substPack v) e ↔
      LogRef log j k ps v e := by
  unfold LogRef
  rw [h.pack,h.pools]

omit h in
private theorem elemSize (ww : WordWidth) (σ : CallSubst) (sc : Schema) (t : ElemTy PoolRef) :
    (σ.substElem t).byteSize? ww sc = t.byteSize? ww sc := by cases t <;> rfl
omit h in
private theorem elemAlign (ww : WordWidth) (σ : CallSubst) (sc : Schema) (t : ElemTy PoolRef) :
    (σ.substElem t).align? ww sc = t.align? ww sc := by cases t <;> rfl

private def intervalAt (ww : WordWidth) (i : Inst) (s : Nat) (l u : PosExpr) (n : Nat) : Prop :=
  ∃ a, i.evalPos l = some a ∧ i.evalPos u = some (a+s*n) ∧ 0 < s ∧ a+s*n < ww.maxAddr

private theorem intervalEq (ww : WordWidth) (s l u n) :
    intervalAt ww i s (l.substPos σ.pos) (u.substPos σ.pos) n ↔ intervalAt ww j s l u n := by
  unfold intervalAt
  rw [h.position,h.position]

private def poolOwner (r : Option PoolRef) (b : AllocBlock) : Prop :=
  match r with
  | some .static => b.isStatic = true
  | some (.var _) => True
  | none => False

private def ptrSat (p : Prog) (heap : RawHeap) (i : Inst) (t : ElemTy PoolRef)
    (owner : AllocBlock → Prop) (l u : PosExpr) (k off : Nat) :=
  ∃ b stop a s, heap.getBlock k = some b ∧ owner b ∧
    i.evalPos l = some off ∧ i.evalPos u = some stop ∧ off ≤ stop ∧ stop ≤ b.size ∧
    t.align? p.wordWidth p.schema = some a ∧ (b.baseAddr + off) % a = 0 ∧
    t.byteSize? p.wordWidth p.schema = some s ∧ 0 < s ∧ (stop - off) % s = 0

variable (p : Prog) (heap : RawHeap) (log : PackLog)

theorem valSat (v : ValTy PoolRef) (x : RawVal) :
    ValSat p heap log i (σ.substVal v) x ↔ ValSat p heap log j v x := by
  cases v <;> cases x <;> first | exact Iff.rfl | skip
  case bits.ptr r _ _ => cases r <;> exact Iff.rfl
  case bits.zeroSlot r => cases r <;> exact Iff.rfl
  case bits.word r _ => cases r <;> exact Iff.rfl
  case bits.vec r _ _ => cases r <;> exact Iff.rfl
  case closure.ptr r _ _ _ k off =>
    change (∃ b, heap.getBlock k = some b ∧ off < b.size ∧
      poolOwner (i.evalPoolRef (r.subst σ.pools)) b) ↔ _
    rw [h.poolRef]; exact Iff.rfl
  case ptr.ptr t o l u k off =>
    cases o with
    | cell c =>
      change ptrSat p heap i (σ.substElem t) (fun b => i.evalNom .cell (σ.substCell c) = some b.loc)
        (l.substPos σ.pos) (u.substPos σ.pos) k off ↔ _
      unfold ptrSat
      rw [h.cell,h.position,h.position,elemSize,elemAlign]; exact Iff.rfl
    | pool r d =>
      change ptrSat p heap i (σ.substElem t) (poolOwner (i.evalPoolRef (r.subst σ.pools)))
        (l.substPos σ.pos) (u.substPos σ.pos) k off ↔ _
      unfold ptrSat
      rw [h.poolRef,h.position,h.position,elemSize,elemAlign]; exact Iff.rfl
  case len.word => exact h.intervalEq p.wordWidth _ _ _ _
  case isOne.zeroSlot => exact h.intervalEq p.wordWidth _ _ _ _
  case idx.word => exact exists_congr fun _ => and_congr_left' (h.intervalEq p.wordWidth _ _ _ _)
  case cut.word => exact exists_congr fun _ => and_congr_left' (h.intervalEq p.wordWidth _ _ _ _)
  case eqPos.zeroSlot a b =>
    change (∃ n, i.evalPos (a.substPos σ.pos) = some n ∧ i.evalPos (b.substPos σ.pos) = some n) ↔ _
    rw [h.position,h.position]; exact Iff.rfl
  case ltPos.zeroSlot a b =>
    change (∃ m n, i.evalPos (a.substPos σ.pos) = some m ∧
      i.evalPos (b.substPos σ.pos) = some n ∧ m < n) ↔ _
    rw [h.position,h.position]; exact Iff.rfl
  case align.zeroSlot c a n =>
    change (∃ l off, i.evalNom .cell (σ.substCell c) = some l ∧
      i.evalPos (a.substPos σ.pos) = some off ∧ ByteRange.aligned ⟨l,off,off⟩ heap n) ↔ _
    rw [h.cell,h.position]; exact Iff.rfl
  case threadId.word v x => exact and_congr_left' (iff_of_eq (congrArg (· = some x.toNat) (h.handle v)))
  all_goals exact exists_congr fun _ => and_congr_left' (h.logRef _ _ _ _ _)

theorem span (t c l u r ty) :
    Span p heap i (σ.substElem t) (σ.substCell c) (l.substPos σ.pos) (u.substPos σ.pos) r ty ↔
      Span p heap j t c l u r ty := by
  unfold Span
  rw [h.range,h.elem]

theorem read {m n} (sub : ReadPerm.subst σ.shares m = some n) :
    i.readMode n = j.readMode m ∧ (n = .imm ↔ m = .imm) := by
  cases m with
  | imm => cases sub; exact ⟨rfl,Iff.rfl⟩
  | share s =>
    change (substShare σ.shares s).map ReadPerm.share = some n at sub
    cases hs : substShare σ.shares s with
    | none => rw [hs] at sub; cases sub
    | some t =>
      rw [hs] at sub; cases sub
      exact ⟨congrArg (Option.map Perm.share) (h.share hs),⟨(fun e => nomatch e),fun e => nomatch e⟩⟩

theorem mode {m n} (sub : MemPerm.subst σ.shares m = some n) :
    i.flatMode n = j.flatMode m ∧ (n = .uninit ↔ m = .uninit) := by
  cases m with
  | uninit => cases sub; exact ⟨rfl,Iff.rfl⟩
  | read r =>
    change (r.subst σ.shares).map MemPerm.read = some n at sub
    cases hr : r.subst σ.shares with
    | none => rw [hr] at sub; cases sub
    | some t =>
      rw [hr] at sub; cases sub
      exact ⟨(h.read hr).1,⟨(fun e => nomatch e),fun e => nomatch e⟩⟩

omit h in
private theorem width (ww : WordWidth) (ty : AtomicTy PoolRef) (σ : CallSubst) :
    (ty.mapPool (PoolRef.subst σ.pools)).byteWidth ww = ty.byteWidth ww := by cases ty <;> rfl

variable (tid frame : Nat)

theorem flat {c d} (sub : σ.substCap c = some d) :
    (FlatSat p heap i d ↔ FlatSat p heap j c) ∧
    denoteFlatCap p.wordWidth i tid frame d = denoteFlatCap p.wordWidth j tid frame c := by
  cases c <;> rw [CallSubst.substCap] at sub
  case mem t c l u m =>
    cases m with
    | uninit =>
      cases sub
      refine ⟨exists_congr fun _ => exists_congr fun _ => h.span p heap _ _ _ _ _ _,?_⟩
      cases t <;> dsimp only [CallSubst.substElem,ElemTy.mapPool,denoteFlatCap,
        ByteRange.flatWorld,flatMode] <;> rw [h.range]
    | read m =>
      change ((m.subst σ.shares).map MemPerm.read >>= _) = _ at sub
      cases hm : m.subst σ.shares with
      | none => rw [hm] at sub; cases sub
      | some n =>
        rw [hm] at sub; cases sub
        refine ⟨Iff.rfl,?_⟩
        cases t <;> first | rfl | (dsimp only [CallSubst.substElem,ElemTy.mapPool,denoteFlatCap,
          ByteRange.flatWorld,flatMode]; rw [h.range,(h.read hm).1])
  case poolCap =>
    obtain ⟨_,s,sub⟩ := option_bind_some sub
    cases sub
    constructor
    · simp only [FlatSat,h.poolRef,(h.read s).2]
    · dsimp only [denoteFlatCap]
      rw [h.poolId,(h.read s).1]
  case atomic =>
    obtain ⟨_,s,sub⟩ := option_bind_some sub
    cases sub
    constructor
    · dsimp only [FlatSat]
      rw [h.range,width]
    · dsimp only [denoteFlatCap]
      rw [h.range,h.share s,width]
  case «opaque» =>
    obtain ⟨_,s,sub⟩ := option_bind_some sub
    cases sub
    simp only [true_and,FlatSat,denoteFlatCap,h.share s]
  case threadHandle =>
    obtain ⟨_,_,sub⟩ := option_bind_some sub
    cases sub
    simp only [true_and,FlatSat,denoteFlatCap,h.handle]
  case pad | tagTok | reclaim =>
    obtain ⟨_,s,sub⟩ := option_bind_some sub
    cases sub
    constructor
    · dsimp only [FlatSat]
      rw [h.range] <;> first | rw [h.poolRef] | rw [(h.mode s).2]
    · dsimp only [denoteFlatCap,ByteRange.flatWorld]
      rw [h.range,(h.mode s).1]
      try rw [h.poolId]
  case effect e =>
    cases sub
    exact ⟨Iff.rfl, by cases e <;> rfl⟩
  all_goals
    cases sub
    constructor
    · first | exact Iff.rfl | (dsimp only [FlatSat]; first | rw [h.range] | rw [h.poolRef])
    · dsimp only [denoteFlatCap] <;> first | rw [h.cell] | rw [h.poolId] | rw [h.brand]

omit h in
private theorem copyEq (σ : CallSubst) (p : Prog) (t : ElemTy PoolRef) :
    (σ.substElem t).isCopy p.schema p.packs = t.isCopy p.schema p.packs := by
  cases t <;> rfl

theorem capDenote {c d w} (sub : σ.substCap c = some d)
    (sat : CapDenote p heap log tid frame j c w) : CapDenote p heap log tid frame i d w := by
  cases sat with
  | flat den ok =>
    have f := h.flat p heap tid frame sub
    exact .flat (f.2.trans den) (f.1.mpr ok)
  | copy span copy mode elems =>
    rename_i t c l u r ty m
    change ((m.subst σ.shares).map MemPerm.read >>= _) = _ at sub
    cases hm : m.subst σ.shares with
    | none => rw [hm] at sub; cases sub
    | some n =>
      rw [hm] at sub; cases sub
      refine .copy ((h.span _ _ _ _ _ _ _ _).mpr span) ((copyEq _ _ _).trans copy) ?_ elems
      rw [ByteRange.readWorld,(h.read hm).1]; exact mode
  | own span lin elems op =>
    cases sub
    exact .own ((h.span _ _ _ _ _ _ _ _).mpr span) ((copyEq _ _ _).trans lin) elems op
  | packCap ref sat lin caps =>
    cases sub
    exact .packCap ((h.logRef _ _ _ _ _).mpr ref) sat lin caps

/-- Linear reads use the literal full share. This is the side condition
checked by allowed, and is only needed when inverting substitution. -/
def AllowedRead (p : Prog) : CapTy PoolRef → Prop
  | .mem t _ _ _ (.read m) => t.isCopy p.schema p.packs = false → m = .share .one
  | _ => True

private theorem invertFlat {c d w} (sub : σ.substCap c = some d)
    (den : denoteFlatCap p.wordWidth i tid frame d = some w) (ok : FlatSat p heap i d) :
    CapDenote p heap log tid frame j c w :=
  let f := h.flat p heap tid frame sub
  .flat (f.2.symm.trans den) (f.1.mp ok)

theorem capDenote_inv {c d w} (sub : σ.substCap c = some d) (ok : AllowedRead p c)
    (sat : CapDenote p heap log tid frame i d w) : CapDenote p heap log tid frame j c w := by
  have flat := h.invertFlat p heap log tid frame (w := w) sub
  cases c <;> rw [CallSubst.substCap] at sub
  case mem t c l u m =>
    cases m with
    | uninit => cases sub; cases sat with | flat a b => exact flat a b
    | read m =>
      change ((m.subst σ.shares).map MemPerm.read >>= _) = _ at sub
      cases hm : m.subst σ.shares with
      | none => rw [hm] at sub; cases sub
      | some n =>
        rw [hm] at sub; cases sub
        cases sat with
        | flat a b => exact flat a b
        | copy span cp mode elems =>
          refine .copy ((h.span _ _ _ _ _ _ _ _).mp span) ((copyEq _ _ _).symm.trans cp) ?_ elems
          rw [ByteRange.readWorld,← (h.read hm).1]; exact mode
        | own span lin elems op =>
          have nc := (copyEq _ _ _).symm.trans lin
          have eq : m = .share .one := ok nc
          subst m
          exact .own ((h.span _ _ _ _ _ _ _ _).mp span) nc elems op
  case packCap =>
    cases sub
    cases sat with
    | flat a b => exact flat a b
    | packCap ref sat lin caps => exact .packCap ((h.logRef _ _ _ _ _).mp ref) sat lin caps
  all_goals
    try obtain ⟨_,_,sub⟩ := option_bind_some sub
    cases sub
    cases sat with | flat a b => exact flat a b

theorem capListDenote {cs ds w} (sub : cs.mapM σ.substCap = some ds)
    (sat : CapListDenote p heap log tid frame j cs w) :
    CapListDenote p heap log tid frame i ds w := by
  induction cs generalizing ds w with
  | nil => cases sub; cases sat; exact .nil
  | cons c cs ih =>
    rw [Verify.mapM_cons] at sub
    obtain ⟨_,hd,sub⟩ := option_bind_some sub
    obtain ⟨_,tl,sub⟩ := option_bind_some sub
    cases sub
    cases sat with
    | cons a b join => exact .cons (h.capDenote _ _ _ _ _ hd a) (ih tl b) join

theorem capListDenote_inv {cs ds w} (sub : cs.mapM σ.substCap = some ds)
    (ok : ∀ c ∈ cs, AllowedRead p c) (sat : CapListDenote p heap log tid frame i ds w) :
    CapListDenote p heap log tid frame j cs w := by
  induction cs generalizing ds w with
  | nil => cases sub; cases sat; exact .nil
  | cons c cs ih =>
    rw [Verify.mapM_cons] at sub
    obtain ⟨_,hd,sub⟩ := option_bind_some sub
    obtain ⟨_,tl,sub⟩ := option_bind_some sub
    cases sub
    cases sat with
    | cons a b join =>
      exact .cons (h.capDenote_inv _ _ _ _ _ hd (ok c (.head _)) a)
        (ih tl (fun e mem => ok e (.tail _ mem)) b) join
end Realizes
end Inst

namespace ExistsWits
variable {i j : Inst} {w : ExistsWits}

theorem realizes (cells : ∀ c, i.evalNom .cell (w.toCallSubst.substCell c) = j.evalNom .cell c)
    (packs : ∀ k, i.evalNom .pack (w.toCallSubst.substPack k) = j.evalNom .pack k)
    (handles : ∀ k, i.evalNom .handle (w.toCallSubst.substHandle k) = j.evalNom .handle k)
    (pools : ∀ k, i.poolId ((PoolRef.var k).subst w.pools) = j.evalNom .pool k)
    (pos : ∀ v, i.evalPos ((w.pos.lookup v).getD (.var v)) = j.pos.find? v)
    (brands : i.noms.brand = j.noms.brand) (shares : i.shares = j.shares) :
    i.Realizes j w.toCallSubst := by
  refine ⟨cells,fun c => congrArg (fun m => SortedMap.find? m c) brands,packs,handles,pools,pos,?_⟩
  intro s t sub
  change substShare [] s = some t at sub
  rw [substShare_nil] at sub; cases sub
  let Γ : NomScope := { shares := s.terms.map Prod.fst }
  have st : InstStable Γ i j :=
    ⟨(fun sort _ mem => by cases sort <;> cases mem), (fun _ m => nomatch m),
      fun _ _ => by rw [shares]⟩
  apply st.evalShare
  have hit {xs : List Nat} {k} (m : k ∈ xs) : xs.any (fun n => decide (k = n)) = true := by
    induction m with
    | head => rw [List.any_cons,decide_eq_true rfl,Bool.true_or]
    | tail _ _ ih => rw [List.any_cons,ih,Bool.or_true]
  unfold ShareExpr.varsIn
  suffices ∀ xs : List (ShareVar × PosDyadicCoeff), (∀ a ∈ xs, a.1 ∈ Γ.shares) →
      xs.all (fun a => Γ.shares.any fun n => decide (a.1 = n)) = true from
    this s.terms fun _ m => mem_map_of_mem Prod.fst m
  intro xs
  induction xs with
  | nil => intro; rfl
  | cons a xs ih =>
    intro all
    exact (Bool.and_eq_true _ _).mpr ⟨hit (all a (.head _)),ih (fun _ m => all _ (.tail _ m))⟩
end ExistsWits

namespace Verify

/-! ## Layout partitions -/

abbrev Interval := Nat × Nat

def discPieces (d : Interval) : List Interval := if d.2 = 0 then [] else [d]

/-- A traversal in increasing address order, with no gaps or empty segments. -/
inductive Tiling (limit : Nat) : Nat → List Interval → Prop where
  | done : Tiling limit limit []
  | next {lo n xs} : 0 < n → Tiling limit (lo+n) xs → Tiling limit lo ((lo,n)::xs)

def Partition (size pos : Nat) (xs : List Interval) :=
  ∃ ordered, xs.Perm ordered ∧ Tiling size pos ordered

def Apart (x y : Interval) := x.1 + x.2 ≤ y.1 ∨ y.1 + y.2 ≤ x.1

theorem Tiling.bounds {size pos xs} (h : Tiling size pos xs) :
    pos ≤ size ∧ ∀ x ∈ xs, pos ≤ x.1 ∧ 0 < x.2 ∧ x.1 + x.2 ≤ size := by
  induction h with
  | done => exact ⟨Nat.le_refl _,fun _ m => nomatch m⟩
  | @next lo n xs hn _ ih =>
    have le := Nat.le_add_right lo n
    refine ⟨Nat.le_trans le ih.1,?_⟩
    intro x m
    rcases List.mem_cons.mp m with rfl | m
    · exact ⟨Nat.le_refl _,hn,ih.1⟩
    exact ⟨Nat.le_trans le (ih.2 _ m).1,(ih.2 _ m).2⟩

private theorem apart_perm {xs ys} (p : List.Perm xs ys) (h : xs.Pairwise Apart) :
    ys.Pairwise Apart := by
  induction p with
  | nil => exact .nil
  | cons _ perm ih =>
    obtain ⟨a,b⟩ := List.pairwise_cons.mp h
    exact .cons (fun _ m => a _ (perm.mem_iff.mpr m)) (ih b)
  | swap x y xs =>
    obtain ⟨a,b⟩ := List.pairwise_cons.mp h
    obtain ⟨c,d⟩ := List.pairwise_cons.mp b
    refine .cons ?_ (.cons (fun _ m => a _ (.tail _ m)) d)
    intro z m
    rcases List.mem_cons.mp m with rfl | m
    · exact Or.symm (a _ (.head _))
    exact c z m
  | trans _ _ ih jk => exact jk (ih h)

theorem Partition.disjoint {size pos xs} (h : Partition size pos xs) : xs.Pairwise Apart := by
  obtain ⟨ys,perm,t⟩ := h
  apply apart_perm perm.symm
  clear perm
  induction t with
  | done => exact .nil
  | next _ rest ih => exact .cons (fun _ m => .inl (rest.bounds.2 _ m).1) ih

private theorem Partition.next {size pos n xs ys} (perm : xs.Perm ((pos,n)::ys))
    (posn : 0 < n) (h : Partition size (pos+n) ys) : Partition size pos xs := by
  obtain ⟨zs,ord,t⟩ := h
  exact ⟨_,perm.trans (.cons _ ord),.next posn t⟩

private theorem padStep {size pos xs d k n} {ys : List Interval × Interval}
    (h : (k == pos && n > 0 && covers size d (pos+n) xs ys.1 ys.2) = true)
    (ih : ∀ {a b c e}, covers size d a b c e = true →
      Partition size a (b ++ (c ++ discPieces e))) :
    Partition size pos (xs ++ ((k,n)::ys.1 ++ discPieces ys.2)) := by
  obtain ⟨g,rest⟩ := (Bool.and_eq_true _ _).mp h
  obtain ⟨eq,hp⟩ := (Bool.and_eq_true _ _).mp g
  cases Nat.beq_eq.mp eq
  exact Partition.next List.perm_middle (of_decide_eq_true hp) (ih rest)

theorem covers_sound {size fuel pos xs ys d} (ok : covers size fuel pos xs ys d = true) :
    Partition size pos (xs ++ (ys ++ discPieces d)) := by
  induction fuel generalizing pos xs ys d with
  | zero =>
    obtain ⟨off,n⟩ := d
    cases xs <;> cases ys <;> cases n <;> try cases ok
    cases Nat.beq_eq.mp ok
    exact ⟨[],.nil,.done⟩
  | succ fuel ih =>
    obtain ⟨off,n⟩ := d
    rw [covers.eq_def] at ok
    dsimp only at ok
    split at ok
    · rename_i h
      obtain ⟨eq,nz⟩ := (Bool.and_eq_true _ _).mp h
      have ne : n ≠ 0 := by intro e; cases e; cases nz
      cases Nat.beq_eq.mp eq
      rw [discPieces,ite_eq_right ne,← List.append_assoc]
      have rest := ih ok
      change Partition _ _ (xs ++ (ys ++ [])) at rest
      rw [← List.append_assoc] at rest
      exact Partition.next List.perm_middle (Nat.pos_of_ne_zero ne) rest
    cases xs with
    | nil =>
      cases ys with
      | nil => cases ok
      | cons y ys =>
        obtain ⟨k,l⟩ := y
        exact padStep (xs := []) (ys := (ys,(off,n))) ok ih
    | cons x xs =>
      obtain ⟨i,j⟩ := x
      dsimp only at ok
      split at ok
      · rename_i eq
        cases Nat.beq_eq.mp eq
        obtain ⟨hp,rest⟩ := (Bool.and_eq_true _ _).mp ok
        exact Partition.next (.refl _) (of_decide_eq_true hp) (ih rest)
      cases ys with
      | nil => cases ok
      | cons y ys =>
        obtain ⟨k,l⟩ := y
        exact padStep (xs := (i,j)::xs) (ys := (ys,(off,n))) ok ih

private theorem present {α} {x : Option α} (e : x.isSome = true) : ∃ v, x = some v := by
  cases x with
  | none => cases e
  | some v => exact ⟨v,rfl⟩

private theorem all_mem {α} {f : α → Bool} {xs : List α} (h : xs.all f = true) :
    ∀ x ∈ xs, f x = true := by
  induction xs with
  | nil => exact fun _ m => nomatch m
  | cons x xs ih =>
    obtain ⟨a,b⟩ := (Bool.and_eq_true _ _).mp h
    intro y m
    rcases List.mem_cons.mp m with rfl | m
    · exact a
    exact ih b _ m

theorem listGet_eq {α} (xs : List α) (j : Nat) : listGet xs j = xs[j]? := by
  induction xs generalizing j with
  | nil => rfl
  | cons x xs ih => cases j with
    | zero => rfl
    | succ j => exact ih j

private theorem zipped {α} {xs : List α} {x} {j : Nat} (get : xs[j]? = some x) :
    xs.zipIdx[j]? = some (x,j) := by
  rw [List.getElem?_zipIdx,get,Nat.zero_add]; rfl

theorem mapM_inv {α β : Type} {f : α → Option β} {xs ys} (h : List.mapM f xs = some ys) :
    ys.length = xs.length ∧ ∀ (j : Nat) x, xs[j]? = some x → ∃ y, ys[j]? = some y ∧ f x = some y := by
  induction xs generalizing ys with
  | nil => cases h; exact ⟨rfl,fun _ _ m => nomatch m⟩
  | cons x xs ih =>
    rw [mapM_cons] at h
    obtain ⟨a,ha,h⟩ := option_bind_some h
    obtain ⟨b,hb,h⟩ := option_bind_some h
    cases h
    refine ⟨congrArg Nat.succ (ih hb).1,?_⟩
    intro j y get
    cases j with
    | zero => cases get; exact ⟨_,rfl,ha⟩
    | succ j => exact (ih hb).2 j y get

structure FieldAt (p : Env) (cl : ContainerLayout) (f : FieldLayout) (span : Interval) : Prop where
  valid : validElem p f.ty = true
  offset : span.1 = f.off
  size : p.sizeOfElem f.ty = some span.2
  aligned : ∃ a, p.alignOfElem f.ty = some a ∧ a ≠ 0 ∧ cl.align % a = 0 ∧ f.off % a = 0
  pools : (match f.ty with
    | .data _ ps | .pack _ ps _ => ps
    | _ => []).all (fun | .static => true | .param k => decide (k < cl.poolArity)) = true

theorem geometry_sound {p cl a i} (ok : geometry p cl a i = true) :
    ∃ fs : List Interval, fs.length = a.fields.length ∧
      (∀ (j : Nat) f, a.fields[j]? = some f → ∃ x, fs[j]? = some x ∧ FieldAt p cl f x) ∧
      Partition cl.byteSize 0 (fs ++ (a.pads ++ discPieces (discRange p.wordWidth cl.disc i))) := by
  unfold geometry at ok
  obtain ⟨_,run⟩ := present ok
  obtain ⟨fs,map,run⟩ := option_bind_some run
  obtain ⟨_,cov,_⟩ := option_bind_some run
  have inv := mapM_inv map
  refine ⟨fs,inv.1,?_,covers_sound (guarded cov)⟩
  intro j f get
  obtain ⟨x,atx,h⟩ := inv.2 j f get
  obtain ⟨_,v,h⟩ := option_bind_some h
  obtain ⟨_,ps,h⟩ := option_bind_some h
  obtain ⟨align,ha,h⟩ := option_bind_some h
  obtain ⟨_,g,h⟩ := option_bind_some h
  obtain ⟨n,hn,h⟩ := option_bind_some h
  cases h
  have gg := guarded g
  obtain ⟨g1,g2⟩ := (Bool.and_eq_true _ _).mp gg
  obtain ⟨nz,g1⟩ := (Bool.and_eq_true _ _).mp g1
  refine ⟨_,atx,guarded v,rfl,hn,⟨align,ha,?_,Nat.beq_eq.mp g1,Nat.beq_eq.mp g2⟩,guarded ps⟩
  intro e; subst align; cases nz

theorem layout_arm {p cl a i} (ok : layout p cl = true) (get : listGet cl.arms i = some a) :
    geometry p cl a i = true ∧
      (∀ off n, discRange p.wordWidth cl.disc i = (off,n) → n ≠ 0 →
        off % n = 0 ∧ cl.align % n = 0) := by
  unfold layout at ok
  obtain ⟨base,all⟩ := (Bool.and_eq_true _ _).mp ok
  rw [listGet_eq] at get
  refine ⟨all_mem all _ (List.mem_of_getElem? (zipped get)),?_⟩
  have d := ((Bool.and_eq_true _ _).mp base).2
  intro off n spec nz
  cases e : cl.disc <;> rw [e] at spec d <;> rw [discRange] at spec
  · cases spec; exact False.elim (nz rfl)
  · cases spec
    obtain ⟨t,u⟩ := (Bool.and_eq_true _ _).mp d
    exact ⟨Nat.beq_eq.mp ((Bool.and_eq_true _ _).mp t).2,Nat.beq_eq.mp u⟩
  · split at spec
    · cases spec
      obtain ⟨t,u⟩ := (Bool.and_eq_true _ _).mp d
      exact ⟨Nat.beq_eq.mp ((Bool.and_eq_true _ _).mp t).2,Nat.beq_eq.mp u⟩
    cases spec; exact False.elim (nz rfl)

/-! ## Stored representations -/

/-- The join can forget nonzero evidence or allow a null pointer. -/
def Widens (a b : SlotRep) : Prop :=
  a = b ∨ (a = .word true ∧ b = .word false) ∨ (a = .ptr ∧ b = .optPtr)

def Zeroable (r : SlotRep) : Prop := r = .word false ∨ r = .optPtr

def SlotFits (known : Reps) (copy : Bool) (a : PackArm) (i : Nat) (r : SlotRep) : Prop :=
  match a.valTypes[i]? with
  | none => Zeroable r
  | some v => ∃ s, slot known copy a v = some s ∧ Widens s.rep r

structure StorageSpec (pd : PackDecl) (known : Reps) (rs : List SlotRep) : Prop where
  count : rs.length = pd.slotCount
  disc : StoredDisc rs pd.disc
  fits : ∀ a ∈ pd.arms, ∀ (i : Nat) r, rs[i]? = some r → SlotFits known pd.isCopy a i r

private def Accepts (x : Option Slot) (r : SlotRep) : Prop :=
  match x with | none => Zeroable r | some a => Widens a.rep r

private theorem joinSlot_inv {i k nullNiche x y z} (ok : joinSlot i k nullNiche x y = some z) :
    Accepts x z.rep ∧
    Widens y.rep z.rep ∧ (i = k → z.rep = if nullNiche then .optPtr else .word false) := by
  unfold joinSlot at ok
  split at ok
  · obtain ⟨_,hg,step⟩ := option_bind_some ok
    cases x with
    | some => cases guarded hg
    | none =>
      cases nullNiche <;> simp only [Bool.false_eq_true,↓reduceIte] at step
      · obtain ⟨_,g,res⟩ := option_bind_some step
        cases res
        exact ⟨Or.inl rfl,Or.inr (.inl ⟨of_decide_eq_true (guarded g),rfl⟩),fun _ => rfl⟩
      · obtain ⟨_,g,res⟩ := option_bind_some step
        cases res
        exact ⟨Or.inr rfl,Or.inr (.inr ⟨of_decide_eq_true (guarded g),rfl⟩),fun _ => rfl⟩
  rename_i hne
  have trivialEnd : i = k → z.rep = if nullNiche then .optPtr else .word false :=
    fun e => False.elim (hne (Nat.beq_eq.mpr e))
  obtain ⟨yr,yt⟩ := y
  cases x with
  | none =>
    cases yr with
    | word b =>
      cases b <;> cases ok
      exact ⟨Or.inl rfl,Or.inl rfl,trivialEnd⟩
    | ptr => cases ok
    | optPtr => cases ok; exact ⟨Or.inr rfl,Or.inl rfl,trivialEnd⟩
  | some x =>
    obtain ⟨xr,xt⟩ := x
    cases xr <;> cases yr
    case word.word a b =>
      cases ok
      refine ⟨?_,?_,trivialEnd⟩ <;> cases a <;> cases b <;>
        first | exact Or.inl rfl | exact Or.inr (.inl ⟨rfl,rfl⟩)
    all_goals
      obtain ⟨_,g,res⟩ := option_bind_some ok
      cases res
      refine ⟨?_,?_,trivialEnd⟩ <;>
        first | exact Or.inl rfl | exact Or.inr (.inr ⟨rfl,rfl⟩) | exact Or.inl (of_decide_eq_true (guarded g)).2
private theorem slotFits_of_map {known copy} {a : PackArm} {xs} {i : Nat} {r}
    (m : a.valTypes.mapM (slot known copy a) = some xs)
    (ok : Accepts xs[i]? r) : SlotFits known copy a i r := by
  unfold SlotFits
  cases h : a.valTypes[i]? with
  | none =>
    have le : a.valTypes.length ≤ i := by
      apply Nat.le_of_not_lt
      intro lt; rw [List.getElem?_eq_getElem lt] at h; cases h
    rw [List.getElem?_eq_none ((mapM_inv m).1.symm ▸ le : xs.length ≤ i)] at ok
    exact ok
  | some v =>
    obtain ⟨s,get,run⟩ := (mapM_inv m).2 i v h
    rw [get] at ok
    exact ⟨s,run,ok⟩

private theorem niche_storage {pd : PackDecl} {known} {a b : PackArm} {k xs ys rs}
    (arms : pd.arms = [a,b]) (disc : pd.disc = .nicheNull k ∨ pd.disc = .nicheZero k)
    (lt : k < pd.slotCount) (len : b.valTypes.length = pd.slotCount)
    (mx : a.valTypes.mapM (slot known pd.isCopy a) = some xs)
    (my : b.valTypes.mapM (slot known pd.isCopy b) = some ys)
    (mz : ys.zipIdx.mapM (fun (y,i) => joinSlot i k (decide (pd.disc = .nicheNull k))
      xs.toArray[i]? y) = some rs) : StorageSpec pd known (rs.map Slot.rep) := by
  have ly := (mapM_inv my).1.trans len
  have lr := (mapM_inv mz).1
  rw [List.length_zipIdx,ly] at lr
  have atIdx (i : Nat) (hi : i < pd.slotCount) :
      ∃ s, rs[i]? = some s ∧ Accepts xs[i]? s.rep ∧ Accepts ys[i]? s.rep ∧
        (i = k → s.rep = if decide (pd.disc = .nicheNull k) then .optPtr else .word false) := by
    have get := List.getElem?_eq_getElem (l := ys) (ly.symm ▸ hi : i < ys.length)
    obtain ⟨z,gz,run⟩ := (mapM_inv mz).2 i _ (zipped get)
    dsimp only at run
    rw [List.getElem?_toArray] at run
    obtain ⟨left,right,d⟩ := joinSlot_inv run
    exact ⟨z,gz,left,by rw [get]; exact right,d⟩
  refine ⟨(List.length_map _).trans lr,?_,?_⟩
  · obtain ⟨s,get,_,_,d⟩ := atIdx k lt
    have key := d rfl
    cases disc with
    | inl h | inr h =>
      rw [h] at key ⊢
      rw [StoredDisc,listGet_eq,List.getElem?_map,get,Option.map_some,key]
      simp only [decide_true,reduceCtorEq,decide_false,Bool.false_eq_true,↓reduceIte]
  intro c mem i r get
  obtain ⟨bound,_⟩ := List.getElem?_eq_some_iff.mp get
  rw [List.length_map,lr] at bound
  obtain ⟨s,gs,left,right,_⟩ := atIdx i bound
  rw [List.getElem?_map,gs] at get
  cases get
  rw [arms] at mem
  rcases List.mem_cons.mp mem with rfl | m
  · exact slotFits_of_map mx left
  cases m with
  | head => exact slotFits_of_map my right
  | tail _ m => cases m

theorem storage_sound {pd known rs} (ok : storage pd known = some rs) :
    StorageSpec pd known (rs.map Slot.rep) := by
  unfold storage at ok
  obtain ⟨_,_,run⟩ := option_bind_some ok
  split at run
  · rename_i a hd ha
    obtain ⟨_,g,m⟩ := option_bind_some run
    have len := (mapM_inv m).1.trans (Nat.beq_eq.mp (guarded g))
    refine ⟨(List.length_map _).trans len,by rw [hd]; trivial,?_⟩
    intro c mem i r get
    rw [ha] at mem
    cases mem with
    | tail _ mem => cases mem
    | head =>
      apply slotFits_of_map m
      rw [List.getElem?_map] at get
      cases atI : rs[i]? <;> rw [atI] at get <;> cases get
      exact Or.inl rfl
  · rename_i k a b hd ha
    obtain ⟨_,g,run⟩ := option_bind_some run
    obtain ⟨xs,mx,run⟩ := option_bind_some run
    obtain ⟨ys,my,mz⟩ := option_bind_some run
    obtain ⟨pair,len⟩ := (Bool.and_eq_true _ _).mp (guarded g)
    exact niche_storage ha (.inl hd) (of_decide_eq_true ((Bool.and_eq_true _ _).mp pair).1)
      (Nat.beq_eq.mp len) mx my mz
  · rename_i k a b hd ha
    obtain ⟨_,g,run⟩ := option_bind_some run
    obtain ⟨xs,mx,run⟩ := option_bind_some run
    obtain ⟨ys,my,mz⟩ := option_bind_some run
    obtain ⟨pair,len⟩ := (Bool.and_eq_true _ _).mp (guarded g)
    exact niche_storage ha (.inr hd) (of_decide_eq_true ((Bool.and_eq_true _ _).mp pair).1)
      (Nat.beq_eq.mp len) mx my mz
  · cases run

theorem storableKind_sound {pd known rs} (ok : storableKind? pd known = some rs) :
    StorageSpec pd known rs := by
  unfold storableKind? at ok
  cases h : storage pd known <;> rw [h] at ok <;> cases ok
  exact storage_sound h

private theorem any_mem {α} {f : α → Bool} {xs : List α} (h : xs.any f = true) :
    ∃ x ∈ xs, f x = true := by
  induction xs with
  | nil => cases h
  | cons x xs ih =>
    cases t : f x with
    | true => exact ⟨x,.head _,t⟩
    | false =>
      rw [List.any_cons,t,Bool.false_or] at h
      obtain ⟨y,m,g⟩ := ih h
      exact ⟨y,.tail _ m,g⟩

private theorem orTrue {x y : Bool} (h : (x || y) = true) : x = true ∨ y = true := by
  cases x with
  | true => exact .inl rfl
  | false => exact .inr h

section
variable {p : Prog} {h : RawHeap} {log : PackLog} {e : PackEntry} {pd : PackDecl}
  {a : PackArm} {i : Inst} {tid frame : Nat}

theorem payload_mem {ts xs t} (sat : PayloadSat p h log i ts xs) (m : t ∈ ts) :
    ∃ x, ValSat p h log i t x := by
  induction sat with
  | nil | pad => cases m
  | cons hd _ ih =>
    rcases List.mem_cons.mp m with rfl | m
    · exact ⟨_,hd⟩
    exact ih m

theorem capList_mem {cs w c} (sat : CapListDenote p h log tid frame i cs w) (m : c ∈ cs) :
    ∃ x, CapDenote p h log tid frame i c x := by
  induction cs generalizing w with
  | nil => cases m
  | cons hd tl ih =>
    cases sat with
    | cons hd rest _ =>
      rcases List.mem_cons.mp m with rfl | m
      · exact ⟨_,hd⟩
      exact ih rest m

theorem strictRange_sound {l u lo hi}
    (sat : EntrySat p h log e pd a) (strict : strictRange a l u = true)
    (low : e.armInst.evalPos l = some lo) (high : e.armInst.evalPos u = some hi) :
    lo < hi := by
  obtain ⟨past,_,vs,zs⟩ := sat.payload
  have step {s n x : Nat} (lhs : e.armInst.evalPos l = some x)
      (rhs : e.armInst.evalPos u = some (x+s*n)) (hs : 0 < s) (hn : 0 < n) : lo < hi := by
    rw [low] at lhs; rw [high] at rhs
    cases lhs; cases rhs
    exact Nat.lt_add_of_pos_right (Nat.mul_pos hs hn)
  rcases orTrue strict with first | last
  · rcases orTrue first with base | wit
    · obtain ⟨eq,lt⟩ := (Bool.and_eq_true _ _).mp base
      unfold Inst.evalPos at low high
      rw [Nat.beq_eq.mp eq] at low
      cases g : e.armInst.pos.find? u.baseVar <;> rw [g] at low high <;> cases low
      cases high
      exact Nat.add_lt_add_left (of_decide_eq_true lt) _
    obtain ⟨v,m,vok⟩ := any_mem wit
    have vsat := zs v m
    cases v <;> try cases vok
    case isOne =>
      obtain ⟨rfl,rfl⟩ := of_decide_eq_true ((Bool.and_eq_true _ _).mp vok).2
      obtain ⟨_,x,y,pos,_⟩ := vsat
      exact step x y pos (Nat.zero_lt_succ _)
    case ltPos =>
      obtain ⟨rfl,rfl⟩ := of_decide_eq_true vok
      obtain ⟨_,_,x,y,lt⟩ := vsat
      change e.armInst.evalPos l = _ at x
      change e.armInst.evalPos u = _ at y
      rw [low] at x; rw [high] at y
      cases x; cases y; exact lt
  obtain ⟨v,m,vok⟩ := any_mem last
  obtain ⟨x,sx⟩ := payload_mem vs (mem_map_of_mem _ m)
  cases v <;> try cases vok
  obtain ⟨rfl,rfl⟩ := of_decide_eq_true ((Bool.and_eq_true _ _).mp vok).2
  cases x <;> cases sx
  rename_i n sn
  obtain ⟨⟨_,x,y,pos,_⟩,lt⟩ := sn
  exact step x y pos (Nat.lt_of_le_of_lt (Nat.zero_le _) lt)

theorem byteRange_inv {c l u r} (get : i.byteRange c l u = some r) :
    i.evalNom .cell c = some r.loc ∧ i.evalPos l = some r.lo ∧ i.evalPos u = some r.hi := by
  unfold Inst.byteRange at get
  obtain ⟨_,x,h1⟩ := option_bind_some get
  obtain ⟨_,y,h2⟩ := option_bind_some h1
  obtain ⟨_,z,h3⟩ := option_bind_some h2
  obtain ⟨_,_,res⟩ := option_bind_some h3
  cases res; exact ⟨x,y,z⟩

private theorem mem_live {t c l u m w} (cap : CapDenote p h log tid frame i (.mem t c l u m) w) :
    ∃ r, i.byteRange c l u = some r ∧ r.live h := by
  cases cap with
  | flat _ ok =>
    cases m with
    | read => cases ok
    | uninit =>
      obtain ⟨r,_,span⟩ := ok
      exact ⟨r,span.1,span.2.2.1⟩
  | copy span _ _ _ | own span _ _ _ => exact ⟨_,span.1,span.2.2.1⟩

theorem owned_sound {c l loc off}
    (sat : EntrySat p h log e pd a)
    (caps : CapListDenote p h log tid frame e.armInst (e.caps a) e.innerWorld)
    (owns : owned a c (some l) = true)
    (cell : e.armInst.evalNom .cell c = some loc) (low : e.armInst.evalPos l = some off) :
    ∃ b, h.getBlock loc = some b ∧ b.alive = true ∧ off < b.size := by
  have usable {u r} (nz : strictRange a l u = true)
      (get : e.armInst.byteRange c l u = some r) (live : r.live h) :
      ∃ b, h.getBlock loc = some b ∧ b.alive = true ∧ off < b.size := by
    obtain ⟨ce,le,ue⟩ := byteRange_inv get
    rw [cell] at ce; rw [low] at le
    have lt := strictRange_sound sat nz (byteRange_inv get).2.1 ue
    obtain ⟨b,hb,alive,_,bound⟩ := live
    rw [Option.some.inj ce,Option.some.inj le]
    exact ⟨b,hb,alive lt,Nat.lt_of_lt_of_le lt bound⟩
  obtain ⟨t,m,ok⟩ := any_mem owns
  obtain ⟨w,cap⟩ := capList_mem caps (mem_map_of_mem (CapTy.mapPool e.ref) m)
  cases t <;> try cases ok
  case base =>
    obtain ⟨eq,start⟩ := (Bool.and_eq_true _ _).mp ok
    cases Nat.beq_eq.mp eq
    cases of_decide_eq_true start
    cases cap with
    | flat _ valid =>
      obtain ⟨r,b,get,hb,live,_,_,pos,zero,_⟩ := valid
      obtain ⟨ce,le,_⟩ := byteRange_inv get
      rw [cell] at ce; rw [low] at le
      rw [Option.some.inj ce,Option.some.inj le,zero]
      exact ⟨b,hb,live,pos⟩
  case mem | atomic =>
    obtain ⟨pair,start⟩ := (Bool.and_eq_true _ _).mp ok
    obtain ⟨eq,nz⟩ := (Bool.and_eq_true _ _).mp pair
    cases Nat.beq_eq.mp eq
    cases of_decide_eq_true start
    first
    | obtain ⟨_,get,live⟩ := mem_live cap
      exact usable nz get live
    | cases cap with
      | flat _ valid =>
        obtain ⟨_,_,get,live,_⟩ := valid
        exact usable nz get live

variable {ww : WordWidth}

theorem block_aligned {l b} (wf : h.wellFormed ww = true) (get : h.getBlock l = some b) :
    b.baseAddr % b.align = 0 ∧ b.loc = l ∧ 0 < b.baseAddr ∧ b.baseAddr + b.size < ww.maxAddr ∧
    (b.isStatic = true → b.alive = true) := by
  obtain ⟨bs,n,st,code⟩ := h
  induction bs with
  | nil => cases get
  | cons x xs ih =>
    let tail := RawHeap.mk xs n st code
    change (decide (x.loc < n) && x.bytes.length == x.size && x.align > 0 &&
      0 < x.baseAddr && x.baseAddr % x.align == 0 && x.baseAddr + x.size < ww.maxAddr &&
      (!x.isStatic || (x.alive && !x.isStack)) &&
      (xs.all fun a => a.loc != x.loc && (!a.alive || !x.alive ||
        a.baseAddr+a.size ≤ x.baseAddr || x.baseAddr+x.size ≤ a.baseAddr)) &&
      tail.wellFormed ww) = true at wf
    change (if x.loc = l then some x else tail.getBlock l) = some b at get
    simp only [Bool.and_eq_true,decide_eq_true_iff] at wf
    split at get
    · cases get
      obtain ⟨⟨⟨⟨⟨⟨_,pos⟩,alg⟩,bound⟩,static⟩,_⟩,_⟩ := wf
      refine ⟨Nat.beq_eq.mp alg,by assumption,pos,bound,?_⟩
      intro st
      rw [st] at static
      exact ((Bool.and_eq_true _ _).mp static).1
    exact ih wf.2 get

theorem block_geometry {l b} (wf : h.wellFormed ww = true) (get : h.getBlock l = some b) :
    b.loc = l ∧ 0 < b.baseAddr ∧ b.baseAddr + b.size < ww.maxAddr ∧
    (b.isStatic = true → b.alive = true) := (block_aligned wf get).2

theorem ptrWord_of_geom {l b off} (wf : h.wellFormed ww = true) (get : h.getBlock l = some b)
    (lt : off < b.size) : ∃ w, h.ptrWord ww l off = some w := by
  obtain ⟨_,pos,bound,_⟩ := block_geometry wf get
  have hi := Nat.lt_trans (Nat.add_lt_add_left lt b.baseAddr) bound
  unfold RawHeap.ptrWord
  rw [get]
  exact ⟨UInt64.ofNat (b.baseAddr+off),by
    dsimp only [Option.bind,Bind.bind]
    rw [decide_eq_true lt,decide_eq_true pos,decide_eq_true hi]; rfl⟩

theorem ptrWord_exists {l b off} (wf : h.wellFormed ww = true) (get : h.getBlock l = some b)
    (_live : b.alive = true) (lt : off < b.size) : ∃ w, h.ptrWord ww l off = some w :=
  ptrWord_of_geom wf get lt

/-- A dynamic pool supplies liveness for a pointer in this payload.
Static blocks and cell-owned pointers need no pool-table premise. -/
def PoolLive (h : RawHeap) (i : Inst) (r : PoolRef) (l : Loc) :=
  ∀ n, i.evalPoolRef r = some (.var n) → ∀ b, h.getBlock l = some b → b.alive = true

private theorem poolWord {l off b r} (wf : h.wellFormed ww = true) (get : h.getBlock l = some b)
    (lt : off < b.size) (live : PoolLive h i r l)
    (owner : match i.evalPoolRef r with
      | some .static => b.isStatic = true
      | some (.var _) => True
      | none => False) :
    ∃ w, h.ptrWord ww l off = some w := by
  apply ptrWord_exists wf get _ lt
  cases hr : i.evalPoolRef r with
  | none => rw [hr] at owner; cases owner
  | some x =>
    cases x with
    | static => rw [hr] at owner; exact (block_geometry wf get).2.2.2 owner
    | var n => exact live n hr b get

private theorem poolRep {copy u s} (ok : poolSlot copy u = some s) : s.rep = .ptr := by
  cases u <;> cases copy <;> cases ok <;> rfl

theorem slotWord_plain {h : RawHeap} {ww : WordWidth} {x : UInt64}
    (lt : x.toNat < ww.maxAddr) : h.slotWord ww (.word false) (.word x) = some x := by
  rw [RawHeap.slotWord, decide_eq_false (Nat.not_le_of_lt lt)]
  rfl

private theorem widen_word {r t v} (w : Widens r t) (ok : ∃ n, h.slotWord ww r v = some n) :
    ∃ n, h.slotWord ww t v = some n := by
  rcases w with rfl | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact ok
  · obtain ⟨_,get⟩ := ok
    cases v <;> try cases get
    have le := RawHeap.slotWord_bound get
    rw [RawHeap.slotWord] at get
    split at get
    · cases get
    cases get
    exact ⟨_,slotWord_plain le⟩
  · obtain ⟨_,get⟩ := ok
    cases v with
    | ptr => exact ⟨_,get⟩
    | _ => cases get

/-- Conditions for an individual value. A nested slot is interpreted
using its earlier row in the representation table. -/
def SlotLive (ww : WordWidth) (known : Reps) (h : RawHeap) (i : Inst) (v : V) (x : RawVal) : Prop :=
  match v,x with
  | .ptr _ (.pool r _) .., .ptr l _ | .closure r .., .ptr l _ => PoolLive h i r l
  | .packSlot k _ _ j _ _, x => ∀ row s, known.get k = some row → row[j]? = some s →
      ∃ w, h.slotWord ww s.rep x = some w
  | _, .word n => n.toNat < ww.maxAddr
  | _, _ => True

private theorem slot_word {known copy v s x past}
    (wf : h.wellFormed p.wordWidth = true) (sat : EntrySat p h log e pd a)
    (caps : CapListDenote p h log tid frame e.armInst (e.caps a) e.innerWorld)
    (ok : slot known copy a v = some s)
    (vs : ValSat p h past e.armInst (v.mapPool e.ref) x)
    (live : SlotLive p.wordWidth known h e.armInst (v.mapPool e.ref) x) :
    ∃ w, h.slotWord p.wordWidth s.rep x = some w := by
  cases v <;> try cases ok
  case bits r =>
    cases r <;> cases ok
    cases x with
    | word n => exact ⟨n,slotWord_plain live⟩
    | _ => cases vs
  case nz =>
    cases x with
    | word w =>
      have nz : w.toNat ≠ 0 := vs.1
      refine ⟨w,?_⟩
      change (if ((true && w.toNat == 0) || w.toNat ≥ p.wordWidth.maxAddr) = true then none else some w) = _
      rw [decide_eq_false (Nat.not_le_of_lt (show w.toNat < p.wordWidth.maxAddr from vs.2)),Bool.or_false,Bool.true_and,ite_eq_right (fun g : (w.toNat == 0) = true => nz (Nat.beq_eq.mp g))]
    | _ => cases vs
  case ptr t o l u =>
    cases o with
    | cell c =>
      rw [slot] at ok
      split at ok
      · rename_i owns
        cases ok
        cases x with
        | ptr loc off =>
          obtain ⟨b,_,_,_,get,cell,low,_⟩ := vs
          have ce : e.armInst.evalNom .cell c = some b.loc := cell
          rw [(block_geometry wf get).1] at ce
          obtain ⟨_,gb,hb,lt⟩ := owned_sound sat caps owns ce low
          exact ptrWord_exists wf gb hb lt
        | _ => cases vs
      cases ok
    | pool r d =>
      cases d with
      | true => cases ok
      | false =>
        rw [slot] at ok
        split at ok
        · rw [poolRep ok]
          cases x with
          | ptr loc off =>
            obtain ⟨_,_,_,_,get,owner,low,high,_,bound,_⟩ := vs
            have lt := strictRange_sound sat (by assumption) low high
            exact poolWord (r := e.ref r) (i := e.armInst) wf get
              (Nat.lt_of_lt_of_le lt bound) live owner
          | _ => cases vs
        cases ok
  case closure r _ _ _ =>
    rw [slot] at ok
    rw [poolRep ok]
    cases x with
    | ptr =>
      obtain ⟨_,get,lt,owner⟩ := vs
      exact poolWord (r := e.ref r) (i := e.armInst) wf get lt live owner
    | _ => cases vs
  case packSlot k ps pv j d o =>
    cases d <;> cases o <;> try cases ok
    rw [slot] at ok
    obtain ⟨row,gr,r1⟩ := option_bind_some ok
    obtain ⟨z,gz,r2⟩ := option_bind_some r1
    have enc := live row z gr gz
    split at r2
    · obtain ⟨_,_,r3⟩ := option_bind_some r2
      obtain ⟨_,_,r4⟩ := option_bind_some r3
      cases r4; exact enc
    cases r2; exact enc
  all_goals
    cases x with
    | word n => exact ⟨n,slotWord_plain live⟩
    | _ => cases vs

theorem payload_at {ts xs} (sat : PayloadSat p h log i ts xs)
    {j : Nat} {x} (get : xs[j]? = some x) :
    match ts[j]? with | none => x = .word 0 | some v => ValSat p h log i v x := by
  induction sat generalizing j with
  | nil => cases get
  | pad _ ih =>
    cases j with
    | zero => cases get; rfl
    | succ j => exact ih (j := j) get
  | cons hd _ ih =>
    cases j with
    | zero => cases get; exact hd
    | succ j => exact ih (j := j) get

theorem slotBytes_of_words {rs : List SlotRep} {xs : List RawVal}
    (len : rs.length = xs.length)
    (ok : ∀ (j : Nat) r x, rs[j]? = some r → xs[j]? = some x → ∃ w, h.slotWord ww r x = some w) :
    ∃ bs, h.slotBytes ww rs xs = some bs := by
  induction rs generalizing xs with
  | nil => cases xs <;> cases len; exact ⟨[],rfl⟩
  | cons r rs ih =>
    cases xs with
    | nil => cases len
    | cons x xs =>
      obtain ⟨w,hw⟩ := ok 0 r x rfl rfl
      obtain ⟨bs,hb⟩ := ih (Nat.succ.inj len) (fun j => ok (j+1))
      exact ⟨encodeWidth ww.intWidth w ++ bs,by rw [RawHeap.slotBytes,hw,hb]; rfl⟩

theorem StorageSpec.slotWords {known rs} (spec : StorageSpec pd known rs)
    (wf : h.wellFormed p.wordWidth = true) (sat : EntrySat p h log e pd a)
    (caps : CapListDenote p h log tid frame e.armInst (e.caps a) e.innerWorld)
    (live : ∀ (j : Nat) v x, a.valTypes[j]? = some v → e.slotVals[j]? = some x →
      SlotLive p.wordWidth known h e.armInst (v.mapPool e.ref) x)
    (j : Nat) (r x) (gr : rs[j]? = some r) (gx : e.slotVals[j]? = some x) :
    ∃ w, h.slotWord p.wordWidth r x = some w := by
  have arm := sat.arm
  rw [listGet_eq] at arm
  have fit := spec.fits _ (List.mem_of_getElem? arm) j r gr
  obtain ⟨_,_,vs,_⟩ := sat.payload
  have vx := payload_at vs gx
  unfold SlotFits at fit
  rw [List.getElem?_map] at vx
  cases gv : a.valTypes[j]? <;> rw [gv] at fit vx
  · have eq : x = .word 0 := vx
    subst x
    rcases (show Zeroable r from fit) with rfl | rfl <;> cases hz : p.wordWidth <;> exact ⟨0,rfl⟩
  obtain ⟨s,run,wd⟩ := fit
  exact widen_word wd (slot_word wf sat caps run vx (live _ _ _ gv gx))

theorem StorageSpec.slotBytes {known rs} (spec : StorageSpec pd known rs)
    (wf : h.wellFormed p.wordWidth = true) (sat : EntrySat p h log e pd a)
    (caps : CapListDenote p h log tid frame e.armInst (e.caps a) e.innerWorld)
    (live : ∀ (j : Nat) v x, a.valTypes[j]? = some v → e.slotVals[j]? = some x →
      SlotLive p.wordWidth known h e.armInst (v.mapPool e.ref) x) :
    ∃ bs, h.slotBytes p.wordWidth rs e.slotVals = some bs :=
  slotBytes_of_words (spec.count.trans sat.count.symm) (spec.slotWords wf sat caps live)
end

/-! ## Nested representations

The declaration fold only consults previously built rows. Its induction
hypothesis supplies the interpretation of a nested slot, including niches. -/
namespace Storage

variable {p : Prog} {h : RawHeap} {log : PackLog} {tid frame : Nat}

def Dynamic (ww : WordWidth) (h : RawHeap) (i : Inst) : V → RawVal → Prop
  | .ptr _ (.pool r _) .., .ptr l _ | .closure r .., .ptr l _ => PoolLive h i r l
  | _, .word n => n.toNat < ww.maxAddr
  | _, _ => True

/-- Only packages reached from this payload must remain interpretable.
The predicate is indexed by the entry, so unrelated historical packages
need no liveness obligations. -/
structure Live (p : Prog) (h : RawHeap) (log : PackLog) (tid frame : Nat)
    (reachable : PackEntry → Prop) : Prop where
  heap : h.wellFormed p.wordWidth = true
  payload : ∀ e, reachable e → ∃ pd a, EntrySat p h log e pd a ∧
    CapListDenote p h log tid frame e.armInst (e.caps a) e.innerWorld ∧
    ∀ (i : Nat) v x, a.valTypes[i]? = some v → e.slotVals[i]? = some x →
      Dynamic p.wordWidth h e.armInst (v.mapPool e.ref) x ∧
      ∀ k ps pv j d o, v.mapPool e.ref = .packSlot k ps pv j d o →
        ∀ sub, LogRef log e.armInst k ps pv sub → reachable sub

def Encodes (ww : WordWidth) (h : RawHeap) (reachable : PackEntry → Prop) (rows : Reps) :=
  ∀ e : PackEntry, reachable e → ∀ row, rows.get e.pid = some row →
    ∀ (i : Nat) s x, row[i]? = some s → e.slotVals[i]? = some x →
      ∃ w, h.slotWord ww s.rep x = some w

private theorem slotLive_of_nested {v x} {e : PackEntry} {reachable : PackEntry → Prop} {rows}
    (vsat : ValSat p h log e.armInst v x)
    (dyn : Dynamic p.wordWidth h e.armInst v x)
    (nested : ∀ k ps pv j d o, v = .packSlot k ps pv j d o →
      ∀ sub, LogRef log e.armInst k ps pv sub → reachable sub)
    (enc : Encodes p.wordWidth h reachable rows) : SlotLive p.wordWidth rows h e.armInst v x := by
  cases v <;> first | exact dyn | skip
  case packSlot k ps pv j d o =>
    obtain ⟨sub,ref,get⟩ := vsat
    have reach := nested k ps pv j d o rfl sub ref
    intro row s hr hs
    rw [listGet_eq] at get
    obtain ⟨_,_,_,pid,_⟩ := ref
    rw [← pid] at hr
    exact enc sub reach row hr j s x hs get
  case ptr _ o _ _ => cases o <;> cases x <;> exact dyn
  all_goals cases x <;> first | exact dyn | trivial

private theorem add_row {reachable rows k pd slots} (live : Live p h log tid frame reachable)
    (old : Encodes p.wordWidth h reachable rows) (get : p.packs.lookup? k = some pd)
    (run : storage pd rows = some slots) :
    Encodes p.wordWidth h reachable (rows.put k slots.toArray) := by
  intro e reach row hr
  by_cases same : e.pid = k
  · rw [same,Table.get_put_same] at hr
    cases hr
    obtain ⟨decl,arm,sat,caps,conditions⟩ := live.payload e reach
    have declEq := sat.decl
    rw [same,get] at declEq
    cases declEq
    have inputs : ∀ (i : Nat) v x, arm.valTypes[i]? = some v → e.slotVals[i]? = some x →
        SlotLive p.wordWidth rows h e.armInst (v.mapPool e.ref) x := by
      intro i v x gv gx
      obtain ⟨dyn,nested⟩ := conditions i v x gv gx
      obtain ⟨past,ext,vs,_⟩ := sat.payload
      have value := payload_at vs gx
      rw [List.getElem?_map,gv,Option.map_some] at value
      apply slotLive_of_nested (log := past) (p := p) (e := e) value dyn _ old
      intro k ps pv j d o t sub ref
      exact nested k ps pv j d o t sub (ref.mono_log ext)
    intro i s x gs gx
    rw [List.getElem?_toArray] at gs
    exact (storage_sound run).slotWords live.heap sat caps inputs i s.rep x
      (by rw [List.getElem?_map,gs]; rfl) gx
  rw [Table.get_put_ne _ _ same] at hr
  exact old e reach row hr

private theorem rows_induction {ds : Table PackDecl} (lookup : ∀ k, ds.get k = p.packs.lookup? k)
    (P : Reps → Prop) (nil : P .nil)
    (step : ∀ rows k pd slots, P rows → p.packs.lookup? k = some pd →
      storage pd rows = some slots → P (rows.put k slots.toArray)) (ids : List Nat) :
    P (representations ds ids) := by
  unfold representations
  generalize eq : (Table.nil : Reps) = init at nil ⊢
  clear eq
  induction ids generalizing init with
  | nil => exact nil
  | cons k ks ih =>
    rw [List.foldl_cons]
    apply ih
    split
    · rename_i slots run
      obtain ⟨pd,get,ok⟩ := option_bind_some run
      exact step _ _ _ _ nil ((lookup k).symm.trans get) ok
    exact nil

theorem indexed_rows {env} (idx : index p = some env)
    (P : Reps → Prop) (nil : P .nil)
    (step : ∀ rows k pd slots, P rows → p.packs.lookup? k = some pd →
      storage pd rows = some slots → P (rows.put k slots.toArray)) : P env.reps := by
  have lookup := index_packs idx
  unfold index at idx
  obtain ⟨_,_,s⟩ := option_bind_some idx
  obtain ⟨_,_,s1⟩ := option_bind_some s
  obtain ⟨_,_,s2⟩ := option_bind_some s1
  obtain ⟨_,_,s3⟩ := option_bind_some s2
  obtain ⟨_,_,s4⟩ := option_bind_some s3
  obtain ⟨_,_,s5⟩ := option_bind_some s4
  obtain ⟨_,_,s6⟩ := option_bind_some s5
  cases s6
  exact rows_induction lookup P nil step _

theorem row_spec {env k pd row} (idx : index p = some env)
    (decl : p.packs.lookup? k = some pd) (get : env.reps.get k = some row) :
    ∃ known, StorageSpec pd known (row.toList.map Slot.rep) := by
  apply indexed_rows idx (fun rows => rows.get k = some row →
    ∃ known, StorageSpec pd known (row.toList.map Slot.rep)) _ _ get
  · intro g; unfold Table.get at g; rw [Table.read_nil] at g; cases g
  intro rows j d slots ih hd run hr
  by_cases eq : k = j
  · subst j
    rw [Table.get_put_same] at hr
    rw [decl] at hd
    cases hr; cases hd
    rw [List.toList_toArray]
    exact ⟨rows,storage_sound run⟩
  rw [Table.get_put_ne _ _ eq] at hr
  exact ih hr

theorem Live.slotBytes {env reachable row e} (live : Live p h log tid frame reachable)
    (idx : index p = some env) (reach : reachable e) (get : env.reps.get e.pid = some row) :
    ∃ bytes, h.slotBytes p.wordWidth (row.toList.map Slot.rep) e.slotVals = some bytes := by
  have enc := indexed_rows idx (Encodes p.wordWidth h reachable)
    (by intro en _ _ g; unfold Table.get at g; rw [Table.read_nil] at g; cases g)
    (fun _ _ _ _ => add_row live)
  obtain ⟨_,_,sat,_⟩ := live.payload e reach
  obtain ⟨_,spec⟩ := row_spec idx sat.decl get
  apply slotBytes_of_words (spec.count.trans sat.count.symm)
  intro j r x gr gx
  rw [List.getElem?_map,Array.getElem?_toList] at gr
  cases g : row[j]? <;> rw [g] at gr <;> cases gr
  exact enc e reach row get _ _ _ g gx

end Storage

/-! ## Read-only projection -/
namespace Ro

def pools (a : PackArm) (r : PoolRef) (ps : List PoolRef) : PackPool → Option PoolRef
  | .static => some .static
  | .param i => listGet ps i
  | .local u =>
    if a.existsQuant.pools.contains u &&
       a.hiddenCaps.any (fun | .poolCap (.local v) _ _ => v == u | _ => false)
    then some r else none

private theorem contained {xs : List Nat} {n} (h : xs.contains n = true) : n ∈ xs := by
  induction xs with
  | nil => cases h
  | cons x xs ih =>
    unfold List.contains at h
    rw [List.elem_cons] at h
    split at h
    · rename_i e; cases Nat.beq_eq.mp e; exact .head _
    exact .tail _ (ih h)

theorem local_pool {a r ps u t} (ok : pools a r ps (.local u) = some t) :
    t = r ∧ u ∈ a.existsQuant.pools ∧ ∃ q m, CapTy.poolCap (.local u) q m ∈ a.hiddenCaps := by
  rw [pools] at ok
  split at ok
  · rename_i h
    cases ok
    obtain ⟨mem,hit⟩ := (Bool.and_eq_true _ _).mp h
    obtain ⟨c,m,hc⟩ := any_mem hit
    cases c <;> try cases hc
    rename_i p _ _
    cases p <;> try cases hc
    cases Nat.beq_eq.mp hc
    exact ⟨rfl,contained mem,_,_,m⟩
  cases ok

def initHi (a : PackArm) (ty : ElemTy PackPool) (c : CellVar) (l h : PosExpr) : Option PosExpr :=
  if a.hiddenCaps.any (fun
      | .mem u d a0 b0 (.read _) => decide (u = ty ∧ d = c ∧ a0 = l ∧ b0 = h)
      | _ => false)
  then some h
  else a.hiddenCaps.findSome? fun
    | .mem u d a0 b0 (.read _) =>
      if decide (u = ty ∧ d = c ∧ a0 = l) &&
         a.valTypes.any (fun | .len _ x y => decide (x = l ∧ y = b0) | _ => false)
      then some b0 else none
    | _ => none

private theorem found {α β} {xs : List α} {f : α → Option β} {y}
    (h : xs.findSome? f = some y) : ∃ x ∈ xs, f x = some y := by
  induction xs with
  | nil => cases h
  | cons x xs ih =>
    rw [List.findSome?_cons] at h
    cases hx : f x <;> rw [hx] at h
    · obtain ⟨v,m,e⟩ := ih h
      exact ⟨v,.tail _ m,e⟩
    cases h; exact ⟨x,.head _,hx⟩

theorem initHi_sound {a t c l h u} (ok : initHi a t c l h = some u) :
    (∃ q, CapTy.mem t c l u (.read q) ∈ a.hiddenCaps) ∧
    (u = h ∨ ∃ n, ValTy.len n l u ∈ a.valTypes) := by
  unfold initHi at ok
  split at ok
  · rename_i hit
    cases ok
    obtain ⟨v,m,hv⟩ := any_mem hit
    cases v <;> try cases hv
    rename_i mode
    cases mode <;> try cases hv
    obtain ⟨rfl,rfl,rfl,rfl⟩ := of_decide_eq_true hv
    exact ⟨⟨_,m⟩,.inl rfl⟩
  obtain ⟨v,m,hv⟩ := found ok
  cases v <;> try cases hv
  rename_i mode
  cases mode <;> try cases hv
  dsimp only at hv
  split at hv
  · rename_i test
    cases hv
    obtain ⟨eq,has⟩ := (Bool.and_eq_true _ _).mp test
    obtain ⟨rfl,rfl,rfl⟩ := of_decide_eq_true eq
    obtain ⟨v,mv,vok⟩ := any_mem has
    cases v <;> try cases vok
    obtain ⟨rfl,rfl⟩ := of_decide_eq_true vok
    exact ⟨⟨_,m⟩,.inr ⟨_,mv⟩⟩
  cases hv

def ren (a : PackArm) (q : NomQuant) : CallSubst :=
  { packs := a.existsQuant.packs.zip q.packs
    pos := a.existsQuant.pos.zip (q.pos.map PosExpr.var) }

def owner (a : PackArm) (r : PoolRef) (ps : List PoolRef) (pd : PackDecl)
    (k : PackId) (us : List PackPool) (v : PackVar) : PackOwner PackPool → Option (PackOwner PoolRef)
  | .ro u => do let t ← pools a r ps u; guard (t != .static); some (.ro t)
  | .own =>
    if pd.isCopy then some .own
    else if a.existsQuant.packs.contains v &&
        a.hiddenCaps.any (fun
          | .packCap j qs w => decide (j = k ∧ qs = us ∧ w = v)
          | _ => false)
    then some (.ro r) else none

theorem linear_owner {a r ps pd k us v o}
    (run : owner a r ps pd k us v .own = some o) (lin : pd.isCopy = false) :
    o = .ro r ∧ v ∈ a.existsQuant.packs ∧ CapTy.packCap k us v ∈ a.hiddenCaps := by
  rw [owner,lin] at run
  simp only [Bool.false_eq_true,↓reduceIte] at run
  split at run
  · rename_i g
    cases run
    obtain ⟨mv,hit⟩ := (Bool.and_eq_true _ _).mp g
    obtain ⟨c,m,hc⟩ := any_mem hit
    cases c <;> try cases hc
    obtain ⟨rfl,rfl,rfl⟩ := of_decide_eq_true hc
    exact ⟨rfl,contained mv,m⟩
  cases run

def exact (ps : List PoolRef) : PackPool → Option PoolRef
  | .static => some .static
  | .param j => listGet ps j
  | .local _ => none

theorem exact_to_pools {a r ps u t} (ok : exact ps u = some t) : pools a r ps u = some t := by
  cases u with
  | static => exact ok
  | param _ => exact ok
  | «local» _ => cases ok

def value (p : Env) (r : PoolRef) (ps : List PoolRef) (a : PackArm)
    (q : NomQuant) (ds : List Bool) (x : ValTy PackPool × Nat) : Option V := do
  let (v,i) := x
  let σ := ren a q
  let dep := (listGet ds i).getD false
  let exactP := exact ps
  let mapP := pools a r ps
  match v with
  | .bits b => return .bits b
  | .nz => return .nz
  | .fnPtr sid => return .fnPtr sid
  | .mmioPtr w => return .mmioPtr w
  | .closure u sid idx extras =>
    guard (!dep)
    let t ← exactP u
    let es ← extras.mapM fun (u,j) => do return (← exactP u,j)
    return .closure t sid idx es
  | .ptr ty (.cell c) l h =>
    guard (a.existsQuant.cells.contains c)
    let hi ← initHi a ty c l h
    let t ← elemMapPoolM exactP ty
    return .ptr t (.pool r dep) (l.substPos σ.pos) (hi.substPos σ.pos)
  | .ptr ty (.pool u d) l h =>
    let t ← elemMapPoolM exactP ty
    let u' ← mapP u
    return .ptr t (.pool u' (d || dep)) (l.substPos σ.pos) (h.substPos σ.pos)
  | .len s l h => return .len s (l.substPos σ.pos) (h.substPos σ.pos)
  | .idx s l h => return .idx s (l.substPos σ.pos) (h.substPos σ.pos)
  | .cut s l h => return .cut s (l.substPos σ.pos) (h.substPos σ.pos)
  | .packTag k us pv o =>
    guard (!dep)
    let pd ← p.packIndex.get k
    let ts ← us.mapM exactP
    let dst ← match o with
      | .ro u => do let t ← mapP u; guard (t != .static); some (.ro t)
      | .own =>
        if pd.isCopy then some PackOwner.own
        else if a.existsQuant.packs.contains pv &&
            a.hiddenCaps.any (fun
              | .packCap j qs w => decide (j = k ∧ qs = us ∧ w = pv)
              | _ => false)
        then some (PackOwner.ro r) else none
    return .packTag k ts (σ.substPack pv) dst
  | .packSlot k us pv j d o =>
    let pd ← p.packIndex.get k
    let ts ← us.mapM exactP
    let dst ← match o with
      | .ro u => do let t ← mapP u; guard (t != .static); some (.ro t)
      | .own =>
        if pd.isCopy then some PackOwner.own
        else if a.existsQuant.packs.contains pv &&
            a.hiddenCaps.any (fun
              | .packCap j qs w => decide (j = k ∧ qs = us ∧ w = pv)
              | _ => false)
        then some (PackOwner.ro r) else none
    return .packSlot k ts (σ.substPack pv) j (d || dep) dst
  | _ => none

def witness (a : PackArm) (q : NomQuant) (v : ValTy PackPool) (acc : List V) : Option (List V) :=
  let σ := ren a q
  match v with
  | .align c _ _ => if a.existsQuant.cells.contains c then some acc else none
  | .isOne s l h => some (.isOne s (l.substPos σ.pos) (h.substPos σ.pos) :: acc)
  | .eqPos l h => some (.eqPos (l.substPos σ.pos) (h.substPos σ.pos) :: acc)
  | .ltPos l h => some (.ltPos (l.substPos σ.pos) (h.substPos σ.pos) :: acc)
  | _ => none

structure Projection (p : Env) (r : PoolRef) (ps : List PoolRef) (a : PackArm)
    (q : NomQuant) (ds : List Bool) (vs zs : List V) (cs : List C) : Prop where
  dynamic : r ≠ .static
  erased : q.cells = [] ∧ q.pools = [] ∧ q.handles = []
  packs : q.packs.length = a.existsQuant.packs.length
  positions : q.pos.length = a.existsQuant.pos.length
  values : a.valTypes.zipIdx.mapM (value p r ps a q ds) = some vs
  witnesses : a.zeroValWits.foldrM (witness a q) [] = some zs
  caps : cs = []

end Ro

theorem roArmTypes_sound {p r ps a q ds vs zs cs}
    (ok : roArmTypes p r ps a q ds = some (vs,zs,cs)) :
    Ro.Projection p r ps a q ds vs zs cs := by
  unfold roArmTypes at ok
  obtain ⟨_,g,s1⟩ := option_bind_some ok
  obtain ⟨_,m,s2⟩ := option_bind_some s1
  obtain ⟨_,z,s3⟩ := option_bind_some s2
  cases s3
  have valid := guarded g
  simp only [Bool.and_eq_true] at valid
  obtain ⟨⟨⟨⟨⟨dyn,c⟩,pools⟩,h⟩,pk⟩,pos⟩ := valid
  refine ⟨?_,⟨?_,?_,?_⟩,Nat.beq_eq.mp pk,Nat.beq_eq.mp pos,m,z,rfl⟩
  · intro eq; subst r; cases dyn
  · cases e : q.cells <;> rw [e] at c <;> cases c
  · cases e : q.pools <;> rw [e] at pools <;> cases pools
  · cases e : q.handles <;> rw [e] at h <;> cases h

namespace Ro
variable {p : Env} {r : PoolRef} {ps : List PoolRef} {a : PackArm} {q : NomQuant}
  {ds : List Bool} {vs zs : List V} {cs : List C} {i : Nat} {w : V}

theorem Projection.atIndex (pr : Projection p r ps a q ds vs zs cs) {v}
    (get : a.valTypes[i]? = some v) : ∃ t, vs[i]? = some t ∧ value p r ps a q ds (v,i) = some t :=
  (mapM_inv pr.values).2 _ _ (zipped get)

theorem cell_ptr {t c l h} (ok : value p r ps a q ds (.ptr t (.cell c) l h,i) = some w) :
    c ∈ a.existsQuant.cells ∧ ∃ u ty m, CapTy.mem t c l u (.read m) ∈ a.hiddenCaps ∧
      (u = h ∨ ∃ n, ValTy.len n l u ∈ a.valTypes) ∧ elemMapPoolM (exact ps) t = some ty ∧
      w = .ptr ty (.pool r ((listGet ds i).getD false))
        (l.substPos (ren a q).pos) (u.substPos (ren a q).pos) := by
  dsimp only [value] at ok
  obtain ⟨_,g,s⟩ := option_bind_some ok
  obtain ⟨u,hi,s'⟩ := option_bind_some s
  obtain ⟨ty,elem,result⟩ := option_bind_some s'
  cases result
  obtain ⟨⟨m,mem⟩,bound⟩ := initHi_sound hi
  exact ⟨contained (guarded g),u,ty,m,mem,bound,elem,rfl⟩

theorem pool_ptr {t pool d l h}
    (ok : value p r ps a q ds (.ptr t (.pool pool d) l h,i) = some w) :
    ∃ ty u, elemMapPoolM (exact ps) t = some ty ∧ pools a r ps pool = some u ∧
      w = .ptr ty (.pool u (d || (listGet ds i).getD false))
        (l.substPos (ren a q).pos) (h.substPos (ren a q).pos) := by
  dsimp only [value] at ok
  obtain ⟨ty,elem,s⟩ := option_bind_some ok
  obtain ⟨u,get,result⟩ := option_bind_some s
  cases result
  exact ⟨ty,u,elem,get,rfl⟩

theorem pack_slot {k us pv j d o}
    (ok : value p r ps a q ds (.packSlot k us pv j d o,i) = some w) :
    ∃ pd ts dst, p.packIndex.get k = some pd ∧ us.mapM (exact ps) = some ts ∧
      owner a r ps pd k us pv o = some dst ∧
      w = .packSlot k ts ((ren a q).substPack pv) j (d || (listGet ds i).getD false) dst := by
  dsimp only [value] at ok
  obtain ⟨pd,get,s⟩ := option_bind_some ok
  obtain ⟨ts,ms,s'⟩ := option_bind_some s
  suffices ∃ dst, owner a r ps pd k us pv o = some dst ∧
      w = .packSlot k ts ((ren a q).substPack pv) j (d || (listGet ds i).getD false) dst by
    obtain ⟨dst,h⟩ := this; exact ⟨pd,ts,dst,get,ms,h⟩
  cases o with
  | ro u =>
    obtain ⟨u',gu,s2⟩ := option_bind_some s'
    obtain ⟨_,g,s3⟩ := option_bind_some s2
    cases s3
    exact ⟨.ro u',by rw [owner,gu]; dsimp only [Option.bind,Bind.bind]; rw [g],rfl⟩
  | own =>
    dsimp only at s'
    split at s' <;> rename_i b
    · cases s'; exact ⟨_,by rw [owner,ite_eq_left b],rfl⟩
    split at s'
    · rename_i h; cases s'; exact ⟨_,by rw [owner,ite_eq_right b,ite_eq_left h],rfl⟩
    cases s'

theorem pack_tag {k us pv o}
    (ok : value p r ps a q ds (.packTag k us pv o,i) = some w) :
    ∃ pd ts dst, p.packIndex.get k = some pd ∧ us.mapM (exact ps) = some ts ∧
      owner a r ps pd k us pv o = some dst ∧
      w = .packTag k ts ((ren a q).substPack pv) dst := by
  dsimp only [value] at ok
  obtain ⟨_,_,ok⟩ := option_bind_some ok
  obtain ⟨pd,get,s⟩ := option_bind_some ok
  obtain ⟨ts,ms,s'⟩ := option_bind_some s
  suffices ∃ dst, owner a r ps pd k us pv o = some dst ∧
      w = .packTag k ts ((ren a q).substPack pv) dst by
    obtain ⟨dst,h⟩ := this; exact ⟨pd,ts,dst,get,ms,h⟩
  cases o with
  | ro u =>
    obtain ⟨u',gu,s2⟩ := option_bind_some s'
    obtain ⟨_,g,s3⟩ := option_bind_some s2
    cases s3
    exact ⟨.ro u',by rw [owner,gu]; dsimp only [Option.bind,Bind.bind]; rw [g],rfl⟩
  | own =>
    dsimp only at s'
    split at s' <;> rename_i b
    · cases s'; exact ⟨_,by rw [owner,ite_eq_left b],rfl⟩
    split at s'
    · rename_i h; cases s'; exact ⟨_,by rw [owner,ite_eq_right b,ite_eq_left h],rfl⟩
    cases s'

private theorem all_of_mem {α} {xs : List α} {f : α → Bool}
    (ok : ∀ x ∈ xs, f x = true) : xs.all f = true := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    exact (Bool.and_eq_true _ _).mpr ⟨ok _ (.head _),ih (fun _ m => ok _ (.tail _ m))⟩

private theorem mapM_mem {α β : Type} {xs : List α} {ys : List β} {f : α → Option β} {y}
    (run : xs.mapM f = some ys) (mem : y ∈ ys) : ∃ x ∈ xs, f x = some y := by
  induction xs generalizing ys with
  | nil => cases run; cases mem
  | cons x xs ih =>
    rw [mapM_cons] at run
    obtain ⟨b,g,s⟩ := option_bind_some run
    obtain ⟨bs,m,res⟩ := option_bind_some s
    cases res
    rcases List.mem_cons.mp mem with rfl | t
    · exact ⟨_,.head _,g⟩
    obtain ⟨u,mu,gu⟩ := ih m t
    exact ⟨_,.tail _ mu,gu⟩

/-- Scope conditions at an opening. The source checks only the arm's
binders. The destination contains the renamed variables and outer pools. -/
structure ScopeOK (a : PackArm) (r : PoolRef) (ps : List PoolRef) (q : NomQuant)
    (src dst : NomScope) : Prop where
  pool : dst.closedPoolRef r = true
  dynamic : r ≠ .static
  params : ps.all dst.closedPoolRef = true
  pack : ∀ v, src.memNom .pack v = true → dst.memNom .pack ((ren a q).substPack v) = true
  pos : ∀ x, src.closedPosExpr x = true → dst.closedPosExpr (x.substPos (ren a q).pos) = true

variable {src dst : NomScope} (sc : ScopeOK a r ps q src dst)
include sc

private theorem closedPool {u t} (ok : pools a r ps u = some t) : dst.closedPoolRef t = true := by
  cases u with
  | static => cases ok; rfl
  | param j =>
    rw [pools,listGet_eq] at ok
    exact all_mem sc.params _ (List.mem_of_getElem? ok)
  | «local» => rw [(local_pool ok).1]; exact sc.pool

private theorem closedPools {us ts} (ok : List.mapM (pools a r ps) us = some ts) :
    ts.all dst.closedPoolRef = true := by
  apply all_of_mem
  intro t m
  obtain ⟨_,_,g⟩ := mapM_mem ok m
  exact closedPool sc g

private theorem closedExact {u t} (ok : exact ps u = some t) : dst.closedPoolRef t = true :=
  closedPool sc (exact_to_pools ok)

private theorem closedExactList {us ts} (ok : List.mapM (exact ps) us = some ts) :
    ts.all dst.closedPoolRef = true := by
  apply all_of_mem
  intro t m
  obtain ⟨_,_,g⟩ := mapM_mem ok m
  exact closedExact sc g

private theorem elem {t ty} {n : Nat}
    (ok : elemMapPoolM (exact ps) t = some ty)
    (valid : validElem p (t.mapPool (armRef n)) = true) :
    ty.closedIn dst = true ∧ validElem p ty = true := by
  cases t with
  | bits => cases ok; exact ⟨rfl,valid⟩
  | data | pack =>
    rw [elemMapPoolM] at ok
    obtain ⟨ts,g,res⟩ := option_bind_some ok
    cases res
    refine ⟨closedExactList sc g,?_⟩
    dsimp only [ElemTy.mapPool,validElem] at valid ⊢
    rw [(mapM_inv g).1]
    rw [List.length_map] at valid
    exact valid

private theorem extras {us : List (PackPool × Nat)} {ts}
    (ok : List.mapM (fun (u,j) => do return (← exact ps u,j)) us = some ts) :
    ts.all (fun e => dst.closedPoolRef e.1) = true ∧
    ts.map Prod.snd = us.map Prod.snd := by
  induction us generalizing ts with
  | nil => cases ok; exact ⟨rfl,rfl⟩
  | cons x xs ih =>
    obtain ⟨u,j⟩ := x
    rw [mapM_cons] at ok
    obtain ⟨_,g,s⟩ := option_bind_some ok
    obtain ⟨_,gu,eq⟩ := option_bind_some g
    cases eq
    obtain ⟨_,m,res⟩ := option_bind_some s
    cases res
    exact ⟨(Bool.and_eq_true _ _).mpr ⟨closedExact sc gu,(ih m).1⟩,congrArg (j :: ·) (ih m).2⟩

private theorem owner_valid {pd k us v o o'} {n : Nat}
    (ok : owner a r ps pd k us v o = some o')
    (valid : (decide (o.mapPool (armRef n) = .own) ||
      (!pd.isCopy && !decide (o.mapPool (armRef n) = .ro .static))) = true) :
    o'.closedIn dst = true ∧
      (decide (o' = .own) || (!pd.isCopy && !decide (o' = .ro .static))) = true := by
  cases o with
  | own =>
    cases h : pd.isCopy with
    | true => rw [owner,h] at ok; cases ok; exact ⟨rfl,rfl⟩
    | false =>
      rw [(linear_owner ok h).1]
      refine ⟨sc.pool,?_⟩
      cases r with
      | static => exact False.elim (sc.dynamic rfl)
      | var => rfl
  | ro u =>
    rw [owner] at ok
    obtain ⟨t,g,s⟩ := option_bind_some ok
    obtain ⟨_,nz,res⟩ := option_bind_some s
    cases res
    refine ⟨closedPool sc g,?_⟩
    cases t with
    | static => cases guarded nz
    | var =>
      cases h : pd.isCopy <;> rw [h] at valid
      · rfl
      cases valid

private theorem ptr_valid {n t ty o u l h z d}
    (valid : validV p src ((ValTy.ptr t o l h).mapPool (armRef n)) = true)
    (elemOk : elemMapPoolM (exact ps) t = some ty)
    (poolOk : dst.closedPoolRef u = true) (endOk : src.closedPosExpr z = true) :
    validV p dst (.ptr ty (.pool u d) (l.substPos (ren a q).pos) (z.substPos (ren a q).pos)) = true := by
  obtain ⟨cl,el⟩ := (Bool.and_eq_true _ _).mp valid
  have left := ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp cl).2).1
  obtain ⟨ct,vt⟩ := elem sc elemOk (p := p) (n := n) el
  exact (Bool.and_eq_true _ _).mpr ⟨(Bool.and_eq_true _ _).mpr
    ⟨(Bool.and_eq_true _ _).mpr ⟨ct,poolOk⟩,
      (Bool.and_eq_true _ _).mpr ⟨sc.pos l left,sc.pos z endOk⟩⟩,vt⟩

theorem value_valid {n v}
    (types : ∀ t ∈ a.valTypes, validV p src (t.mapPool (armRef n)) = true)
    (mem : v ∈ a.valTypes) (ok : value p r ps a q ds (v,i) = some w) :
    validV p dst w = true := by
  have valid := types v mem
  cases v with
  | ptr t o l h =>
    have right := ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp
      ((Bool.and_eq_true _ _).mp valid).1).2).2
    cases o with
    | cell =>
      obtain ⟨_,u,ty,_,_,bound,run,rfl⟩ := cell_ptr ok
      apply ptr_valid sc valid run sc.pool
      rcases bound with rfl | ⟨s,m⟩
      · exact right
      exact ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp (types _ m)).1).2
    | pool =>
      obtain ⟨ty,u,run,g,rfl⟩ := pool_ptr ok
      exact ptr_valid sc valid run (closedPool sc g) right
  | closure u sid idx es =>
    dsimp only [value] at ok
    obtain ⟨_,_,ok⟩ := option_bind_some ok
    obtain ⟨t,g,s⟩ := option_bind_some ok
    obtain ⟨ts,m,res⟩ := option_bind_some s
    cases res
    obtain ⟨closed,eq⟩ := extras sc m
    refine (Bool.and_eq_true _ _).mpr ⟨(Bool.and_eq_true _ _).mpr
      ⟨closedExact sc g,closed⟩,?_⟩
    have old := ((Bool.and_eq_true _ _).mp valid).2
    change (p.sigIndex.get sid).any (fun sig => closureIndices sig (idx :: ts.map Prod.snd)) = true
    rw [eq]
    change (p.sigIndex.get sid).any (fun sig => closureIndices sig (idx ::
      (es.map fun e => (armRef n e.1,e.2)).map Prod.snd)) = true at old
    rw [List.map_map] at old
    exact old
  | packTag k us pv o =>
    obtain ⟨pd,ts,dst',get,m,own,rfl⟩ := pack_tag ok
    obtain ⟨cl,check⟩ := (Bool.and_eq_true _ _).mp valid
    have pv' := sc.pack pv ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp cl).1).1
    change (p.packIndex.get k).any (fun pd =>
      pd.poolArity == (us.map (armRef n)).length && decide (pd.disc = .tag) &&
      (decide (o.mapPool (armRef n) = .own) || (!pd.isCopy &&
        !decide (o.mapPool (armRef n) = .ro .static)))) = true at check
    rw [get] at check
    obtain ⟨fields,old⟩ := (Bool.and_eq_true _ _).mp check
    obtain ⟨co,vo⟩ := owner_valid sc (n := n) own old
    refine (Bool.and_eq_true _ _).mpr ⟨(Bool.and_eq_true _ _).mpr
      ⟨(Bool.and_eq_true _ _).mpr ⟨pv',closedExactList sc m⟩,co⟩,?_⟩
    dsimp only
    rw [get]
    apply (Bool.and_eq_true _ _).mpr
    rw [(mapM_inv m).1]
    rw [List.length_map] at fields
    exact ⟨fields,vo⟩
  | packSlot k us pv j d o =>
    obtain ⟨pd,ts,dst',get,m,own,rfl⟩ := pack_slot ok
    obtain ⟨cl,check⟩ := (Bool.and_eq_true _ _).mp valid
    have pv' := sc.pack pv ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp cl).1).1
    change (p.packIndex.get k).any (fun pd =>
      pd.poolArity == (us.map (armRef n)).length && decide (j < pd.slotCount) &&
      (decide (o.mapPool (armRef n) = .own) || (!pd.isCopy &&
        !decide (o.mapPool (armRef n) = .ro .static)))) = true at check
    rw [get] at check
    obtain ⟨fields,old⟩ := (Bool.and_eq_true _ _).mp check
    obtain ⟨co,vo⟩ := owner_valid sc (n := n) own old
    refine (Bool.and_eq_true _ _).mpr ⟨(Bool.and_eq_true _ _).mpr
      ⟨(Bool.and_eq_true _ _).mpr ⟨pv',closedExactList sc m⟩,co⟩,?_⟩
    dsimp only
    rw [get]
    apply (Bool.and_eq_true _ _).mpr
    rw [(mapM_inv m).1]
    rw [List.length_map] at fields
    exact ⟨fields,vo⟩
  | len _ l h | idx _ l h | cut _ l h =>
    cases ok
    obtain ⟨cl,ck⟩ := (Bool.and_eq_true _ _).mp valid
    obtain ⟨x,y⟩ := (Bool.and_eq_true _ _).mp cl
    exact (Bool.and_eq_true _ _).mpr ⟨(Bool.and_eq_true _ _).mpr ⟨sc.pos l x,sc.pos h y⟩,ck⟩
  | _ => cases ok <;> exact valid

private theorem witnesses_valid {n}
    (types : ∀ t ∈ a.zeroValWits, validV p src (t.mapPool (armRef n)) = true)
    (run : a.zeroValWits.foldrM (witness a q) [] = some zs) : zs.all (validV p dst) = true := by
  suffices ∀ xs acc, (∀ v ∈ xs, v ∈ a.zeroValWits) → List.all acc (validV p dst) = true →
      List.foldlM (fun acc v => witness a q v acc) acc xs = some zs →
      zs.all (validV p dst) = true from
    this _ [] (fun _ m => List.mem_reverse.mp m) rfl run
  intro xs
  induction xs with
  | nil => intro acc _ va eq; cases eq; exact va
  | cons v xs ih =>
    intro acc mem va run
    have old := types v (mem _ (.head _))
    rw [List.foldlM_cons] at run
    obtain ⟨next,h,tail⟩ := option_bind_some run
    apply ih next (fun _ m => mem _ (.tail _ m)) _ tail
    cases v <;> try cases h
    case align =>
      rw [witness] at h
      split at h <;> cases h
      exact va
    all_goals
      obtain ⟨cl,ck⟩ := (Bool.and_eq_true _ _).mp old
      obtain ⟨x,y⟩ := (Bool.and_eq_true _ _).mp cl
      exact (Bool.and_eq_true _ _).mpr ⟨(Bool.and_eq_true _ _).mpr
        ⟨(Bool.and_eq_true _ _).mpr ⟨sc.pos _ x,sc.pos _ y⟩,ck⟩,va⟩

omit sc in
private theorem at_mem {α} {xs : List α} {x} (m : x ∈ xs) : ∃ j : Nat, xs[j]? = some x := by
  induction m with
  | head => exact ⟨0,rfl⟩
  | tail _ _ ih => obtain ⟨j,g⟩ := ih; exact ⟨j+1,g⟩

theorem Projection.typed {n}
    (pr : Projection p r ps a q ds vs zs cs)
    (types : ∀ t ∈ a.valTypes ++ a.zeroValWits, validV p src (t.mapPool (armRef n)) = true) :
    vs.all (validV p dst) = true ∧ zs.all (validV p dst) = true ∧ cs = [] := by
  refine ⟨all_of_mem ?_,witnesses_valid sc
    (fun t m => types t (List.mem_append.mpr (.inr m))) pr.witnesses,pr.caps⟩
  intro w m
  obtain ⟨⟨v,j⟩,inZip,run⟩ := mapM_mem pr.values m
  obtain ⟨k,g⟩ := at_mem inZip
  rw [List.getElem?_zipIdx] at g
  cases h : a.valTypes[k]? <;> rw [h] at g <;> cases g
  exact value_valid sc (fun t mt => types t (List.mem_append.mpr (.inl mt)))
    (List.mem_of_getElem? h) run

omit sc
private theorem zip_lookup {α : Type} {xs : List Nat} {ys : List α} {k}
    (len : ys.length = xs.length) (mem : k ∈ xs) : ∃ y ∈ ys, (xs.zip ys).lookup k = some y := by
  induction xs generalizing ys with
  | nil => cases mem
  | cons x xs ih =>
    cases ys with
    | nil => cases len
    | cons y ys =>
      rw [List.zip_cons_cons,List.lookup_cons]
      cases he : k == x with
      | true => exact ⟨y,.head _,rfl⟩
      | false =>
        have ne : k ≠ x := fun e => by subst k; rw [nat_beq_self] at he; cases he
        obtain ⟨z,m,g⟩ := ih (Nat.succ.inj len) ((List.mem_cons.mp mem).resolve_left ne)
        exact ⟨z,.tail _ m,g⟩

theorem Projection.scope (pr : Projection p r ps a q ds vs zs cs)
    (pos : src.pos = a.existsQuant.pos) (pk : src.noms.pack = a.existsQuant.packs)
    (pool : dst.closedPoolRef r = true) (params : ps.all dst.closedPoolRef = true)
    (dp : ∀ v ∈ q.packs, dst.memNom .pack v = true)
    (dx : ∀ v ∈ q.pos, dst.pos.contains v = true) : ScopeOK a r ps q src dst := by
  refine ⟨pool,pr.dynamic,params,?_,?_⟩
  · intro v mem
    change src.noms.pack.contains v = true at mem
    rw [pk] at mem
    obtain ⟨y,m,g⟩ := zip_lookup pr.packs (contained mem)
    unfold CallSubst.substPack ren
    dsimp only
    rw [g]
    exact dp y m
  intro x mem
  unfold NomScope.closedPosExpr at mem ⊢
  rw [pos] at mem
  obtain ⟨y,m,g⟩ := zip_lookup ((List.length_map PosExpr.var).trans pr.positions) (contained mem)
  obtain ⟨v,mv,rfl⟩ := mem_map_elim m
  unfold PosExpr.substPos ren
  dsimp only
  rw [g]
  exact (congrArg (fun z => dst.pos.contains z) (PosExpr.baseVar_shift x.delta (.var v))).trans (dx _ mv)
end Ro

theorem validArm_types {p pd a} (valid : validArm p pd a = true) :
    ∃ src : NomScope, src.pos = a.existsQuant.pos ∧ src.noms.pack = a.existsQuant.packs ∧
      ∀ v ∈ a.valTypes ++ a.zeroValWits, v.isDep = false ∧
        validV p src (v.mapPool (armRef pd.poolArity)) = true := by
  unfold validArm at valid
  obtain ⟨_,run⟩ := present valid
  obtain ⟨_,_,s⟩ := option_bind_some run
  obtain ⟨scope,ext,t⟩ := option_bind_some s
  obtain ⟨_,g,_⟩ := option_bind_some t
  let src := {scope with noms := {scope.noms with pool := 0 :: scope.noms.pool}}
  refine ⟨src,?_,?_,?_⟩
  · obtain ⟨_,_,rest⟩ := option_bind_some ext
    obtain ⟨_,_,res⟩ := option_bind_some rest
    cases res; exact List.append_nil _
  · obtain ⟨_,_,rest⟩ := option_bind_some ext
    obtain ⟨_,_,res⟩ := option_bind_some rest
    cases res; exact List.append_nil _
  intro v m
  obtain ⟨dep,ty⟩ := (Bool.and_eq_true _ _).mp (all_mem (guarded g) _ m)
  refine ⟨?_,ty⟩
  cases e : v.isDep <;> rw [e] at dep <;> cases dep

theorem roArmTypes_valid {p pd r ps a q ds vs zs cs} {dst : NomScope}
    (valid : validArm p pd a = true) (ok : roArmTypes p r ps a q ds = some (vs,zs,cs))
    (pool : dst.closedPoolRef r = true) (params : ps.all dst.closedPoolRef = true)
    (dp : ∀ v ∈ q.packs, dst.memNom .pack v = true)
    (dx : ∀ v ∈ q.pos, dst.pos.contains v = true) :
    vs.all (validV p dst) = true ∧ zs.all (validV p dst) = true ∧ cs = [] := by
  obtain ⟨src,pos,pk,types⟩ := validArm_types valid
  have pr := roArmTypes_sound ok
  exact pr.typed (pr.scope pos pk pool params dp dx) (fun v m => (types v m).2)

/-! ## Static images -/

namespace Static

def Closed : ElemTy DeclPool → Prop
  | .bits .. => True
  | .data _ ps | .pack _ ps _ => ps.all (fun r => decide (r = .static)) = true

structure Checked (e : Env) (s : StaticDecl) (align stride : Nat) (rs : Table StaticReloc) : Prop where
  valid : validElem e s.elemTy = true
  power : pow2 s.align = true
  copy : s.elemTy.isCopy e.schema e.packs = true
  closed : Closed s.elemTy
  alignment : e.alignOfElem s.elemTy = some align
  size : e.sizeOfElem s.elemTy = some stride
  positive : 0 < align
  divides : s.align % align = 0
  stridePos : 0 < stride
  whole : s.bytes.length % stride = 0
  offsets : ∀ r ∈ s.relocs, atReloc r % e.wordWidth.byteWidth = 0 ∧ atReloc r + e.wordWidth.byteWidth ≤ s.bytes.length
  table : Table.make (s.relocs.map fun r => (atReloc r,r)) = some rs
  array : staticArray e ⟨s.bytes.toArray,rs⟩ s.elemTy stride
    (s.bytes.length/stride) 0 0 = some s.relocs.length

variable {ww : WordWidth}

def resolve (ww : WordWidth) (h : RawHeap) : StaticReloc → Option (Nat × PhysAddr)
  | .fnPtr off fid => do
    let addr ← h.codeAddrs.lookup fid
    guard (0 < addr && addr < ww.maxAddr)
    return (off,addr)
  | .staticPtr off sid k => do
    let l ← h.staticLocs.lookup sid
    let b ← h.getBlock l
    guard (b.isStatic && b.alive && k < b.size && b.baseAddr + k < ww.maxAddr)
    return (off,b.baseAddr+k)

inductive Relocated (ww : WordWidth) (h : RawHeap) : List UInt8 → List Nat → List StaticReloc → List UInt8 → Prop where
  | nil {bs used} : Relocated ww h bs used [] bs
  | cons {bs used r rs off addr bytes} :
    resolve ww h r = some (off,addr) → off+ww.byteWidth ≤ bs.length →
    (∀ k ∈ used, k+ww.byteWidth ≤ off ∨ off+ww.byteWidth ≤ k) →
    Relocated ww h (bs.take off ++ encodeBytesNat ww.byteWidth addr ++ bs.drop (off+ww.byteWidth)) (off::used) rs bytes →
    Relocated ww h bs used (r::rs) bytes

theorem Relocated.length {h bs used rs bytes} (run : Relocated ww h bs used rs bytes) :
    bytes.length = bs.length := by
  induction run with
  | nil => rfl
  | cons _ bound _ _ ih =>
    rw [ih,List.length_append,List.length_append,encodeBytesNat_length,
      List.length_take_of_le (Nat.le_trans (Nat.le_add_right _ _) bound),
      List.length_drop,Nat.add_sub_of_le bound]

private theorem relocate_inv {h : RawHeap}
    (run : List UInt8 → List Nat → List StaticReloc → Option (List UInt8))
    (base : ∀ bs used, run bs used [] = some bs)
    (step : ∀ bs used r rs, run bs used (r::rs) = do
      let (off,addr) ← resolve ww h r
      guard (off+ww.byteWidth ≤ bs.length && used.all fun k => k+ww.byteWidth ≤ off || off+ww.byteWidth ≤ k)
      run (bs.take off ++ encodeBytesNat ww.byteWidth addr ++ bs.drop (off+ww.byteWidth)) (off::used) rs)
    {bs used rs bytes} (ok : run bs used rs = some bytes) : Relocated ww h bs used rs bytes := by
  induction rs generalizing bs used with
  | nil => rw [base] at ok; cases ok; exact .nil
  | cons r rs ih =>
    rw [step] at ok
    obtain ⟨⟨off,addr⟩,g,s⟩ := option_bind_some ok
    obtain ⟨_,guardedStep,t⟩ := option_bind_some s
    obtain ⟨le,apart⟩ := (Bool.and_eq_true _ _).mp (guarded guardedStep)
    refine .cons g (of_decide_eq_true le) ?_ (ih t)
    intro k m
    exact (orTrue (all_mem apart k m)).imp of_decide_eq_true of_decide_eq_true

structure Block (ww : WordWidth) (h : RawHeap) (s : StaticDecl) (l : Loc) (b : AllocBlock) (bs : List UInt8) : Prop where
  loc : h.staticLocs.lookup s.id = some l
  get : h.getBlock l = some b
  static : b.isStatic = true
  align : b.align = s.align
  size : b.size = s.bytes.length
  bytes : b.bytes = bs.map some
  image : Relocated ww h s.bytes [] s.relocs bs

theorem block {h : RawHeap} {p : Prog} {s} (installed : h.staticsOk p = true)
    (mem : s ∈ p.statics) : ∃ l b bs, Block p.wordWidth h s l b bs := by
  have check := all_mem ((Bool.and_eq_true _ _).mp installed).2 _ mem
  obtain ⟨_,run⟩ := present check
  obtain ⟨l,g,t⟩ := option_bind_some run
  obtain ⟨b,hb,u⟩ := option_bind_some t
  obtain ⟨bs,rel,v⟩ := option_bind_some u
  obtain ⟨pair,bytes⟩ := (Bool.and_eq_true _ _).mp (guarded v)
  obtain ⟨left,size⟩ := (Bool.and_eq_true _ _).mp pair
  obtain ⟨st,al⟩ := (Bool.and_eq_true _ _).mp left
  exact ⟨l,b,bs,g,hb,st,Nat.beq_eq.mp al,Nat.beq_eq.mp size,of_decide_eq_true bytes,
    relocate_inv _ (by intros; rfl) (by intros; rfl) rel⟩

private theorem initialized (collect : List (Option UInt8) → Option (List UInt8))
    (nil : collect [] = some [])
    (cons : ∀ v vs, collect (some v :: vs) = (collect vs).map (v :: ·)) (bs : List UInt8) :
    collect (bs.map some) = some bs := by
  induction bs with
  | nil => exact nil
  | cons x xs ih => rw [List.map_cons,cons,ih]; rfl

theorem Block.read {h s l b bs off n} (bl : Block ww h s l b bs)
    (wf : h.wellFormed ww = true) (le : off+n ≤ s.bytes.length) :
    h.readBytes l off n = some ((bs.drop off).take n) := by
  have live := (block_geometry wf bl.get).2.2.2 bl.static
  have len : b.bytes.length = b.size := by rw [bl.bytes,List.length_map,bl.image.length,bl.size]
  unfold RawHeap.readBytes
  rw [bl.get]
  dsimp only
  rw [ite_eq_left ⟨live,bl.size.symm ▸ le,len⟩,bl.bytes,← List.map_drop,← List.map_take]
  exact initialized _ rfl (by intros; rfl) _

end Static

theorem staticOK_inv {e s} (ok : staticOK e s = true) :
    ∃ a n rs, Static.Checked e s a n rs := by
  unfold staticOK at ok
  obtain ⟨_,run⟩ := present ok
  obtain ⟨_,g,s1⟩ := option_bind_some run
  obtain ⟨pair,copy⟩ := (Bool.and_eq_true _ _).mp (guarded g)
  obtain ⟨valid,power⟩ := (Bool.and_eq_true _ _).mp pair
  dsimp only at s1
  split at s1
  all_goals
    rename_i ty
    first
    | obtain ⟨_,gc,more⟩ := option_bind_some s1
      have closed : Static.Closed s.elemTy := by rw [ty]; have z := guarded gc; exact z
      obtain ⟨al,align,s2⟩ := option_bind_some more
    | rename_i _ nodata
      have closed : Static.Closed s.elemTy := by
        cases h : s.elemTy with
        | bits => trivial
        | data => exact False.elim (nodata _ _ h)
        | pack => exact False.elim (ty _ _ _ h)
      obtain ⟨al,align,s2⟩ := option_bind_some s1
    obtain ⟨n,size,s3⟩ := option_bind_some s2
    obtain ⟨_,ga,s4⟩ := option_bind_some s3
    obtain ⟨_,goff,s5⟩ := option_bind_some s4
    obtain ⟨rs,mk,s6⟩ := option_bind_some s5
    obtain ⟨count,arr,last⟩ := option_bind_some s6
    have eq := Nat.beq_eq.mp (guarded last)
    have check := guarded ga
    simp only [Bool.and_eq_true,decide_eq_true_iff] at check
    obtain ⟨⟨⟨pos,d⟩,np⟩,whole⟩ := check
    refine ⟨al,n,rs,valid,power,copy,closed,align,size,pos,Nat.beq_eq.mp d,np,
      Nat.beq_eq.mp whole,?_,mk,by rw [arr,eq]⟩
    intro r mem
    obtain ⟨m,b⟩ := (Bool.and_eq_true _ _).mp (all_mem (guarded goff) _ mem)
    exact ⟨Nat.beq_eq.mp m,of_decide_eq_true b⟩

namespace Static

def resolved (t : ElemTy DeclPool) := t.mapPool fun _ => poolKey .static

private theorem pool_args {arity : Nat} {ps : List Nat} {us : List DeclPool}
    (ar : ps.length = arity) (zero : ∀ r ∈ ps, r = poolKey .static)
    (bounds : us.all (fun | .static => true | .param k => decide (k < arity)) = true) :
    us.mapM (DeclPool.inst (poolKey .static) ps) = some (us.map fun _ => poolKey .static) := by
  induction us with
  | nil => rfl
  | cons u us ih =>
    obtain ⟨g,b⟩ := (Bool.and_eq_true _ _).mp bounds
    rw [mapM_cons,ih b]
    cases u with
    | static => rfl
    | param k =>
      have lt : k < arity := of_decide_eq_true g
      have get := List.getElem?_eq_getElem (l := ps) (ar.symm ▸ lt : k < ps.length)
      rw [DeclPool.inst,listGet_eq,get,zero _ (List.mem_of_getElem? get)]; rfl

theorem field_resolve {e cl f span} {ps : List DeclPool}
    (ok : FieldAt e cl f span) (ar : ps.length = cl.poolArity) :
    resolveElem (DeclPool.inst (poolKey .static) (ps.map fun _ => poolKey .static)) f.ty =
      some (resolved (f.ty.mapPool fun r => (r.inst .static ps).getD .static)) := by
  have zero : ∀ r ∈ ps.map (fun _ => poolKey .static), r = poolKey .static := by
    intro r m
    obtain ⟨_,_,eq⟩ := mem_map_elim m
    exact eq.symm
  have h := ok.pools
  cases t : f.ty <;> rw [t] at h
  · rfl
  all_goals
    dsimp only at h
    dsimp only [resolveElem,resolved,ElemTy.mapPool]
    rw [pool_args ((List.length_map _).trans ar) zero h,List.map_map]
    rfl

theorem geomField {e cl a j f} (geo : geometry e cl a j = true)
    (mem : f ∈ a.fields) : ∃ n, FieldAt e cl f (f.off,n) ∧ f.off+n ≤ cl.byteSize := by
  obtain ⟨fs,_,fields,_,perm,tile⟩ := geometry_sound geo
  obtain ⟨idx,get⟩ := Ro.at_mem mem
  obtain ⟨⟨k,n⟩,atField,ok⟩ := fields _ _ get
  have eq : k = f.off := ok.offset
  subst k
  have hit := perm.mem_iff.mp (List.mem_append.mpr (.inl (List.mem_of_getElem? atField)))
  exact ⟨n,ok,(tile.bounds.2 _ hit).2.2⟩

def selected (ww : WordWidth) (img : Image) (off : Nat) : DiscSpec → Nat
  | .unit => 0
  | .tag j w => img.num (off+j) w.byteWidth
  | .nicheZero j => if img.num (off+j) ww.byteWidth != 0 || (img.reloc.get (off+j)).isSome then 1 else 0

/-- Registration of Cartesian package occurrences in the static image.
No linear resources or per-thread capabilities are involved. -/
structure Registered (p : Prog) (h : RawHeap) (log : PackLog) (pid : PackId)
    (ps : List Nat) (rs : List SlotRep) (bytes : List UInt8) : Prop where
  entry : ∃ k e pd a, listGet log k = some e ∧ EntrySat p h log e pd a ∧
    e.pid = pid ∧ e.pools = ps ∧ pd.isCopy = true ∧ a.hiddenCaps = [] ∧
    StoredDisc rs pd.disc ∧ rs.length = pd.slotCount ∧ h.slotBytes p.wordWidth rs e.slotVals = some bytes

variable {p : Prog} {e : Env} {s : StaticDecl} {h : RawHeap} {l : Loc} {b : AllocBlock}
  {bs : List UInt8} {log : PackLog} {tid frame : Nat} {img : Image}

theorem Registered.elem {off pid ps rs bytes} (entry : Registered p h log pid ps rs bytes)
    (read : h.readBytes l off (rs.length * p.wordWidth.byteWidth) = some bytes) :
    ElemSat p h log tid frame l off (.pack pid ps rs) .empty := by
  obtain ⟨k,en,pd,a,g,sat,rfl,rfl,cp,caps,disc,count,word⟩ := entry.entry
  have empty := sat.cartesian cp
  suffices ElemSat p h log tid frame l off (.pack en.pid en.pools rs) en.innerWorld by
    rw [empty] at this; exact this
  refine .pack g sat disc count word read ?_
  rw [PackEntry.caps,caps,empty]
  exact .nil

private theorem static_fields {ps : List Nat} {off} {fs : List FieldLayout}
    (ok : ∀ f ∈ fs, ∃ t, resolveElem (DeclPool.inst (poolKey .static) ps) f.ty = some t ∧
      ElemSat p h log tid frame l (off+f.off) t .empty) :
    FieldsSat p h log tid frame l off ps fs .empty := by
  induction fs with
  | nil => exact .nil
  | cons f fs ih =>
    obtain ⟨_,g,sat⟩ := ok f (.head _)
    exact .cons g sat (ih (fun _ m => ok _ (.tail _ m))) (PCM.op_unit_left _)

private theorem folded {α : Type} {f : α → Option Nat} {xs : List α} {n count}
    (run : xs.foldlM (fun acc x => do return acc + (← f x)) n = some count) :
    ∀ x ∈ xs, ∃ k, f x = some k := by
  induction xs generalizing n with
  | nil => exact fun _ m => nomatch m
  | cons x xs ih =>
    rw [List.foldlM_cons] at run
    obtain ⟨_,g,t⟩ := option_bind_some run
    obtain ⟨_,h,_⟩ := option_bind_some g
    intro y mem
    rcases List.mem_cons.mp mem with rfl | m
    · exact ⟨_,h⟩
    exact ih t y m

theorem mapped_elem {f : DeclPool → DeclPool} {t : ElemTy DeclPool} {n}
    (v : validElem e t = true) (size : e.sizeOfElem t = some n) :
    validElem e (t.mapPool f) = true ∧ e.sizeOfElem (t.mapPool f) = some n := by
  cases t with
  | bits => exact ⟨v,size⟩
  | data | pack =>
    refine ⟨?_,size⟩
    dsimp only [ElemTy.mapPool,validElem]
    rw [List.length_map]; exact v

/-- Only fields of the actual selected arm belong to an image. -/
inductive Site (e : Env) (img : Image) (s : StaticDecl) (stride : Nat) :
    Nat → ElemTy DeclPool → Prop where
  | root {j} : j < s.bytes.length / stride → Site e img s stride (j*stride) s.elemTy
  | field {off t ps cl a f} : Site e img s stride off (.data t ps) →
    e.layouts.get t = some cl → listGet cl.arms (selected e.wordWidth img off cl.disc) = some a →
    f ∈ a.fields → Site e img s stride (off+f.off)
      (f.ty.mapPool fun r => (r.inst .static ps).getD .static)

variable {stride : Nat}

theorem layout_of_get (idx : index p = some e) (sc : schemaOK e = true)
    {t cl} (get : e.layouts.get t = some cl) : layout e cl = true := by
  have inv := index_sound idx
  have mem := (Table.make_get_mem inv.layouts _ _).mp get
  rw [← inv.prog] at mem
  exact all_mem ((Bool.and_eq_true _ _).mp sc).2 _ mem

end Static

namespace Static

/-! ### Slices of relocated blocks

The verifier reads an array, whereas
the relational semantics reads a list of initialized bytes. -/
private theorem copy_loop (bs : List UInt8)
    (loop : Nat → Nat → Array UInt8 → Array UInt8)
    (step : ∀ i j acc, loop i j acc =
      if h : j < bs.length then match i with
        | 0 => acc
        | k+1 => loop k (j+1) (acc.push bs[j])
      else acc)
    {i j : Nat} (le : j+i ≤ bs.length) (acc : Array UInt8) :
    (loop i j acc).toList = acc.toList ++ (bs.drop j).take i := by
  induction i generalizing j acc with
  | zero =>
    rw [step,List.take_zero,List.append_nil]
    split <;> rfl
  | succ i ih =>
    have lt := Nat.lt_of_le_of_lt (Nat.le_add_right j i) le
    rw [step,dite_eq_left lt,List.drop_eq_getElem_cons lt,List.take_succ_cons]
    dsimp only
    rw [ih (by rw [Nat.succ_add]; exact le),Array.toList_push,List.append_assoc]
    rfl

theorem image_num {bs : List UInt8} {off n} (rs : Table StaticReloc)
    (le : off+n ≤ bs.length) :
    Image.num ⟨bs.toArray,rs⟩ off n = decodeBytesNat ((bs.drop off).take n) := by
  unfold Image.num
  apply congrArg decodeBytesNat
  have copy := copy_loop bs
  dsimp only
  unfold Array.extract
  rw [List.size_toArray,Nat.min_eq_left le]
  rw [show (off+n).sub off = n from Nat.add_sub_cancel_left off n]
  exact copy _ (by intros; rw [Array.extract.loop.eq_1]; rfl) le _

theorem prefix_take {α} {xs : List α} {n} (ys : List α) (le : n ≤ xs.length) :
    (xs ++ ys).take n = xs.take n := by
  have eq := List.take_left (l₁ := xs) (l₂ := ys)
  calc
    _ = ((xs ++ ys).take xs.length).take n := by rw [List.take_take,Nat.min_eq_left le]
    _ = _ := congrArg (List.take n) eq

theorem suffix_drop {α} {xs : List α} {n} (ys : List α) (le : xs.length ≤ n) :
    (xs ++ ys).drop n = ys.drop (n-xs.length) := by
  have eq := congrArg (List.drop (n-xs.length)) (List.drop_left (l₁ := xs) (l₂ := ys))
  rw [List.drop_drop,Nat.add_sub_of_le le] at eq
  exact eq

variable {ww : WordWidth}

def patch (ww : WordWidth) (bs : List UInt8) (off addr : Nat) :=
  bs.take off ++ encodeBytesNat ww.byteWidth addr ++ bs.drop (off+ww.byteWidth)

theorem patch_same {bs : List UInt8} {off} (le : off+ww.byteWidth ≤ bs.length) (addr : Nat) :
    ((patch ww bs off addr).drop off).take ww.byteWidth = encodeBytesNat ww.byteWidth addr := by
  have len := List.length_take_of_le (l := bs) (Nat.le_trans (Nat.le_add_right _ _) le)
  unfold patch
  rw [List.append_assoc,suffix_drop _ (Nat.le_of_eq len),len,Nat.sub_self,List.drop_zero]
  have eq := List.take_left (l₁ := encodeBytesNat ww.byteWidth addr) (l₂ := bs.drop (off+ww.byteWidth))
  rw [encodeBytesNat_length] at eq
  exact eq

theorem patch_other {bs : List UInt8} {off i n} (le : off+ww.byteWidth ≤ bs.length) (addr : Nat)
    (sep : i+n ≤ off ∨ off+ww.byteWidth ≤ i) :
    ((patch ww bs off addr).drop i).take n = (bs.drop i).take n := by
  have len := List.length_take_of_le (l := bs) (Nat.le_trans (Nat.le_add_right _ _) le)
  unfold patch
  cases sep with
  | inl left =>
    rw [List.take_drop,List.append_assoc,prefix_take _ (by rw [len]; exact left),
      List.take_take,Nat.min_eq_left left,← List.take_drop]
  | inr right =>
    have plen : (bs.take off ++ encodeBytesNat ww.byteWidth addr).length = off+ww.byteWidth := by
      rw [List.length_append,len,encodeBytesNat_length]
    rw [suffix_drop _ (Nat.le_trans (Nat.le_of_eq plen) right),plen,List.drop_drop,
      Nat.add_sub_of_le right]

theorem resolve_off {h r off addr} (g : resolve ww h r = some (off,addr)) : atReloc r = off := by
  cases r <;> rw [resolve] at g
  all_goals
    obtain ⟨_,_,u⟩ := option_bind_some g
    obtain ⟨_,_,v⟩ := option_bind_some u
    first | cases v; rfl | obtain ⟨_,_,w⟩ := option_bind_some v; cases w; rfl

theorem Relocated.untouched {h bs used rs bytes i n}
    (run : Relocated ww h bs used rs bytes)
    (sep : ∀ r ∈ rs, i+n ≤ atReloc r ∨ atReloc r+ww.byteWidth ≤ i) :
    (bytes.drop i).take n = (bs.drop i).take n := by
  induction run with
  | nil => rfl
  | cons g le _ _ ih =>
    have d := sep _ (.head _)
    rw [resolve_off g] at d
    exact (ih (fun _ m => sep _ (.tail _ m))).trans (patch_other le _ d)

theorem Relocated.written {h bs used rs bytes r} (run : Relocated ww h bs used rs bytes)
    (mem : r ∈ rs) :
    ∃ addr, resolve ww h r = some (atReloc r,addr) ∧
      (bytes.drop (atReloc r)).take ww.byteWidth = encodeBytesNat ww.byteWidth addr := by
  induction run with
  | nil => cases mem
  | @cons bs used t rs off addr bytes g le _ rest ih =>
    rcases List.mem_cons.mp mem with rfl | mem
    · rw [resolve_off g]
      refine ⟨addr,g,Eq.trans (rest.untouched ?_) (patch_same le addr)⟩
      suffices ∀ {xs init buf out}, Relocated ww h buf init xs out → off ∈ init →
          ∀ z ∈ xs, off+ww.byteWidth ≤ atReloc z ∨ atReloc z+ww.byteWidth ≤ off from this rest (.head _)
      intro xs init buf out walk
      induction walk with
      | nil => exact fun _ _ m => nomatch m
      | cons hit _ apart _ ind =>
        intro known z mz
        rcases List.mem_cons.mp mz with rfl | tail
        · rw [resolve_off hit]; exact apart off known
        exact ind (.tail _ known) z tail
    exact ih mem

/-! ### Relocation accounting across the selected layout -/

/-- Number of relocated bytes strictly below a cut. Counting bytes
also detects a relocation crossing a field boundary. -/
def rank (ww : WordWidth) (i : Nat) : List StaticReloc → Nat
  | [] => 0
  | r :: rs => min ww.byteWidth (i - atReloc r) + rank ww i rs

def mass (ww : WordWidth) (rs : List StaticReloc) (off n : Nat) := rank ww (off+n) rs - rank ww off rs

private theorem mono (ww : WordWidth) {i j : Nat} (le : i ≤ j) (rs) : rank ww i rs ≤ rank ww j rs := by
  induction rs with
  | nil => exact Nat.le_refl _
  | cons r rs ih =>
    rw [rank,rank]
    exact Nat.add_le_add (Nat.le_min.mpr ⟨Nat.min_le_left _ _,
      Nat.le_trans (Nat.min_le_right _ _) (Nat.sub_le_sub_right le _)⟩) ih

theorem mass_add (ww : WordWidth) (rs off a b) :
    mass ww rs off (a+b) = mass ww rs off a + mass ww rs (off+a) b := by
  unfold mass
  rw [← Nat.add_assoc]
  have x := mono ww (Nat.le_add_right off a) rs
  have y := mono ww (Nat.le_add_right (off+a) b) rs
  apply Nat.add_left_cancel (n := rank ww off rs)
  rw [Nat.add_sub_of_le (Nat.le_trans x y),← Nat.add_assoc,Nat.add_sub_of_le x,Nat.add_sub_of_le y]

private theorem mass_cons (ww : WordWidth) (r rs off n) :
    mass ww (r::rs) off n =
      (min ww.byteWidth (off+n-atReloc r) - min ww.byteWidth (off-atReloc r)) + mass ww rs off n := by
  have x : min ww.byteWidth (off-atReloc r) ≤ min ww.byteWidth (off+n-atReloc r) :=
    Nat.le_min.mpr ⟨Nat.min_le_left _ _,Nat.le_trans (Nat.min_le_right _ _)
      (Nat.sub_le_sub_right (Nat.le_add_right _ _) _)⟩
  have y := mono ww (Nat.le_add_right off n) rs
  unfold mass
  rw [rank,rank]
  apply Nat.add_left_cancel (n := min ww.byteWidth (off-atReloc r) + rank ww off rs)
  rw [Nat.add_sub_of_le (Nat.add_le_add x y),Nat.add_add_add_comm,
    Nat.add_sub_of_le x,Nat.add_sub_of_le y]

theorem mass_hit (ww : WordWidth) {rs r} (mem : r ∈ rs) : ww.byteWidth ≤ mass ww rs (atReloc r) ww.byteWidth := by
  induction mem with
  | head =>
    rw [mass_cons,Nat.add_sub_cancel_left,Nat.sub_self]
    rw [Nat.min_self,Nat.min_zero,Nat.sub_zero]; exact Nat.le_add_right ww.byteWidth _
  | tail _ _ ih => rw [mass_cons]; exact Nat.le_trans ih (Nat.le_add_left _ _)

theorem mass_clear {rs off n} (pos : 0 < n) (eq : mass ww rs off n = 0) :
    ∀ r ∈ rs, off+n ≤ atReloc r ∨ atReloc r+ww.byteWidth ≤ off := by
  intro r m
  induction m with
  | tail _ _ ih =>
    rw [mass_cons] at eq
    exact ih (Nat.eq_zero_of_add_eq_zero_left eq)
  | head =>
    rw [mass_cons] at eq
    have le := Nat.le_of_sub_eq_zero (Nat.eq_zero_of_add_eq_zero_right eq)
    by_cases left : off+n ≤ atReloc r
    · exact .inl left
    right
    apply Nat.le_of_not_lt
    intro lt
    apply Nat.not_lt_of_ge le
    cases Nat.le_total (atReloc r) off with
    | inl lo =>
      exact Nat.lt_min.mpr ⟨Nat.lt_of_le_of_lt (Nat.min_le_right _ _)
        (Nat.sub_lt_left_of_lt_add lo lt), Nat.lt_of_le_of_lt (Nat.min_le_right _ _)
          (Nat.sub_lt_sub_right lo (Nat.lt_add_of_pos_right pos))⟩
    | inr hi =>
      rw [Nat.sub_eq_zero_of_le hi,Nat.min_zero]
      exact Nat.lt_min.mpr ⟨ww.byteWidth_pos,Nat.sub_pos_of_lt (Nat.lt_of_not_ge left)⟩

theorem mass_total (ww : WordWidth) {rs : List StaticReloc} {n : Nat}
    (le : ∀ r ∈ rs, atReloc r+ww.byteWidth ≤ n) : mass ww rs 0 n = rs.length * ww.byteWidth := by
  induction rs with
  | nil => rw [List.length_nil,Nat.zero_mul]; rfl
  | cons r rs ih =>
    have bound := Nat.le_sub_of_add_le' (le r (.head _))
    rw [mass_cons,Nat.zero_add,Nat.min_eq_left bound,Nat.zero_sub,ih (fun _ m => le _ (.tail _ m)),
      List.length_cons,Nat.succ_mul,Nat.add_comm]
    rw [Nat.min_zero,Nat.sub_zero]

private theorem sum_eq {a b c d : Nat} (x : a ≤ c) (y : b ≤ d) (eq : a+b = c+d) :
    a = c ∧ b = d := by
  have ac := Nat.le_antisymm x (Nat.le_of_add_le_add_right
    (Nat.le_trans (Nat.le_of_eq eq.symm) (Nat.add_le_add_left y _)))
  rw [ac] at eq
  exact ⟨ac,Nat.add_left_cancel eq⟩

private def sumMass (ww : WordWidth) (rs : List StaticReloc) (off : Nat) : List Interval → Nat
  | [] => 0
  | x :: xs => mass ww rs (off+x.1) x.2 + sumMass ww rs off xs

private theorem sum_perm (ww : WordWidth) {xs ys} (perm : List.Perm xs ys) (rs off) :
    sumMass ww rs off xs = sumMass ww rs off ys := by
  induction perm with
  | nil => rfl
  | cons _ _ ih => rw [sumMass,sumMass,ih]
  | swap =>
    rw [sumMass,sumMass,sumMass,sumMass,← Nat.add_assoc,← Nat.add_assoc,
      Nat.add_comm (mass ww _ _ _) (mass ww _ _ _)]
  | trans _ _ ih jk => exact ih.trans jk

private theorem sum_tiling (ww : WordWidth) {xs pos limit} (t : Tiling limit pos xs) (rs off) :
    rank ww (off+pos) rs + sumMass ww rs off xs = rank ww (off+limit) rs := by
  induction t with
  | done => rfl
  | @next lo n xs _ _ ih =>
    rw [sumMass,← Nat.add_assoc,mass,Nat.add_sub_of_le (mono ww (Nat.le_add_right _ _) _),
      Nat.add_assoc off lo n,ih]

private theorem sum_append (ww : WordWidth) (xs ys rs off) :
    sumMass ww rs off (xs ++ ys) = sumMass ww rs off xs + sumMass ww rs off ys := by
  induction xs with
  | nil => exact (Nat.zero_add _).symm
  | cons a xs ih => rw [List.cons_append,sumMass,sumMass,ih,Nat.add_assoc]

theorem sum_partition (ww : WordWidth) {n fs pads d} (part : Partition n 0 (fs ++ (pads ++ discPieces d)))
    (rs off) :
    mass ww rs off n = sumMass ww rs off fs + (sumMass ww rs off pads + mass ww rs (off+d.1) d.2) := by
  obtain ⟨xs,perm,tile⟩ := part
  have eq := sum_tiling ww tile rs off
  rw [← sum_perm ww perm,sum_append,sum_append,Nat.add_zero] at eq
  unfold mass
  rw [← eq,Nat.add_sub_cancel_left]
  unfold discPieces
  split
  · rename_i h; rw [h,Nat.add_zero,Nat.sub_self]; rfl
  rfl

variable {e : Env} {s : StaticDecl} {rs : Table StaticReloc} {al stride : Nat}
  {p : Prog} {h : RawHeap} {l : Loc} {b : AllocBlock} {bs : List UInt8}

theorem Checked.reloc {i r} (ch : Checked e s al stride rs) (get : rs.get i = some r) :
    r ∈ s.relocs ∧ atReloc r = i := by
  obtain ⟨u,m,eq⟩ := mem_map_elim ((Table.make_get_mem ch.table _ _).mp get)
  cases eq; exact ⟨m,rfl⟩

/-- A non-relocation slot must survive the loader unchanged. -/
theorem clear_bytes {i n} (bl : Block ww h s l b bs) (size : i+n ≤ s.bytes.length)
    (pos : 0 < n) (eq : mass ww s.relocs i n = 0) :
    decodeBytesNat ((bs.drop i).take n) = Image.num ⟨s.bytes.toArray,rs⟩ i n := by
  rw [image_num _ size,bl.image.untouched (mass_clear pos eq)]

private theorem slot_count {a start env next v i}
    (ch : Checked e s al stride rs)
    (ok : staticSlot e ⟨s.bytes.toArray,rs⟩ start a env (v,i) = some next) :
    ∃ delta, next.2 = env.2 + delta ∧ delta*e.wordWidth.byteWidth ≤ mass e.wordWidth s.relocs (start+i*e.wordWidth.byteWidth) e.wordWidth.byteWidth := by
  have hit {t} (g : rs.get (start+i*e.wordWidth.byteWidth) = some t) : e.wordWidth.byteWidth ≤ mass e.wordWidth s.relocs (start+i*e.wordWidth.byteWidth) e.wordWidth.byteWidth := by
    obtain ⟨m,eq⟩ := ch.reloc g
    rw [← eq]; exact mass_hit e.wordWidth m
  unfold staticSlot at ok
  dsimp only at ok
  split at ok
  all_goals
    first
    | cases ok; exact ⟨0,rfl,by rw [Nat.zero_mul]; exact Nat.zero_le _⟩
    | obtain ⟨_,_,endStep⟩ := option_bind_some ok
      cases endStep; exact ⟨0,rfl,by rw [Nat.zero_mul]; exact Nat.zero_le _⟩
    | cases ok
    | obtain ⟨_,g,s1⟩ := option_bind_some ok
      have le := hit g
      split at s1
      · obtain ⟨_,_,s2⟩ := option_bind_some s1
        obtain ⟨_,_,s3⟩ := option_bind_some s2
        first
        | cases s3; exact ⟨1,rfl,by rw [Nat.one_mul]; exact le⟩
        | obtain ⟨_,_,s4⟩ := option_bind_some s3
          obtain ⟨_,_,s5⟩ := option_bind_some s4
          obtain ⟨_,_,s6⟩ := option_bind_some s5
          obtain ⟨_,_,s7⟩ := option_bind_some s6
          obtain ⟨_,_,s8⟩ := option_bind_some s7
          obtain ⟨_,_,s9⟩ := option_bind_some s8
          cases s9; exact ⟨1,rfl,by rw [Nat.one_mul]; exact le⟩
      · cases s1
def armIndex (ww : WordWidth) (img : Image) (off : Nat) : PackDisc → Nat
  | .nicheNull j | .nicheZero j =>
    if (img.reloc.get (off+j*ww.byteWidth)).isSome || img.num (off+j*ww.byteWidth) ww.byteWidth != 0 then 1 else 0
  | _ => 0

structure Packed (e : Env) (img : Image) (off k used : Nat) (pd : PackDecl)
    (a : PackArm) (env : Table Nat) : Prop where
  decl : e.packIndex.get k = some pd
  copy : pd.isCopy = true
  arm : listGet pd.arms (armIndex e.wordWidth img off pd.disc) = some a
  empty : a.hiddenCaps = []
  slots : a.valTypes.zipIdx.foldlM (staticSlot e img off a) (.nil,0) = some (env,used)
  pos : ∀ v ∈ a.existsQuant.pos, (env.get v).isSome = true
  wits : ∀ v ∈ a.zeroValWits, validStaticRange e.wordWidth env v 0 = true
  ranges : ∀ (i : Nat) v, a.valTypes[i]? = some v →
    validStaticRange e.wordWidth env v (img.num (off+i*e.wordWidth.byteWidth) e.wordWidth.byteWidth) = true
  zeros : ∀ j ∈ List.range (pd.slotCount-a.valTypes.length),
    img.num (off+(a.valTypes.length+j)*e.wordWidth.byteWidth) e.wordWidth.byteWidth = 0

theorem packed {img off k used} (run : staticPack e img off k = some used) :
    ∃ pd a env, Packed e img off k used pd a env := by
  unfold staticPack at run
  obtain ⟨pd,decl,s1⟩ := option_bind_some run
  obtain ⟨_,copy,s2⟩ := option_bind_some s1
  obtain ⟨a,ga,s3⟩ := option_bind_some s2
  obtain ⟨_,g,s4⟩ := option_bind_some s3
  obtain ⟨⟨env,c⟩,slots,s5⟩ := option_bind_some s4
  obtain ⟨_,pos,s6⟩ := option_bind_some s5
  obtain ⟨_,wits,s7⟩ := option_bind_some s6
  obtain ⟨_,ranges,s8⟩ := option_bind_some s7
  obtain ⟨_,zeros,s9⟩ := option_bind_some s8
  cases s9
  have empty := ((Bool.and_eq_true _ _).mp (guarded g)).2
  refine ⟨pd,a,env,decl,guarded copy,ga,?_,slots,all_mem (guarded pos),all_mem (guarded wits),?_,?_⟩
  · cases h : a.hiddenCaps <;> rw [h] at empty <;> cases empty
  · exact fun _ _ get => all_mem (guarded ranges) _ (List.mem_of_getElem? (zipped get))
  exact fun _ m => Nat.beq_eq.mp (all_mem (guarded zeros) _ m)

private theorem slots_mass {a off start env next} {vs : List (ValTy PackPool)}
    (ch : Checked e s al stride rs)
    (run : (vs.zipIdx start).foldlM (staticSlot e ⟨s.bytes.toArray,rs⟩ off a) env = some next) :
    ∃ d, next.2 = env.2+d ∧ d*e.wordWidth.byteWidth ≤ mass e.wordWidth s.relocs (off+start*e.wordWidth.byteWidth) (vs.length*e.wordWidth.byteWidth) := by
  induction vs generalizing start env with
  | nil => cases run; exact ⟨0,rfl,by rw [Nat.zero_mul]; exact Nat.zero_le _⟩
  | cons v vs ih =>
    rw [List.zipIdx_cons,List.foldlM_cons] at run
    obtain ⟨_,head,tail⟩ := option_bind_some run
    obtain ⟨d,h1,le⟩ := slot_count ch head
    obtain ⟨n,h2,bound⟩ := ih tail
    refine ⟨d+n,by rw [h2,h1,Nat.add_assoc],?_⟩
    rw [List.length_cons,Nat.succ_mul,Nat.add_comm (vs.length*e.wordWidth.byteWidth),mass_add,Nat.add_mul]
    rw [Nat.succ_mul,← Nat.add_assoc] at bound
    exact Nat.add_le_add le bound

private theorem slot_count_le {pd : PackDecl} {a : PackArm}
    (valid : validArm e pd a = true) : a.valTypes.length ≤ pd.slotCount := by
  unfold validArm at valid
  obtain ⟨_,run⟩ := present valid
  obtain ⟨_,g,_⟩ := option_bind_some run
  have h := guarded g
  simp only [Bool.and_eq_true,decide_eq_true_iff] at h
  exact h.1.1.1.2

theorem pack_valid (idx : index p = some e) (pk : packsOK e = true)
    {k pd} (decl : e.packIndex.get k = some pd) :
    packShape e pd = true ∧ ∀ a ∈ pd.arms, validArm e pd a = true := by
  have inv := index_sound idx
  have m := (Table.make_get_mem inv.packs _ _).mp decl
  rw [← inv.prog] at m
  have ok := all_mem ((Bool.and_eq_true _ _).mp pk).1 _ m
  obtain ⟨shape,arms⟩ := (Bool.and_eq_true _ _).mp ok
  exact ⟨shape,all_mem arms⟩

theorem pack_storage {k ps reps pd}
    (idx : index p = some e) (decl : e.packIndex.get k = some pd)
    (v : validElem e (.pack k ps reps : ElemTy DeclPool) = true) :
    ∃ known, StorageSpec pd known reps := by
  rw [validElem,decl] at v
  have rows := ((Bool.and_eq_true _ _).mp v).2
  cases g : e.reps.get k <;> rw [g] at rows
  · cases rows
  obtain ⟨known,spec⟩ := Storage.row_spec idx ((index_packs idx _).symm.trans decl) g
  have eq := of_decide_eq_true rows
  rw [← eq]; exact ⟨known,spec⟩

theorem Packed.mass_le {off k used pd a env} (ch : Checked e s al stride rs)
    (pk : Packed e ⟨s.bytes.toArray,rs⟩ off k used pd a env)
    (valid : validArm e pd a = true) : used*e.wordWidth.byteWidth ≤ mass e.wordWidth s.relocs off (pd.slotCount*e.wordWidth.byteWidth) := by
  obtain ⟨d,eq,le⟩ := slots_mass ch pk.slots
  change used = 0+d at eq
  rw [Nat.zero_add] at eq
  rw [eq]
  rw [Nat.zero_mul,Nat.add_zero] at le
  exact Nat.le_trans le (Nat.sub_le_sub_right
    (mono e.wordWidth (Nat.add_le_add_left (Nat.mul_le_mul_right _ (slot_count_le valid)) _) _) _)

theorem fields_mass {cl : ContainerLayout} {fs : List FieldLayout} {spans : List Interval}
    {f : FieldLayout → Option Nat} {acc total off}
    (len : spans.length = fs.length)
    (points : ∀ (i : Nat) x, fs[i]? = some x → ∃ z, spans[i]? = some z ∧ FieldAt e cl x z)
    (run : fs.foldlM (fun n x => do return n + (← f x)) acc = some total)
    (le : ∀ x ∈ fs, ∀ n u, FieldAt e cl x (x.off,n) → f x = some u →
      u*e.wordWidth.byteWidth ≤ mass e.wordWidth s.relocs (off+x.off) n) :
    total*e.wordWidth.byteWidth ≤ acc*e.wordWidth.byteWidth + sumMass e.wordWidth s.relocs off spans ∧
    (total*e.wordWidth.byteWidth = acc*e.wordWidth.byteWidth + sumMass e.wordWidth s.relocs off spans →
      ∀ x ∈ fs, ∃ n u, FieldAt e cl x (x.off,n) ∧ f x = some u ∧
        u*e.wordWidth.byteWidth = mass e.wordWidth s.relocs (off+x.off) n) := by
  induction fs generalizing spans acc with
  | nil =>
    cases spans <;> cases len
    cases run
    exact ⟨Nat.le_refl _,fun _ _ m => nomatch m⟩
  | cons x xs ih =>
    cases spans with
    | nil => cases len
    | cons z zs =>
      obtain ⟨j,n⟩ := z
      obtain ⟨_,g,field⟩ := points 0 x rfl
      cases g
      have eq : j = x.off := field.offset
      subst j
      rw [List.foldlM_cons] at run
      obtain ⟨_,head,tail⟩ := option_bind_some run
      obtain ⟨u,gu,res⟩ := option_bind_some head
      cases res
      have bound := le x (.head _) n u field gu
      obtain ⟨upper,full⟩ := ih (Nat.succ.inj len) (fun i => points (i+1)) tail
        (fun y m => le y (.tail _ m))
      rw [Nat.add_mul,Nat.add_assoc] at upper full
      rw [sumMass]
      have big := Nat.add_le_add_left (Nat.add_le_add_right bound (sumMass e.wordWidth s.relocs off zs)) (acc*e.wordWidth.byteWidth)
      refine ⟨Nat.le_trans upper big,?_⟩
      intro exactTotal y mem
      have mid := Nat.le_antisymm upper (Nat.le_trans big (Nat.le_of_eq exactTotal.symm))
      rcases List.mem_cons.mp mem with rfl | m
      · exact ⟨n,u,field,gu,Nat.add_right_cancel (Nat.add_left_cancel (mid.symm.trans exactTotal))⟩
      exact full mid y m

def fieldTy (ps : List DeclPool) (f : FieldLayout) :=
  f.ty.mapPool fun r => (r.inst .static ps).getD .static

/-- Exact accounting at aggregates propagates to every selected child. -/
inductive Accounted (e : Env) (s : StaticDecl) (img : Image) :
    Nat → ElemTy DeclPool → Prop where
  | bits {off r a} : Accounted e s img off (.bits r a)
  | pack {off k ps} {reps : List SlotRep} {used} : staticPack e img off k = some used →
    used*e.wordWidth.byteWidth = mass e.wordWidth s.relocs off (reps.length*e.wordWidth.byteWidth) →
    Accounted e s img off (.pack k ps reps)
  | data {off t ps cl a} : e.layouts.get t = some cl →
    listGet cl.arms (selected e.wordWidth img off cl.disc) = some a →
    (let d := discRange e.wordWidth cl.disc (selected e.wordWidth img off cl.disc)
     mass e.wordWidth s.relocs (off+d.1) d.2 = 0) →
    (∀ f ∈ a.fields, Accounted e s img (off+f.off) (fieldTy ps f)) →
    Accounted e s img off (.data t ps)

private theorem data_mass {off cl t ps used a fuel}
    (geo : geometry e cl a (selected e.wordWidth ⟨s.bytes.toArray,rs⟩ off cl.disc) = true)
    (decl : e.layouts.get t = some cl)
    (arm : listGet cl.arms (selected e.wordWidth ⟨s.bytes.toArray,rs⟩ off cl.disc) = some a)
    (run : a.fields.foldlM (fun acc f => do
      return acc + (← staticElement e ⟨s.bytes.toArray,rs⟩ fuel (off+f.off) (fieldTy ps f))) 0 = some used)
    (ih : ∀ {i ty n u}, validElem e ty = true → e.sizeOfElem ty = some n →
      staticElement e ⟨s.bytes.toArray,rs⟩ fuel i ty = some u →
      u*e.wordWidth.byteWidth ≤ mass e.wordWidth s.relocs i n ∧
        (u*e.wordWidth.byteWidth = mass e.wordWidth s.relocs i n → Accounted e s ⟨s.bytes.toArray,rs⟩ i ty)) :
    used*e.wordWidth.byteWidth ≤ mass e.wordWidth s.relocs off cl.byteSize ∧
    (used*e.wordWidth.byteWidth = mass e.wordWidth s.relocs off cl.byteSize →
      Accounted e s ⟨s.bytes.toArray,rs⟩ off (.data t ps)) := by
  obtain ⟨spans,len,points,part⟩ := geometry_sound geo
  have inv := fields_mass (s := s) (off := off)
    (f := fun f => staticElement e ⟨s.bytes.toArray,rs⟩ fuel (off+f.off) (fieldTy ps f))
    len points run (fun x _ n u atX g =>
      let pair := mapped_elem (f := fun r => (r.inst .static ps).getD .static) atX.valid atX.size
      (ih pair.1 pair.2 g).1)
  rw [Nat.zero_mul,Nat.zero_add] at inv
  rw [sum_partition e.wordWidth part]
  refine ⟨Nat.le_trans inv.1 (Nat.le_add_right _ _),?_⟩
  intro eq
  have both := sum_eq inv.1 (Nat.zero_le _) eq
  refine .data decl arm (Nat.eq_zero_of_add_eq_zero_left both.2.symm) ?_
  intro f m
  obtain ⟨n,u,atF,g,exactUse⟩ := inv.2 both.1 f m
  have pair := mapped_elem (f := fun r => (r.inst .static ps).getD .static) atF.valid atF.size
  exact (ih pair.1 pair.2 g).2 exactUse

theorem element_mass (idx : index p = some e) (sc : schemaOK e = true)
    (pk : packsOK e = true) (ch : Checked e s al stride rs)
    {fuel off t n u} (v : validElem e t = true) (size : e.sizeOfElem t = some n)
    (run : staticElement e ⟨s.bytes.toArray,rs⟩ fuel off t = some u) :
    u*e.wordWidth.byteWidth ≤ mass e.wordWidth s.relocs off n ∧
    (u*e.wordWidth.byteWidth = mass e.wordWidth s.relocs off n → Accounted e s ⟨s.bytes.toArray,rs⟩ off t) := by
  induction fuel generalizing off t n u with
  | zero | succ =>
    cases t with
    | bits =>
      cases run; exact ⟨by rw [Nat.zero_mul]; exact Nat.zero_le _,fun _ => .bits⟩
    | pack k ps reps =>
      cases size
      rw [staticElement] at run
      obtain ⟨pd,a,_,pack⟩ := packed run
      obtain ⟨_,spec⟩ := pack_storage idx pack.decl v
      have arm := pack.arm
      rw [listGet_eq] at arm
      have valid := (pack_valid idx pk pack.decl).2 _ (List.mem_of_getElem? arm)
      exact ⟨by rw [spec.count]; exact pack.mass_le ch valid,.pack run⟩
    | data k ps =>
      first
      | cases run
      | rename_i fuel ih
        rw [staticElement] at run
        obtain ⟨cl,get,s1⟩ := option_bind_some run
        obtain ⟨a,ga,fields⟩ := option_bind_some s1
        rw [Env.sizeOfElem,get] at size
        cases size
        exact data_mass (ps := ps) (fuel := fuel)
          (layout_arm (layout_of_get idx sc get) ga).1 get ga fields ih

theorem all_elements (idx : index p = some e) (sc : schemaOK e = true)
    (pk : packsOK e = true) (ch : Checked e s al stride rs) {fuel j acc used}
    (run : staticArray e ⟨s.bytes.toArray,rs⟩ s.elemTy stride fuel (j*stride) acc = some used) :
    used*e.wordWidth.byteWidth ≤ acc*e.wordWidth.byteWidth + mass e.wordWidth s.relocs (j*stride) (fuel*stride) ∧
    (used*e.wordWidth.byteWidth = acc*e.wordWidth.byteWidth + mass e.wordWidth s.relocs (j*stride) (fuel*stride) →
      ∀ k, j ≤ k → k < j+fuel → Accounted e s ⟨s.bytes.toArray,rs⟩ (k*stride) s.elemTy) := by
  induction fuel generalizing j acc with
  | zero =>
    cases run
    exact ⟨Nat.le_add_right _ _,fun _ _ le lt => False.elim (Nat.not_lt_of_ge le lt)⟩
  | succ n ih =>
    rw [staticArray] at run
    obtain ⟨u,head,tail⟩ := option_bind_some run
    obtain ⟨le,full⟩ := element_mass idx sc pk ch ch.valid ch.size head
    rw [← Nat.succ_mul] at tail
    obtain ⟨upper,rest⟩ := ih tail
    rw [Nat.add_mul,Nat.add_assoc,Nat.succ_mul] at upper rest
    rw [Nat.succ_mul,Nat.add_comm (n*stride),mass_add]
    have big := Nat.add_le_add_left
      (Nat.add_le_add_right le (mass e.wordWidth s.relocs (j*stride+stride) (n*stride))) (acc*e.wordWidth.byteWidth)
    refine ⟨Nat.le_trans upper big,?_⟩
    intro eq k lo hi
    have mid := Nat.le_antisymm upper (Nat.le_trans big (Nat.le_of_eq eq.symm))
    cases Nat.eq_or_lt_of_le lo with
    | inl same =>
      subst k
      exact full (Nat.add_right_cancel (Nat.add_left_cancel (mid.symm.trans eq)))
    | inr lt => exact rest mid k lt (by rw [Nat.succ_add]; exact hi)

theorem Site.accounted (idx : index p = some e) (sc : schemaOK e = true)
    (pk : packsOK e = true) (ch : Checked e s al stride rs)
    {off t} (site : Site e ⟨s.bytes.toArray,rs⟩ s stride off t) :
    Accounted e s ⟨s.bytes.toArray,rs⟩ off t := by
  induction site with
  | @root j lt =>
    have inv := (all_elements idx sc pk ch (j := 0) (acc := 0) (fuel := s.bytes.length/stride)
      (used := s.relocs.length) (by rw [Nat.zero_mul]; exact ch.array)).2
    rw [Nat.zero_mul,Nat.zero_mul,Nat.zero_add,Nat.zero_add,
      Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero ch.whole),
      mass_total e.wordWidth (fun r m => (ch.offsets r m).2)] at inv
    exact inv rfl j (Nat.zero_le _) lt
  | field _ get arm mem ih =>
    cases ih with
    | data g a _ children =>
      rw [get] at g; cases g
      rw [arm] at a; cases a
      exact children _ mem

private theorem data_align {cl : ContainerLayout} (ok : layout e cl = true) :
    cl.align ∣ cl.byteSize := by
  obtain ⟨base,_⟩ := (Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp ok).1
  exact Nat.dvd_of_mod_eq_zero (Nat.beq_eq.mp ((Bool.and_eq_true _ _).mp base).2)

private theorem Site.aligned (idx : index p = some e) (sc : schemaOK e = true)
    (ch : Checked e s al stride rs) {off ty}
    (site : Site e ⟨s.bytes.toArray,rs⟩ s stride off ty) :
    ∀ t ps cl, ty = .data t ps → e.layouts.get t = some cl → cl.align ∣ off := by
  induction site with
  | root =>
    intro t ps cl eq get
    have size := ch.size
    rw [eq,Env.sizeOfElem,get] at size
    cases size
    exact Nat.dvd_trans (data_align (layout_of_get idx sc get)) (Nat.dvd_mul_left _ _)
  | @field off t ps cl a f _ get arm mem ih =>
    intro u us layout' eq decl
    obtain ⟨_,atF,_⟩ := geomField (layout_arm (layout_of_get idx sc get) arm).1 mem
    obtain ⟨n,align,_,divides,aligned⟩ := atF.aligned
    cases g : f.ty <;> rw [g] at eq <;> cases eq
    rw [g,Env.alignOfElem,decl] at align
    cases align
    exact Nat.dvd_add (Nat.dvd_trans (Nat.dvd_of_mod_eq_zero divides) (ih _ _ _ rfl get))
      (Nat.dvd_of_mod_eq_zero aligned)

theorem disc_bound {cl : ContainerLayout} {off n}
    (ok : layout e cl = true) (d : discRange e.wordWidth cl.disc 0 = (off,n)) (pos : n ≠ 0)
    (hasArm : 0 < cl.arms.length) :
    off+n ≤ cl.byteSize ∧ n ∣ off ∧ n ∣ cl.align := by
  have g : listGet cl.arms 0 = some cl.arms[0] := by
    rw [listGet_eq,List.getElem?_eq_getElem hasArm]
  obtain ⟨geo,aligned⟩ := layout_arm ok g
  obtain ⟨_,_,_,_,perm,tile⟩ := geometry_sound geo
  have m : (off,n) ∈ discPieces (discRange e.wordWidth cl.disc 0) := by
    rw [d,discPieces,ite_eq_right pos]
    exact .head _
  have bound := tile.bounds.2 _ (perm.mem_iff.mp
    (List.mem_append.mpr (.inr (List.mem_append.mpr (.inr m)))))
  obtain ⟨x,y⟩ := aligned _ _ d pos
  exact ⟨bound.2.2,Nat.dvd_of_mod_eq_zero x,Nat.dvd_of_mod_eq_zero y⟩

private theorem resolved_addr {r i addr} (wf : h.wellFormed ww = true)
    (run : resolve ww h r = some (i,addr)) : 0 < addr ∧ addr < ww.maxAddr := by
  cases r with
  | fnPtr =>
    rw [resolve] at run
    obtain ⟨_,_,s1⟩ := option_bind_some run
    obtain ⟨_,g,s2⟩ := option_bind_some s1
    cases s2
    have z := guarded g
    simp only [Bool.and_eq_true,decide_eq_true_iff] at z
    exact z
  | staticPtr =>
    rw [resolve] at run
    obtain ⟨_,_,s1⟩ := option_bind_some run
    obtain ⟨_,get,s2⟩ := option_bind_some s1
    obtain ⟨_,g,s3⟩ := option_bind_some s2
    cases s3
    exact ⟨Nat.lt_of_lt_of_le (block_geometry wf get).2.1 (Nat.le_add_right _ _),
      of_decide_eq_true ((Bool.and_eq_true _ _).mp (guarded g)).2⟩

private theorem niche_bytes {i} (ch : Checked e s al stride rs) (bl : Block e.wordWidth h s l b bs)
    (wf : h.wellFormed e.wordWidth = true) (le : i+e.wordWidth.byteWidth ≤ s.bytes.length) (align : e.wordWidth.byteWidth ∣ i) :
    (if decodeBytesNat ((bs.drop i).take e.wordWidth.byteWidth) = 0 then 0 else 1) =
    (if Image.num ⟨s.bytes.toArray,rs⟩ i e.wordWidth.byteWidth != 0 || (rs.get i).isSome then 1 else 0) := by
  cases hit : rs.get i with
  | some r =>
    obtain ⟨m,eq⟩ := ch.reloc hit
    obtain ⟨addr,g,bytes⟩ := bl.image.written m
    obtain ⟨pos,hi⟩ := resolved_addr wf g
    rw [eq] at bytes
    rw [bytes,decodeBytesNat_encodeBytesNat,Nat.mod_eq_of_lt (show addr < 256^e.wordWidth.byteWidth from hi),
      ite_eq_right (Nat.ne_of_gt pos)]
    simp only [Option.isSome_some,Bool.or_true,↓reduceIte]
  | none =>
    have sep : ∀ r ∈ s.relocs, i+e.wordWidth.byteWidth ≤ atReloc r ∨ atReloc r+e.wordWidth.byteWidth ≤ i := by
      intro r m
      have al' := Nat.dvd_of_mod_eq_zero (ch.offsets r m).1
      cases Nat.lt_trichotomy i (atReloc r) with
      | inl lt =>
        left
        rw [Nat.add_comm]
        exact Nat.add_le_of_le_sub (Nat.le_of_lt lt)
          (Nat.le_of_dvd (Nat.sub_pos_of_lt lt) (Nat.dvd_sub al' align))
      | inr rem =>
        cases rem with
        | inl eq =>
          have get := (Table.make_get_mem ch.table _ _).mpr
            (mem_map_of_mem (fun z => (atReloc z,z)) m)
          rw [eq] at hit
          rw [hit] at get; cases get
        | inr lt =>
          right
          rw [Nat.add_comm]
          exact Nat.add_le_of_le_sub (Nat.le_of_lt lt)
            (Nat.le_of_dvd (Nat.sub_pos_of_lt lt) (Nat.dvd_sub align al'))
    rw [bl.image.untouched sep,image_num rs le]
    generalize decodeBytesNat _ = n
    cases n <;> rfl

theorem Site.disc (idx : index p = some e) (sc : schemaOK e = true) (pk : packsOK e = true)
    (ch : Checked e s al stride rs) (bl : Block e.wordWidth h s l b bs) (wf : h.wellFormed e.wordWidth = true)
    {t ps off cl} (site : Site e ⟨s.bytes.toArray,rs⟩ s stride off (.data t ps))
    (get : e.layouts.get t = some cl) (bound : off+cl.byteSize ≤ bs.length) :
    h.discArm e.wordWidth l off cl.disc = some (selected e.wordWidth ⟨s.bytes.toArray,rs⟩ off cl.disc) := by
  have layoutOk := layout_of_get idx sc get
  have align := site.aligned idx sc ch _ _ _ rfl get
  rw [bl.image.length] at bound
  cases site.accounted idx sc pk ch with
  | data decl ga d _ =>
    rw [get] at decl; cases decl
    have pos : 0 < cl.arms.length := by
      cases g : cl.arms with
      | nil => rw [g] at ga; cases ga
      | cons => exact Nat.zero_lt_succ _
    cases hd : cl.disc with
    | unit => rfl
    | tag j w =>
      have dr : discRange e.wordWidth cl.disc 0 = (j,w.byteWidth) := by rw [hd]; rfl
      have le := (disc_bound layoutOk dr (Nat.ne_of_gt w.byteWidth_pos) pos).1
      have endLe : off+j+w.byteWidth ≤ s.bytes.length := by
        rw [Nat.add_assoc]; exact Nat.le_trans (Nat.add_le_add_left le _) bound
      rw [hd] at d
      have eq := clear_bytes (rs := rs) bl endLe w.byteWidth_pos d
      rw [RawHeap.discArm,bl.read wf endLe,Option.map_some,eq]; rfl
    | nicheZero j =>
      have dr : discRange e.wordWidth cl.disc 0 = (j,e.wordWidth.byteWidth) := by rw [hd]; rfl
      obtain ⟨le,aj,ac⟩ := disc_bound layoutOk dr (Nat.ne_of_gt e.wordWidth.byteWidth_pos) pos
      have endLe : off+j+e.wordWidth.byteWidth ≤ s.bytes.length := by
        rw [Nat.add_assoc]; exact Nat.le_trans (Nat.add_le_add_left le _) bound
      have eq := niche_bytes ch bl wf endLe (Nat.dvd_add (Nat.dvd_trans ac align) aj)
      rw [RawHeap.discArm,bl.read wf endLe]
      exact congrArg some eq

/-! ### Recovering static payloads and existential positions -/

/-- A successful position binding can only fill a previously absent
base variable or agree with its old value. -/
def Extends (x y : Table Nat) := ∀ k v, x.get k = some v → y.get k = some v

def Reflects (x : Table Nat) (m : SortedMap Nat Nat) := ∀ k, x.get k = m.find? k

private theorem Extends.trans {x y z} (a : Extends x y) (b : Extends y z) : Extends x z :=
  fun k v g => b k v (a k v g)

private theorem Extends.eval {x y p n} (a : Extends x y) (g : pos x p = some n) :
    pos y p = some n := by
  unfold pos at *
  cases get : x.get p.baseVar <;> rw [get] at g
  · cases g
  rw [a _ _ get]; exact g

theorem bindPos_sound {x y t n} (g : bindPos x t n = some y) :
    Extends x y ∧ pos y t = some n ∧
    ∀ m, Reflects x m → ∃ m', Reflects y m' := by
  obtain ⟨_,hg,res⟩ := option_bind_some g
  cases res
  obtain ⟨le,agree⟩ := (Bool.and_eq_true _ _).mp (guarded hg)
  refine ⟨?_,?_,?_⟩
  · intro j v hit
    by_cases same : j = t.baseVar
    · subst j
      rw [hit] at agree
      rw [Table.get_put_same,← Nat.beq_eq.mp agree,Nat.add_sub_cancel]
    rw [Table.get_put_ne _ _ same]; exact hit
  · rw [pos,Table.get_put_same,Option.map_some,Nat.sub_add_cancel (of_decide_eq_true le)]
  intro m r
  refine ⟨m.insert t.baseVar (n-t.delta),?_⟩
  intro k
  by_cases same : k = t.baseVar
  · subst k; rw [Table.get_put_same,SortedMap.find?_insert_same]
  rw [Table.get_put_ne _ _ same,SortedMap.find?_insert_ne _ _ same,r]

private theorem slot_ext {a env next img base v i}
    (ok : staticSlot e img base a env (v,i) = some next) :
    Extends env.1 next.1 ∧ ∀ m, Reflects env.1 m → ∃ m', Reflects next.1 m' := by
  unfold staticSlot at ok
  dsimp only at ok
  split at ok
  all_goals
    first
    | cases ok
    | obtain ⟨_,_,endStep⟩ := option_bind_some ok
      cases endStep
    | obtain ⟨_,_,s1⟩ := option_bind_some ok
      split at s1
      · obtain ⟨_,_,s2⟩ := option_bind_some s1
        obtain ⟨_,_,s3⟩ := option_bind_some s2
        first
        | cases s3; exact ⟨fun _ _ g => g,fun m r => ⟨m,r⟩⟩
        | obtain ⟨_,_,s4⟩ := option_bind_some s3
          obtain ⟨_,_,s5⟩ := option_bind_some s4
          obtain ⟨_,_,s6⟩ := option_bind_some s5
          obtain ⟨_,_,s7⟩ := option_bind_some s6
          obtain ⟨_,lo,s8⟩ := option_bind_some s7
          obtain ⟨_,hi,s9⟩ := option_bind_some s8
          cases s9
          obtain ⟨a,_,af⟩ := bindPos_sound lo
          obtain ⟨b,_,bf⟩ := bindPos_sound hi
          exact ⟨a.trans b,fun m r => by obtain ⟨_,mf⟩ := af m r; exact bf _ mf⟩
      · cases s1
  all_goals exact ⟨fun _ _ g => g,fun m r => ⟨m,r⟩⟩

private theorem slots_ext {a env next img base} {xs : List (ValTy PackPool × Nat)}
    (ok : xs.foldlM (staticSlot e img base a) env = some next) :
    Extends env.1 next.1 ∧ ∀ m, Reflects env.1 m → ∃ m', Reflects next.1 m' := by
  induction xs generalizing env with
  | nil => cases ok; exact ⟨fun _ _ g => g,fun m r => ⟨m,r⟩⟩
  | cons x xs ih =>
    rw [List.foldlM_cons] at ok
    obtain ⟨_,head,tail⟩ := option_bind_some ok
    obtain ⟨u,uf⟩ := slot_ext head
    obtain ⟨v,vf⟩ := ih tail
    exact ⟨u.trans v,fun m r => by obtain ⟨_,mf⟩ := uf m r; exact vf _ mf⟩

theorem slot_at {a off start env next} {vs : List (ValTy PackPool)}
    (ch : Checked e s al stride rs)
    (run : (vs.zipIdx start).foldlM (staticSlot e ⟨s.bytes.toArray,rs⟩ off a) env = some next)
    (exactMass : next.2*e.wordWidth.byteWidth = env.2*e.wordWidth.byteWidth + mass e.wordWidth s.relocs (off+start*e.wordWidth.byteWidth) (vs.length*e.wordWidth.byteWidth))
    {v i} (mem : (v,i) ∈ vs.zipIdx start) :
    ∃ x y, staticSlot e ⟨s.bytes.toArray,rs⟩ off a x (v,i) = some y ∧ Extends y.1 next.1 ∧
      y.2*e.wordWidth.byteWidth = x.2*e.wordWidth.byteWidth + mass e.wordWidth s.relocs (off+i*e.wordWidth.byteWidth) e.wordWidth.byteWidth := by
  induction vs generalizing env start with
  | nil => cases mem
  | cons w ws ih =>
    rw [List.zipIdx_cons,List.foldlM_cons] at run
    obtain ⟨z,head,tail⟩ := option_bind_some run
    obtain ⟨d,h1,le⟩ := slot_count ch head
    obtain ⟨n,h2,bound⟩ := slots_mass ch tail
    rw [h2,h1,Nat.add_mul,Nat.add_mul,Nat.add_assoc,List.length_cons,Nat.succ_mul,
      Nat.add_comm (ws.length*e.wordWidth.byteWidth),mass_add] at exactMass
    rw [Nat.succ_mul,← Nat.add_assoc] at bound
    obtain ⟨u,v⟩ := sum_eq le bound (Nat.add_left_cancel exactMass)
    rw [List.zipIdx_cons] at mem
    rcases List.mem_cons.mp mem with eq | m
    · cases eq
      exact ⟨env,z,head,(slots_ext tail).1,by rw [h1,Nat.add_mul,u]⟩
    exact ih tail (by rw [h2,Nat.add_mul,v,Nat.succ_mul,← Nat.add_assoc]) m

theorem Reflects.eval {env : Table Nat} {i : Inst} (ref : Reflects env i.pos) (x) :
    i.evalPos x = pos env x := by
  rw [pos,ref,Inst.evalPos]
  cases i.pos.find? x.baseVar <;> rfl

private theorem zero_witness {v : ValTy PackPool} {src n env} {i : Inst}
    (f : PackPool → PoolRef) (zero : v.isZeroSlot = true)
    (valid : validV e src (v.mapPool (armRef n)) = true)
    (ref : Reflects env i.pos) (ok : validStaticRange p.wordWidth env v 0 = true) :
    ValSat p h [] i (v.mapPool f) .zeroSlot := by
  unfold validStaticRange at ok
  obtain ⟨_,run⟩ := present ok
  cases v <;> try cases zero
  case align => cases run
  all_goals
    obtain ⟨x,g,s1⟩ := option_bind_some run
    obtain ⟨y,hg,s2⟩ := option_bind_some s1
    rw [← ref.eval] at g hg
  case eqPos =>
    cases Nat.beq_eq.mp (guarded s2)
    exact ⟨_,g,hg⟩
  case ltPos => exact ⟨_,_,g,hg,guarded s2⟩
  case isOne n _ _ =>
    have nz : (n != 0) = true := ((Bool.and_eq_true _ _).mp valid).2
    have pos : 0 < n := Nat.pos_of_ne_zero (by intro eq; subst n; cases nz)
    obtain ⟨eq,lt⟩ := (Bool.and_eq_true _ _).mp (guarded s2)
    have hlt : y < p.wordWidth.maxAddr := of_decide_eq_true lt
    rw [← Nat.beq_eq.mp eq] at hg hlt
    exact ⟨_,g,by rw [Nat.mul_one]; exact hg,pos,by rw [Nat.mul_one]; exact hlt⟩

private theorem steps {x y n k : Nat} (le : x+n*k ≤ y) (m : (y-x)%k = 0) :
    ∃ j, y = x+k*j := by
  refine ⟨(y-x)/k,?_⟩
  rw [Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero m),
    Nat.add_sub_of_le (Nat.le_trans (Nat.le_add_right _ _) le)]

private theorem word_range {v : ValTy PackPool} {src ar env} {i : Inst} {w : UInt64}
    (f : PackPool → PoolRef)
    (valid : validV e src (v.mapPool (armRef ar)) = true)
    (ref : Reflects env i.pos) (ok : validStaticRange p.wordWidth env v w.toNat = true)
    (kind : match v with | .len .. | .idx .. | .cut .. => True | _ => False) :
    ValSat p h [] i (v.mapPool f) (.word w) := by
  unfold validStaticRange at ok
  obtain ⟨_,run⟩ := present ok
  cases v <;> first | contradiction | skip
  all_goals
    rename_i k l u
    have nz : (k != 0) = true := ((Bool.and_eq_true _ _).mp valid).2
    have pos : 0 < k := Nat.pos_of_ne_zero (by intro eq; subst k; cases nz)
    obtain ⟨x,g,s1⟩ := option_bind_some run
    obtain ⟨y,hg,s2⟩ := option_bind_some s1
    rw [← ref.eval] at g hg
  case len =>
    obtain ⟨eq,lt⟩ := (Bool.and_eq_true _ _).mp (guarded s2)
    have hlt : y < p.wordWidth.maxAddr := of_decide_eq_true lt
    rw [← Nat.beq_eq.mp eq,Nat.mul_comm] at hg hlt
    exact ⟨_,g,hg,pos,hlt⟩
  case idx =>
    obtain ⟨lm,m⟩ := (Bool.and_eq_true _ _).mp (guarded s2)
    obtain ⟨lt,ylt⟩ := (Bool.and_eq_true _ _).mp lm
    have bound := of_decide_eq_true lt
    have hlt : y < p.wordWidth.maxAddr := of_decide_eq_true ylt
    obtain ⟨j,eq⟩ := steps (Nat.le_of_lt bound) (Nat.beq_eq.mp m)
    rw [eq] at hg bound hlt
    rw [Nat.mul_comm] at bound
    exact ⟨j,⟨_,g,hg,pos,hlt⟩,Nat.lt_of_not_ge fun ge =>
      Nat.not_le_of_lt (Nat.lt_of_add_lt_add_left bound) (Nat.mul_le_mul_left _ ge)⟩
  case cut =>
    obtain ⟨lm,m⟩ := (Bool.and_eq_true _ _).mp (guarded s2)
    obtain ⟨le,ylt⟩ := (Bool.and_eq_true _ _).mp lm
    have bound := of_decide_eq_true le
    have hlt : y < p.wordWidth.maxAddr := of_decide_eq_true ylt
    obtain ⟨j,eq⟩ := steps bound (Nat.beq_eq.mp m)
    rw [eq] at hg bound hlt
    rw [Nat.mul_comm] at bound
    exact ⟨j,⟨_,g,hg,pos,hlt⟩,Nat.le_of_mul_le_mul_left (Nat.le_of_add_le_add_left bound) pos⟩

private theorem readWord {i} (bl : Block ww h s l b bs) (size : i+ww.byteWidth ≤ s.bytes.length)
    (clear : mass ww s.relocs i ww.byteWidth = 0) :
    ∃ w : UInt64, w.toNat = Image.num ⟨s.bytes.toArray,rs⟩ i ww.byteWidth ∧
      encodeWidth ww.intWidth w = (bs.drop i).take ww.byteWidth := by
  let bytes := (bs.drop i).take ww.byteWidth
  have len : bytes.length = ww.byteWidth := by
    apply List.length_take_of_le
    rw [List.length_drop,bl.image.length]
    exact Nat.le_sub_of_add_le' size
  have lt := decodeBytesNat_lt bytes
  rw [len] at lt
  have eq := uint64_toNat_ofNat_lt (n := decodeBytesNat bytes) (Nat.lt_of_lt_of_le lt ww.maxAddr_le_u64)
  refine ⟨_,eq.trans (clear_bytes bl size ww.byteWidth_pos clear),?_⟩
  rw [encodeWidth,eq]
  have enc := encodeBytesNat_decodeBytesNat bytes
  rw [len] at enc
  exact enc

private theorem slot_widen {r t v n} (w : Widens r t) (ok : h.slotWord ww r v = some n) :
    h.slotWord ww t v = some n := by
  rcases w with rfl | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact ok
  · cases v <;> try cases ok
    have bound := RawHeap.slotWord_bound ok
    rw [RawHeap.slotWord] at ok
    split at ok
    · cases ok
    cases ok; exact slotWord_plain bound
  · cases v with
    | ptr => exact ok
    | _ => cases ok

theorem loaded {i r} (ch : Checked e s al stride rs) (bl : Block e.wordWidth h s l b bs)
    (wf : h.wellFormed e.wordWidth = true) (get : rs.get i = some r) :
    ∃ addr, resolve e.wordWidth h r = some (i,addr) ∧ (UInt64.ofNat addr).toNat = addr ∧
      encodeWidth e.wordWidth.intWidth (UInt64.ofNat addr) = (bs.drop i).take e.wordWidth.byteWidth := by
  obtain ⟨mem,eq⟩ := ch.reloc get
  obtain ⟨addr,g,w⟩ := bl.image.written mem
  rw [eq] at g w
  have n := uint64_toNat_ofNat_lt (Nat.lt_of_lt_of_le (resolved_addr wf g).2 e.wordWidth.maxAddr_le_u64)
  exact ⟨_,g,n,by rw [encodeWidth,n,w]; rfl⟩

def StaticSlotOk (p : Prog) (h : RawHeap) (i : Inst) : V → RawVal → Prop
  | .ptr ty (.pool .static false) lo hi, .ptr loc off =>
    ∃ target stop stride, target ∈ p.statics ∧ h.staticLocs.lookup target.id = some loc ∧
      i.evalPos lo = some off ∧ i.evalPos hi = some stop ∧
      ty = target.elemTy.mapPool (fun _ => PoolRef.static) ∧
      (Static.resolved target.elemTy).byteSize? p.wordWidth p.schema = some stride ∧ 0 < stride ∧
      off % stride = 0 ∧ (stop - off) % stride = 0 ∧ stop ≤ target.bytes.length
  | .ptr .., _ | .closure .., _ | .packTag .., _ | .packSlot .., _ => False
  | _, _ => True

def StaticPackOk (p : Prog) (h : RawHeap) (en : PackEntry) (pd : PackDecl) (a : PackArm) : Prop :=
  pd.isCopy = true ∧ a.hiddenCaps = [] ∧
  ∀ j t x, listGet a.valTypes j = some t → listGet en.slotVals j = some x →
    StaticSlotOk p h en.armInst (t.mapPool en.ref) x

private theorem static_pool_list {ps : List DeclPool}
    (hall : ps.all (fun r => decide (r = .static)) = true)
    (f : PackPool → PoolRef) (fixed : f .static = .static) :
    (ps.map DeclPool.toPackPool).map f = ps.map (fun _ => PoolRef.static) := by
  induction ps with
  | nil => rfl
  | cons r rs ih =>
    rw [List.all_cons] at hall
    obtain ⟨hr,hrs⟩ := (Bool.and_eq_true _ _).mp hall
    have eq : r = .static := of_decide_eq_true hr
    subst eq
    rw [List.map_cons,List.map_cons,List.map_cons,ih hrs]
    change f .static :: _ = .static :: _
    rw [fixed]

private theorem static_elem_pools {t : StaticDecl} (ok : staticOK e t = true)
    (f : PackPool → PoolRef) (fixed : f .static = .static) :
    (t.elemTy.mapPool DeclPool.toPackPool).mapPool f =
      t.elemTy.mapPool (fun _ => PoolRef.static) := by
  unfold staticOK at ok
  obtain ⟨_,run⟩ := present ok
  obtain ⟨_,_,run⟩ := option_bind_some run
  cases ht : t.elemTy with
  | bits _ _ => rfl
  | data tid ps =>
    rw [ht] at run
    obtain ⟨_,g,_⟩ := option_bind_some run
    exact congrArg (fun qs => ElemTy.data tid qs) (static_pool_list (guarded g) f fixed)
  | pack pid ps reps =>
    rw [ht] at run
    obtain ⟨_,g,_⟩ := option_bind_some run
    exact congrArg (fun qs => ElemTy.pack pid qs reps) (static_pool_list (guarded g) f fixed)

private theorem elem_map_size {p : Prog} {P Q : Type} (g : P → Q) (t : ElemTy P) :
    (t.mapPool g).byteSize? p.wordWidth p.schema = t.byteSize? p.wordWidth p.schema := by
  cases t <;> rfl

private theorem ptr_slot {a off j x y env ty lo hi} {i : Inst}
    (f : PackPool → PoolRef) (fixed : f .static = .static)
    (idx : index p = some e) (allOk : p.statics.all (staticOK e) = true)
    (installed : h.staticsOk p = true)
    (wf : h.wellFormed p.wordWidth = true) (ch : Checked e s al stride rs) (bl : Block p.wordWidth h s l b bs)
    (run : staticSlot e ⟨s.bytes.toArray,rs⟩ off a x
      (.ptr ty (.pool .static false) lo hi,j) = some y)
    (ext : Extends y.1 env) (ref : Reflects env i.pos) :
    ∃ val w, ValSat p h [] i (.ptr (ty.mapPool f) (.pool .static false) lo hi) val ∧
      StaticSlotOk p h i (.ptr (ty.mapPool f) (.pool .static false) lo hi) val ∧
      h.slotWord p.wordWidth .ptr val = some w ∧ encodeWidth p.wordWidth.intWidth w = (bs.drop (off+j*p.wordWidth.byteWidth)).take p.wordWidth.byteWidth := by
  have same := (index_sound idx).prog
  subst p
  let p := e.toProg
  unfold staticSlot at run
  dsimp only at run
  obtain ⟨r,get,s1⟩ := option_bind_some run
  cases r with
  | fnPtr => cases s1
  | staticPtr _ sid k =>
    obtain ⟨t,tg,s2⟩ := option_bind_some s1
    obtain ⟨_,tyOk,s3⟩ := option_bind_some s2
    obtain ⟨u,au,s4⟩ := option_bind_some s3
    obtain ⟨d,sz,s5⟩ := option_bind_some s4
    obtain ⟨n,_,s6⟩ := option_bind_some s5
    obtain ⟨_,guardOK,s7⟩ := option_bind_some s6
    obtain ⟨_,gl,s8⟩ := option_bind_some s7
    obtain ⟨_,gh,s9⟩ := option_bind_some s8
    cases s9
    obtain ⟨_,mem,eq⟩ := mem_map_elim ((Table.make_get_mem (index_sound idx).statics _ _).mp tg)
    cases eq
    obtain ⟨loc,block',_,bb⟩ := block installed mem
    obtain ⟨addr,res,_,enc⟩ := loaded ch bl wf get
    rw [resolve,bb.loc] at res
    dsimp only [Option.bind,Bind.bind] at res
    rw [bb.get] at res
    obtain ⟨_,_,z⟩ := option_bind_some res
    cases z
    have checks := guarded guardOK
    simp only [Bool.and_eq_true,decide_eq_true_iff] at checks
    obtain ⟨⟨⟨⟨⟨⟨⟨_,div⟩,align⟩,dn⟩,kstep⟩,step⟩,pos⟩,le⟩ := checks
    have leLen : k + n ≤ t.bytes.length := le
    rw [← bb.size] at le
    have lt := Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right pos) le
    obtain ⟨w,word⟩ := ptrWord_exists wf bb.get ((block_geometry wf bb.get).2.2.2 bb.static) lt
    have tyEq : ty = t.elemTy.mapPool DeclPool.toPackPool := of_decide_eq_true (guarded tyOk)
    have hlo : i.evalPos lo = some k := by
      rw [ref.eval]; exact ((bindPos_sound gh).1.trans ext).eval (bindPos_sound gl).2.1
    have hhi : i.evalPos hi = some (k + n) := by
      rw [ref.eval]; exact ext.eval (bindPos_sound gh).2.1
    rw [index_alignOfElem idx] at au
    rw [index_sizeOfElem idx] at sz
    have dpos : 0 < d := Nat.pos_of_ne_zero (by intro eq; subst d; cases dn)
    have dsize : (Static.resolved t.elemTy).byteSize? p.wordWidth p.schema = some d := by
      rw [Static.resolved,elem_map_size]
      have eq1 : ty.byteSize? p.wordWidth p.schema = t.elemTy.byteSize? p.wordWidth p.schema := by
        rw [tyEq,elem_map_size]
      exact eq1.symm.trans sz
    refine ⟨.ptr loc k,w,?_,?_,word,?_⟩
    · refine ⟨_,_,u,d,bb.get,bb.static,hlo,hhi,Nat.le_add_right k n,le,?_,?_,?_,dpos,?_⟩
      · cases ty <;> exact au
      · rw [← bb.align] at div
        exact Nat.mod_eq_zero_of_dvd (Nat.dvd_add
          (Nat.dvd_trans (Nat.dvd_of_mod_eq_zero (Nat.beq_eq.mp div))
            (Nat.dvd_of_mod_eq_zero (block_aligned wf bb.get).1))
          (Nat.dvd_of_mod_eq_zero (Nat.beq_eq.mp align)))
      · cases ty <;> exact sz
      · rw [Nat.add_sub_cancel_left]; exact Nat.beq_eq.mp step
    · refine ⟨t,k+n,d,mem,bb.loc,hlo,hhi,?_,dsize,dpos,Nat.beq_eq.mp kstep,
        by rw [Nat.add_sub_cancel_left]; exact Nat.beq_eq.mp step,leLen⟩
      rw [tyEq]
      exact static_elem_pools (all_mem allOk t mem) f fixed
    unfold RawHeap.ptrWord at word
    rw [bb.get] at word
    dsimp only [Option.bind,Bind.bind] at word
    obtain ⟨_,_,z⟩ := option_bind_some word
    cases z; exact enc

private theorem slot_sound {a off j x y env v src ar known sl} {i : Inst}
    (f : PackPool → PoolRef) (fixed : f .static = .static)
    (idx : index p = some e) (allOk : p.statics.all (staticOK e) = true)
    (installed : h.staticsOk p = true)
    (wf : h.wellFormed p.wordWidth = true) (ch : Checked e s al stride rs) (bl : Block p.wordWidth h s l b bs)
    (run : staticSlot e ⟨s.bytes.toArray,rs⟩ off a x (v,j) = some y)
    (ext : Extends y.1 env) (ref : Reflects env i.pos)
    (total : y.2*p.wordWidth.byteWidth = x.2*p.wordWidth.byteWidth + mass p.wordWidth s.relocs (off+j*p.wordWidth.byteWidth) p.wordWidth.byteWidth)
    (valid : validV e src (v.mapPool (armRef ar)) = true)
    (range : validStaticRange p.wordWidth env v (Image.num ⟨s.bytes.toArray,rs⟩ (off+j*p.wordWidth.byteWidth) p.wordWidth.byteWidth) = true)
    (repr : slot known true a v = some sl) (le : off+j*p.wordWidth.byteWidth+p.wordWidth.byteWidth ≤ s.bytes.length) :
    ∃ val w, ValSat p h [] i (v.mapPool f) val ∧ StaticSlotOk p h i (v.mapPool f) val ∧
      h.slotWord p.wordWidth sl.rep val = some w ∧ encodeWidth p.wordWidth.intWidth w = (bs.drop (off+j*p.wordWidth.byteWidth)).take p.wordWidth.byteWidth := by
  have same := (index_sound idx).prog
  subst p
  let p := e.toProg
  have inv := run
  unfold staticSlot at run
  dsimp only at run
  split at run
  · obtain ⟨r,get,s1⟩ := option_bind_some run
    cases r with
    | staticPtr => cases s1
    | fnPtr =>
      obtain ⟨func,fg,s2⟩ := option_bind_some s1
      obtain ⟨_,hg,_⟩ := option_bind_some s2
      have fast := of_decide_eq_true ((Bool.and_eq_true _ _).mp (guarded hg)).1
      have sig := of_decide_eq_true ((Bool.and_eq_true _ _).mp (guarded hg)).2
      obtain ⟨_,_,eq⟩ := mem_map_elim ((Table.make_get_mem (index_sound idx).funcs _ _).mp fg)
      cases eq
      obtain ⟨addr,res,num,enc⟩ := loaded ch bl wf get
      have fit := (resolved_addr wf res).2
      rw [resolve] at res
      obtain ⟨_,code,rest⟩ := option_bind_some res
      obtain ⟨_,_,z⟩ := option_bind_some rest
      cases z
      cases repr
      exact ⟨.word _,_,⟨func,(index_functions idx _).symm.trans fg,fast,
        code.trans (congrArg some num.symm),(index_sigs idx _).symm.trans sig⟩,trivial,slotWord_plain (num.symm ▸ fit),enc⟩
  · rw [slot] at repr
    split at repr
    · cases repr
      have res := ptr_slot f fixed idx allOk installed wf ch bl inv ext ref
      rw [← fixed] at res
      exact res
    · cases repr
  all_goals
    first
    | cases run
    | obtain ⟨_,g,last⟩ := option_bind_some run
      cases last
  all_goals
    cases repr
    have clear := (Nat.add_left_cancel ((Nat.add_zero _).trans total)).symm
    obtain ⟨w,num,enc⟩ := readWord (rs := rs) bl le clear
    rw [← num] at range
    have bound := decodeBytesNat_lt ((bs.drop (off+j*e.wordWidth.byteWidth)).take e.wordWidth.byteWidth)
    rw [← enc,encodeWidth_length,encodeWidth,decodeBytesNat_encodeBytesNat] at bound
    have fit : w.toNat < e.wordWidth.maxAddr := by
      rw [num,← clear_bytes bl le e.wordWidth.byteWidth_pos clear,← enc,encodeWidth,decodeBytesNat_encodeBytesNat]
      exact bound
  · rename_i width _
    refine ⟨.word w,w,?_,trivial,slotWord_plain fit,enc⟩
    change w.toNat < 2 ^ width.bitWidth
    have check := guarded g
    rw [← num] at check
    exact of_decide_eq_true ((Bool.and_eq_true _ _).mp check).2
  · have nz := guarded g
    rw [← num] at nz
    have ne : w.toNat ≠ 0 := by intro eq; rw [eq] at nz; cases nz
    refine ⟨.word w,w,⟨ne,fit⟩,trivial,?_,enc⟩
    rw [RawHeap.slotWord,decide_eq_false (Nat.not_le_of_lt fit),Bool.or_false]
    rw [Bool.true_and,ite_eq_right (fun g : (w.toNat == 0) = true => ne (Nat.beq_eq.mp g))]
  all_goals exact ⟨.word w,_,word_range f valid ref range trivial,trivial,slotWord_plain fit,enc⟩

theorem take_sum (xs : List UInt8) (i j) :
    xs.take (i+j) = xs.take i ++ (xs.drop i).take j := by
  induction i generalizing xs with
  | zero => rw [Nat.zero_add,List.take_zero,List.drop_zero,List.nil_append]
  | succ i ih =>
    rw [Nat.succ_add]
    cases xs with
    | nil => rw [List.take_nil,List.take_nil,List.drop_nil,List.take_nil]; rfl
    | cons x xs => exact congrArg (List.cons x) (ih xs)

private theorem payload {i : Inst} {off} {ts : List V} {reps : List SlotRep}
    (len : ts.length ≤ reps.length)
    (ok : ∀ (j : Nat) r, reps[j]? = some r → ∃ val w,
      (match ts[j]? with
        | none => val = RawVal.word 0
        | some v => ValSat p h [] i v val ∧ StaticSlotOk p h i v val) ∧
      h.slotWord p.wordWidth r val = some w ∧ encodeWidth p.wordWidth.intWidth w = (bs.drop (off+j*p.wordWidth.byteWidth)).take p.wordWidth.byteWidth) :
    ∃ vs, vs.length = reps.length ∧ PayloadSat p h [] i ts vs ∧
      (∀ (j : Nat) v x, ts[j]? = some v → vs[j]? = some x → StaticSlotOk p h i v x) ∧
      h.slotBytes p.wordWidth reps vs = some ((bs.drop off).take (reps.length*p.wordWidth.byteWidth)) := by
  induction reps generalizing off ts with
  | nil =>
    cases ts with
    | nil => exact ⟨[],rfl,.nil,(fun _ _ _ h => nomatch h),by rw [List.length_nil,Nat.zero_mul]; rfl⟩
    | cons => cases len
  | cons r rs ih =>
    obtain ⟨x,w,sat,word,enc⟩ := ok 0 r rfl
    rw [Nat.zero_mul,Nat.add_zero] at enc
    have le : ts.tail.length ≤ rs.length := by
      cases ts with
      | nil => exact Nat.zero_le _
      | cons => exact Nat.le_of_succ_le_succ len
    obtain ⟨ys,sz,rest,slotOk,bytes⟩ := ih (off := off+p.wordWidth.byteWidth) le (by
      intro j t g
      have z := ok (j+1) t g
      rw [Nat.succ_mul,Nat.add_comm (j*p.wordWidth.byteWidth),← Nat.add_assoc] at z
      cases ts <;> exact z)
    refine ⟨x::ys,congrArg Nat.succ sz,?_,?_,?_⟩
    · cases ts with
      | nil => cases sat; exact .pad rest
      | cons => exact .cons sat.1 rest
    · intro j v val gv gx
      cases ts with
      | nil => cases gv
      | cons t ts =>
        cases j with
        | zero => cases gv; cases gx; exact sat.2
        | succ k => exact slotOk k v val gv gx
    rw [RawHeap.slotBytes,word,bytes,List.length_cons,Nat.succ_mul,Nat.add_comm (rs.length*p.wordWidth.byteWidth) p.wordWidth.byteWidth,
      take_sum,List.drop_drop,← enc]
    rfl

theorem range_mem {m n} (lt : m < n) : m ∈ List.range n := by
  induction n with
  | zero => cases lt
  | succ n ih =>
    rw [List.range_succ]
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ lt) with rfl | l
    · exact List.mem_append.mpr (.inr (.head _))
    exact List.mem_append.mpr (.inl (ih l))

theorem Packed.slot_mass {off k used pd a env} (ch : Checked e s al stride rs)
    (pack : Packed e ⟨s.bytes.toArray,rs⟩ off k used pd a env)
    (valid : validArm e pd a = true) (total : used*e.wordWidth.byteWidth = mass e.wordWidth s.relocs off (pd.slotCount*e.wordWidth.byteWidth)) :
    used*e.wordWidth.byteWidth = mass e.wordWidth s.relocs off (a.valTypes.length*e.wordWidth.byteWidth) ∧
    ∀ j, a.valTypes.length ≤ j → j < pd.slotCount → mass e.wordWidth s.relocs (off+j*e.wordWidth.byteWidth) e.wordWidth.byteWidth = 0 := by
  obtain ⟨d,eq,le⟩ := slots_mass ch pack.slots
  change used = 0+d at eq
  rw [Nat.zero_add] at eq
  rw [Nat.zero_mul,Nat.add_zero,← eq] at le
  have monotone {i j : Nat} (h : i ≤ j) :
      mass e.wordWidth s.relocs off (i*e.wordWidth.byteWidth) ≤ mass e.wordWidth s.relocs off (j*e.wordWidth.byteWidth) :=
    Nat.sub_le_sub_right (mono e.wordWidth (Nat.add_le_add_left (Nat.mul_le_mul_right _ h) _) _) _
  refine ⟨Nat.le_antisymm le (Nat.le_trans (monotone (slot_count_le valid)) (Nat.le_of_eq total.symm)),?_⟩
  intro j lo hi
  have both := Nat.le_trans (monotone hi) (Nat.le_trans (Nat.le_of_eq total.symm) (Nat.le_trans le (monotone lo)))
  rw [Nat.succ_mul,mass_add] at both
  exact Nat.eq_zero_of_le_zero (Nat.le_of_add_le_add_left both)

private theorem Packed.payload {off k used pd a env known reps} {i : Inst}
    (f : PackPool → PoolRef) (fixed : f .static = .static)
    (idx : index p = some e) (allOk : p.statics.all (staticOK e) = true)
    (installed : h.staticsOk p = true)
    (wf : h.wellFormed p.wordWidth = true) (ch : Checked e s al stride rs) (bl : Block p.wordWidth h s l b bs)
    (pack : Packed e ⟨s.bytes.toArray,rs⟩ off k used pd a env)
    (valid : validArm e pd a = true) (spec : StorageSpec pd known reps)
    (total : used*p.wordWidth.byteWidth = mass p.wordWidth s.relocs off (reps.length*p.wordWidth.byteWidth))
    (le : off+reps.length*p.wordWidth.byteWidth ≤ s.bytes.length) (ref : Reflects env i.pos) :
    ∃ vs, vs.length = reps.length ∧ PayloadSat p h [] i (a.valTypes.map (ValTy.mapPool f)) vs ∧
      (∀ (j : Nat) v x, listGet a.valTypes j = some v → listGet vs j = some x →
        StaticSlotOk p h i (v.mapPool f) x) ∧
      h.slotBytes p.wordWidth reps vs = some ((bs.drop off).take (reps.length*p.wordWidth.byteWidth)) := by
  have same := (index_sound idx).prog
  subst p
  let p := e.toProg
  rw [spec.count] at le total
  obtain ⟨usedMass,padMass⟩ := pack.slot_mass ch valid total
  obtain ⟨src,_,_,types⟩ := validArm_types valid
  have arm := pack.arm
  rw [listGet_eq] at arm
  obtain ⟨vs,len,pay,slots,bytes⟩ :=
    Static.payload (p := p) (h := h) (i := i) (bs := bs) (off := off)
      (ts := a.valTypes.map (ValTy.mapPool f)) (reps := reps)
      (by rw [List.length_map,spec.count]; exact slot_count_le valid) (by
        intro j r gr
        obtain ⟨hi,_⟩ := List.getElem?_eq_some_iff.mp gr
        have hi' : j < pd.slotCount := by rw [← spec.count]; exact hi
        have size : off+j*p.wordWidth.byteWidth+p.wordWidth.byteWidth ≤ s.bytes.length := by
          rw [Nat.add_assoc,← Nat.succ_mul]
          exact Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hi') _) le
        have fit := spec.fits _ (List.mem_of_getElem? arm) j r gr
        unfold SlotFits at fit
        rw [List.getElem?_map]
        cases gv : a.valTypes[j]? <;> rw [gv,pack.copy] at fit
        · have lo := List.getElem?_eq_none_iff.mp gv
          have lt : j-a.valTypes.length < pd.slotCount-a.valTypes.length :=
            Nat.lt_sub_iff_add_lt.mpr (by rw [Nat.sub_add_cancel lo]; exact hi')
          have zero := pack.zeros _ (range_mem lt)
          rw [Nat.add_sub_of_le lo] at zero
          obtain ⟨w,n,enc⟩ := readWord (rs := rs) bl size (padMass j lo hi')
          have eq : w = 0 := UInt64.toNat_inj.mp (n.trans zero)
          subst w
          rcases (show Zeroable r from fit) with rfl | rfl <;> refine ⟨.word 0,0,rfl,?_,enc⟩ <;> first | rfl | exact slotWord_plain (by cases e.wordWidth <;> decide)
        · obtain ⟨sl,repr,wd⟩ := fit
          obtain ⟨x,y,run,ext,eq⟩ := slot_at ch pack.slots (by
            change used*p.wordWidth.byteWidth = 0*p.wordWidth.byteWidth + _
            rw [Nat.zero_mul,Nat.zero_add,Nat.add_zero,usedMass]) (List.mem_of_getElem? (zipped gv))
          have validV' := (types _ (List.mem_append.mpr (.inl (List.mem_of_getElem? gv)))).2
          obtain ⟨v,w,sat,sok,get,enc⟩ := slot_sound f fixed idx allOk installed wf ch bl run ext ref eq validV'
            (pack.ranges j _ gv) repr size
          exact ⟨v,w,⟨sat,sok⟩,slot_widen wd get,enc⟩)
  refine ⟨vs,len,pay,?_,bytes⟩
  intro j v x gv gx
  rw [listGet_eq] at gv gx
  exact slots j (v.mapPool f) x (by rw [List.getElem?_map,gv]; rfl) gx

private theorem niche_val {v : ValTy PackPool} {x i packs fuel} (null : Bool)
    (f : PackPool → PoolRef) (has : slotHasNiche packs null fuel v = true)
    (sat : ValSat p h [] i (v.mapPool f) x) :
    if null then ∃ l k, x = .ptr l k else ∃ w : UInt64, x = .word w ∧ w.toNat ≠ 0 := by
  cases v with
  | packSlot =>
    obtain ⟨_,⟨_,_,bad,_⟩,_⟩ := sat
    cases bad
  | ptr | closure =>
    rw [slotHasNiche] at has
    rw [has]
    cases x <;> try cases sat
    exact ⟨_,_,rfl⟩
  | nz =>
    cases null
    · cases x with
      | word => exact ⟨_,rfl,sat.1⟩
      | _ => cases sat
    · rw [slotHasNiche] at has; cases has
  | _ => cases fuel <;> cases has

private theorem niche_disc {en : PackEntry} {j : Nat} {a z t : PackArm} {packs fuel}
    (null : Bool)
    (arm : listGet [z,t] en.armIdx = some a)
    (shape : (decide (z.valTypes.length ≤ j) && (t.valTypes.length == en.slotVals.length) &&
      (listGet t.valTypes j).any (slotHasNiche packs null fuel)) = true)
    (sat : PayloadSat p h [] en.armInst (a.valTypes.map (ValTy.mapPool en.ref)) en.slotVals) :
    en.discOk (if null then .nicheNull j else .nicheZero j) := by
  obtain ⟨both,has⟩ := (Bool.and_eq_true _ _).mp shape
  obtain ⟨le,len⟩ := (Bool.and_eq_true _ _).mp both
  rw [listGet_eq] at has
  cases g : t.valTypes[j]? <;> rw [g] at has
  · cases has
  rename_i v
  obtain ⟨lt,_⟩ := List.getElem?_eq_some_iff.mp g
  rw [Nat.beq_eq.mp len] at lt
  have gx := List.getElem?_eq_getElem lt
  have ok := payload_at sat gx
  rw [List.getElem?_map] at ok
  have get := (listGet_eq _ _).trans gx
  cases eq : en.armIdx with
  | zero =>
    rw [eq] at arm
    cases arm
    rw [List.getElem?_eq_none_iff.mpr (of_decide_eq_true le)] at ok
    have zero := get.trans (congrArg some (show en.slotVals[j] = .word 0 from ok))
    cases null <;> exact .inl ⟨eq,zero⟩
  | succ n =>
    rw [eq] at arm
    cases n with
    | succ => cases arm
    | zero =>
      cases arm
      rw [g] at ok
      have value := niche_val (p := p) (h := h) (i := en.armInst) (x := en.slotVals[j])
        null en.ref (v := v) (packs := packs) (fuel := fuel)
        has ok
      cases null
      · obtain ⟨w,ew,nz⟩ := value
        exact .inr ⟨eq,w,get.trans (congrArg some ew),nz⟩
      · obtain ⟨l,k,ew⟩ := value
        exact .inr ⟨eq,l,k,get.trans (congrArg some ew)⟩

private theorem disc_ok {a : PackArm} {pd : PackDecl} {en : PackEntry}
    (shape : packShape e pd = true) (arm : listGet pd.arms en.armIdx = some a)
    (count : en.slotVals.length = pd.slotCount)
    (sat : PayloadSat p h [] en.armInst (a.valTypes.map (ValTy.mapPool en.ref)) en.slotVals) :
    en.discOk pd.disc := by
  unfold packShape at shape
  rw [← count] at shape
  split at shape
  · rename_i _ disc arms
    rw [disc]
    rw [arms] at arm
    cases eq : en.armIdx with
    | zero => exact eq
    | succ => rw [eq] at arm; cases arm
  · rename_i disc _
    rw [disc]; trivial
  · rename_i _ _ _ disc arms
    rw [disc]
    rw [arms] at arm
    exact niche_disc true arm shape sat
  · rename_i _ _ _ disc arms
    rw [disc]
    rw [arms] at arm
    exact niche_disc false arm shape sat
  · cases shape

private theorem zero_slots {pd : PackDecl} {a : PackArm} (v : validArm e pd a = true) :
    ∀ t ∈ a.zeroValWits, t.isZeroSlot = true := by
  unfold validArm at v
  obtain ⟨_,run⟩ := present v
  obtain ⟨_,g,_⟩ := option_bind_some run
  have check := guarded g
  simp only [Bool.and_eq_true] at check
  exact all_mem check.1.1.2

theorem Site.entry (idx : index p = some e) (sc : schemaOK e = true) (pk : packsOK e = true)
    (allOk : p.statics.all (staticOK e) = true)
    (ch : Checked e s al stride rs) (bl : Block p.wordWidth h s l b bs) (wf : h.wellFormed p.wordWidth = true)
    (installed : h.staticsOk p = true)
    {k ps reps off} (site : Site e ⟨s.bytes.toArray,rs⟩ s stride off (.pack k ps reps))
    (v : validElem e (.pack k ps reps : ElemTy DeclPool) = true)
    (le : off+reps.length*p.wordWidth.byteWidth ≤ s.bytes.length) :
    ∃ en pd a, EntrySat p h [] en pd a ∧ StaticPackOk p h en pd a ∧ en.pid = k ∧
      en.pools = ps.map (fun _ => poolKey .static) ∧ pd.isCopy = true ∧ a.hiddenCaps = [] ∧
      StoredDisc reps pd.disc ∧ reps.length = pd.slotCount ∧
      h.slotBytes p.wordWidth reps en.slotVals = some ((bs.drop off).take (reps.length*p.wordWidth.byteWidth)) := by
  have same := (index_sound idx).prog
  subst p
  let p := e.toProg
  cases site.accounted idx sc pk ch with
  | pack run total =>
    obtain ⟨pd,a,env,pack⟩ := packed run
    obtain ⟨known,spec⟩ := pack_storage idx pack.decl v
    obtain ⟨shape,arms⟩ := pack_valid idx pk pack.decl
    have arm := pack.arm
    rw [listGet_eq] at arm
    have valid := arms _ (List.mem_of_getElem? arm)
    obtain ⟨src,_,_,types⟩ := validArm_types valid
    obtain ⟨m,ref⟩ := (slots_ext pack.slots).2 .empty (by
      intro k; unfold Table.get; rw [Table.read_nil]; rfl)
    let en : PackEntry := ⟨k,ps.map (fun _ => poolKey .static),
      armIndex p.wordWidth ⟨s.bytes.toArray,rs⟩ off pd.disc,[],{pos := m},.empty⟩
    obtain ⟨vs,len,pay,slotsOk,bytes⟩ := pack.payload (i := en.armInst) en.ref rfl idx allOk installed wf
      ch bl valid spec total le ref
    let en' := {en with slotVals := vs}
    have count : en'.slotVals.length = pd.slotCount := len.trans spec.count
    refine ⟨en',pd,a,?_,⟨pack.copy,pack.empty,slotsOk⟩,rfl,rfl,pack.copy,pack.empty,spec.disc,spec.count,bytes⟩
    refine ⟨⟨(index_packs idx _).symm.trans pack.decl,?_,pack.arm,count,
      disc_ok (en := en') shape pack.arm count pay,fun _ => rfl⟩,
      [],packLogExt_refl _,pay,?_⟩
    · rw [validElem,pack.decl] at v
      exact (List.length_map _).trans (Nat.beq_eq.mp ((Bool.and_eq_true _ _).mp v).1)
    intro t mt
    exact zero_witness en.ref (zero_slots valid _ mt)
      (types _ (List.mem_append.mpr (.inr mt))).2 ref (pack.wits _ mt)

/-! ### Registering complete static images -/

/-- Construct a finite log extension. The result remains available after
registering the entries of sibling fields and later static declarations. -/
def Register (p : Prog) (P : PackLog → Prop) : Prop :=
  ∀ log, PackLogWf p log → ∃ next, PackLogExt log next ∧ PackLogWf p next ∧
    ∀ more, PackLogExt next more → P more

namespace Register
variable {P Q : PackLog → Prop}

theorem pure (ok : ∀ log, P log) : Register p P :=
  fun log wf => ⟨log,packLogExt_refl _,wf,fun more _ => ok more⟩

theorem map (a : Register p P) (f : ∀ log, P log → Q log) : Register p Q := by
  intro log wf
  obtain ⟨next,ext,wf',ok⟩ := a log wf
  exact ⟨next,ext,wf',fun m e => f m (ok m e)⟩

theorem both (a : Register p P) (b : Register p Q) :
    Register p (fun log => P log ∧ Q log) := by
  intro log wf
  obtain ⟨mid,e1,w1,l⟩ := a log wf
  obtain ⟨next,e2,w2,r⟩ := b mid w1
  exact ⟨next,packLogExt_trans e1 e2,w2,fun m e => ⟨l m (packLogExt_trans e2 e),r m e⟩⟩

theorem all {α} {xs : List α} {F : α → PackLog → Prop}
    (a : ∀ x ∈ xs, Register p (F x)) :
    Register p (fun log => ∀ x ∈ xs, F x log) := by
  induction xs with
  | nil => exact pure (by intro _ _ m; cases m)
  | cons x xs ih =>
    refine ((a x (.head _)).both (ih fun _ m => a _ (.tail _ m))).map ?_
    intro log pair y m
    rcases List.mem_cons.mp m with rfl | m
    · exact pair.1
    exact pair.2 _ m

end Register

private theorem lastEntry (log : PackLog) (en : PackEntry) :
    listGet (log ++ [en]) log.length = some en := by
  induction log with
  | nil => rfl
  | cons _ _ ih => exact ih

mutual
  inductive ElemOk (p : Prog) (h : RawHeap) (log : PackLog) : Loc → Nat → ElemTy Nat → Prop where
    | bits {l off b a bs} : h.readBytes l off b.byteSize = some bs → ElemOk p h log l off (.bits b a)
    | data {l off t ps cl j arm} :
        p.schema.lookup? t = some cl → ps.length = cl.poolArity →
        h.discArm p.wordWidth l off cl.disc = some j → listGet cl.arms j = some arm →
        FieldsOk p h log l off ps arm.fields → ElemOk p h log l off (.data t ps)
    | pack {l off k e pd a reps bs} :
        listGet log k = some e → EntrySat p h log e pd a →
        StaticPackOk p h e pd a →
        StoredDisc reps pd.disc → reps.length = pd.slotCount →
        h.slotBytes p.wordWidth reps e.slotVals = some bs → h.readBytes l off (reps.length * p.wordWidth.byteWidth) = some bs →
        ElemOk p h log l off (.pack e.pid e.pools reps)

  inductive FieldsOk (p : Prog) (h : RawHeap) (log : PackLog) :
      Loc → Nat → List Nat → List FieldLayout → Prop where
    | nil {l off ps} : FieldsOk p h log l off ps []
    | cons {l off ps f fs u} :
        resolveElem (DeclPool.inst (poolKey .static) ps) f.ty = some u →
        ElemOk p h log l (off + f.off) u → FieldsOk p h log l off ps fs →
        FieldsOk p h log l off ps (f :: fs)
end

inductive RangeOk (p : Prog) (h : RawHeap) (log : PackLog) : ByteRange → ElemTy Nat → Prop where
  | nil {l off u} : RangeOk p h log ⟨l,off,off⟩ u
  | cons {l off hi u s} :
      u.byteSize? p.wordWidth p.schema = some s → 0 < s →
      ElemOk p h log l off u → RangeOk p h log ⟨l,off+s,hi⟩ u →
      RangeOk p h log ⟨l,off,hi⟩ u

private theorem static_fields_ok {p : Prog} {h : RawHeap} {log : PackLog} {l off ps fs}
    (ok : ∀ f ∈ fs, ∃ u, resolveElem (DeclPool.inst (poolKey .static) ps) f.ty = some u ∧
      ElemOk p h log l (off+f.off) u) :
    FieldsOk p h log l off ps fs := by
  induction fs with
  | nil => exact .nil
  | cons f fs ih =>
    obtain ⟨u,ru,eu⟩ := ok f (.head _)
    exact .cons ru eu (ih fun g mg => ok g (.tail _ mg))

theorem ElemOk.toSat {p : Prog} {h : RawHeap} {log : PackLog} {l off u}
    (ok : ElemOk p h log l off u) (tid frame : Nat) :
    ElemSat p h log tid frame l off u .empty :=
  ElemOk.rec
    (motive_1 := fun off u _ => ElemSat p h log tid frame l off u .empty)
    (motive_2 := fun off ps fs _ => FieldsSat p h log tid frame l off ps fs .empty)
    (fun b => .bits b)
    (fun d ar disc arm _ fs => .data d ar disc arm fs)
    (fun {off k en pd a reps bs} get sat sp disc count sb rb => by
      have cap : CapListDenote p h log tid frame en.armInst (en.caps a) en.innerWorld := by
        rw [PackEntry.caps,sp.2.1,sat.cartesian sp.1]; exact .nil
      have empty := sat.cartesian sp.1
      rw [← empty]
      exact .pack get sat disc count sb rb cap)
    .nil
    (fun r _ _ e fs => .cons r e fs (PCM.op_unit_left _))
    ok

theorem RangeOk.toSat {p : Prog} {h : RawHeap} {log : PackLog} {r u}
    (ok : RangeOk p h log r u) (tid frame : Nat) :
    ElemRangeSat p h log tid frame r u .empty := by
  induction ok with
  | nil => exact .nil
  | cons sz pos hd _ ih => exact .cons sz pos (hd.toSat tid frame) ih (PCM.op_unit_left _)

theorem Site.register (idx : index p = some e) (sc : schemaOK e = true) (pk : packsOK e = true)
    (allOk : p.statics.all (staticOK e) = true)
    (ch : Checked e s al stride rs) (bl : Block p.wordWidth h s l b bs) (wf : h.wellFormed p.wordWidth = true)
    (installed : h.staticsOk p = true)
    {k ps reps off} (site : Site e ⟨s.bytes.toArray,rs⟩ s stride off (.pack k ps reps))
    (v : validElem e (.pack k ps reps : ElemTy DeclPool) = true)
    (le : off+reps.length*p.wordWidth.byteWidth ≤ s.bytes.length) :
    Register p (fun log => ElemOk p h log l off (resolved (.pack k ps reps))) := by
  have same := (index_sound idx).prog
  subst p
  let p := e.toProg
  obtain ⟨en,pd,a,sat,sp,pid,pools,copy,caps,disc,count,bytes⟩ :=
    site.entry idx sc pk allOk ch bl wf installed v le
  intro log history
  have cap : CapListDenote p h log 0 0 en.armInst (en.caps a) en.innerWorld := by
    rw [PackEntry.caps,caps,sat.cartesian copy]
    exact .nil
  refine ⟨log ++ [en],⟨[en],rfl⟩,.append history (sat.mono_log (listPrefix_nil _)) cap,?_⟩
  intro more ext
  have elem : ElemOk p h more l off (.pack en.pid en.pools reps) :=
    .pack (ext.lookup (lastEntry log en)) (sat.mono_log (listPrefix_nil _)) sp disc count bytes
      (bl.read wf le)
  rw [pid,pools] at elem
  exact elem

theorem Site.element (idx : index p = some e) (sc : schemaOK e = true) (pk : packsOK e = true)
    (allOk : p.statics.all (staticOK e) = true)
    (ch : Checked e s al stride rs) (bl : Block p.wordWidth h s l b bs) (wf : h.wellFormed p.wordWidth = true)
    (installed : h.staticsOk p = true)
    {fuel off t n used} (atSite : Site e ⟨s.bytes.toArray,rs⟩ s stride off t)
    (v : validElem e t = true) (size : e.sizeOfElem t = some n) (le : off+n ≤ s.bytes.length)
    (run : staticElement e ⟨s.bytes.toArray,rs⟩ fuel off t = some used) :
    Register p (fun log => ElemOk p h log l off (resolved t)) := by
  have same := (index_sound idx).prog
  subst p
  let p := e.toProg
  induction fuel generalizing off t n used with
  | zero =>
    cases t with
    | bits => cases size; exact .pure (fun _ => .bits (bl.read wf le))
    | pack => cases size; exact atSite.register idx sc pk allOk ch bl wf installed v le
    | data => cases run
  | succ fuel ih =>
    cases t with
    | bits => cases size; exact .pure (fun _ => .bits (bl.read wf le))
    | pack => cases size; exact atSite.register idx sc pk allOk ch bl wf installed v le
    | data k ps =>
      rw [staticElement] at run
      obtain ⟨cl,get,s1⟩ := option_bind_some run
      obtain ⟨a,ga,fields⟩ := option_bind_some s1
      rw [Env.sizeOfElem,get] at size
      cases size
      rw [validElem,get] at v
      have ar : ps.length = cl.poolArity := Nat.beq_eq.mp v
      have cd := atSite.disc idx sc pk ch bl wf get (by rw [bl.image.length]; exact le)
      have geo := (layout_arm (layout_of_get idx sc get) ga).1
      let g := fun r : DeclPool => (r.inst .static ps).getD .static
      have children : Register p (fun log => ∀ f ∈ a.fields,
          ElemOk p h log l (off+f.off) (resolved (f.ty.mapPool g))) := by
        apply Register.all
        intro f m
        obtain ⟨n,ok,bound⟩ := geomField geo m
        have both := mapped_elem (f := g) ok.valid ok.size
        obtain ⟨u,runF⟩ := folded (f := fun f : FieldLayout =>
          staticElement e ⟨s.bytes.toArray,rs⟩ fuel (off+f.off) (f.ty.mapPool g)) fields f m
        refine ih (.field atSite get ga m) both.1 both.2 ?_ runF
        change off+f.off+n ≤ _
        rw [Nat.add_assoc]
        exact Nat.le_trans (Nat.add_le_add_left bound _) le
      refine children.map ?_
      intro log ready
      refine .data ((index_layouts idx k).symm.trans get) ((List.length_map _).trans ar) cd ga
        (static_fields_ok ?_)
      intro f m
      obtain ⟨_,ok,_⟩ := geomField geo m
      exact ⟨_,field_resolve ok ar,ready f m⟩

theorem Checked.rangeOk {align rs} (checked : Checked e s align stride rs)
    (bl : Block p.wordWidth h s l b bs) (wf : h.wellFormed p.wordWidth = true)
    (idx : index p = some e) (sc : schemaOK e = true)
    (pk : packsOK e = true) (allOk : p.statics.all (staticOK e) = true)
    (installed : h.staticsOk p = true) :
    Register p (fun log => RangeOk p h log ⟨l,0,s.bytes.length⟩ (resolved s.elemTy)) := by
  have same := (index_sound idx).prog
  subst p
  let p := e.toProg
  let img : Image := ⟨s.bytes.toArray,rs⟩
  have size : (resolved s.elemTy).byteSize? p.wordWidth p.schema = some stride := by
    rw [← index_sizeOfElem idx]
    have eq : e.sizeOfElem (resolved s.elemTy) = e.sizeOfElem s.elemTy := by
      cases s.elemTy <;> rfl
    exact eq.trans checked.size
  have all := Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero checked.whole)
  suffices ∀ fuel j count, j+fuel = s.bytes.length/stride →
      staticArray e img s.elemTy stride fuel (j*stride) count = some s.relocs.length →
      Register p (fun log => RangeOk p h log ⟨l,j*stride,s.bytes.length⟩ (resolved s.elemTy)) by
    have haveAll := this _ 0 0 (Nat.zero_add _) (by rw [Nat.zero_mul]; exact checked.array)
    rw [Nat.zero_mul] at haveAll
    exact haveAll
  intro fuel
  induction fuel with
  | zero =>
    intro j _ eq _
    rw [Nat.add_zero] at eq
    rw [eq,all]
    exact .pure (fun _ => .nil)
  | succ n ih =>
    intro j count eq run
    rw [staticArray] at run
    obtain ⟨used,head,tail⟩ := option_bind_some run
    have lt : j < s.bytes.length / stride := by rw [← eq]; exact Nat.lt_add_of_pos_right (Nat.zero_lt_succ _)
    have le : j*stride+stride ≤ s.bytes.length := by
      rw [← Nat.succ_mul]
      exact Nat.le_trans (Nat.mul_le_mul_right stride lt) (Nat.le_of_eq all)
    have rest := ih (j+1) (count+used) ((Nat.succ_add j n).trans eq)
      (by rw [Nat.succ_mul]; exact tail)
    rw [Nat.succ_mul] at rest
    have hd := Site.element idx sc pk allOk checked bl wf installed (.root lt)
      checked.valid checked.size le head
    exact (hd.both rest).map fun _ both => .cons size checked.stridePos both.1 both.2

end Static

theorem staticOK_range_ok {p e s} {h : RawHeap}
    (idx : index p = some e) (sc : schemaOK e = true) (pk : packsOK e = true)
    (allOk : p.statics.all (staticOK e) = true) (mem : s ∈ p.statics)
    (wf : h.wellFormed p.wordWidth = true) (installed : h.staticsOk p = true) :
    ∃ l, h.staticLocs.lookup s.id = some l ∧
      Static.Register p (fun log =>
        Static.RangeOk p h log ⟨l,0,s.bytes.length⟩ (Static.resolved s.elemTy)) := by
  have same := (index_sound idx).prog
  subst p
  let p := e.toProg
  obtain ⟨_,_,_,checked⟩ := staticOK_inv (all_mem allOk s mem)
  obtain ⟨l,b,bs,bl⟩ := Static.block installed mem
  exact ⟨l,bl.loc,checked.rangeOk bl wf idx sc pk allOk installed⟩

/-- All static packs can be registered by extending the current history.
The resulting range owns the unit world and works for any thread or frame. -/
theorem staticOK_range {p e s} {h : RawHeap}
    (idx : index p = some e) (sc : schemaOK e = true) (pk : packsOK e = true)
    (allOk : p.statics.all (staticOK e) = true) (mem : s ∈ p.statics)
    (wf : h.wellFormed p.wordWidth = true) (installed : h.staticsOk p = true) :
    ∃ l, h.staticLocs.lookup s.id = some l ∧
      Static.Register p (fun log => ∀ tid frame,
        ElemRangeSat p h log tid frame ⟨l,0,s.bytes.length⟩ (Static.resolved s.elemTy) .empty) := by
  obtain ⟨l,loc,reg⟩ := staticOK_range_ok idx sc pk allOk mem wf installed
  exact ⟨l,loc,reg.map fun _ ok tid frame => ok.toSat tid frame⟩

/-- A single well-formed history suffices for all of the program's statics,
including forward references and multiple elements in the same block. -/
theorem staticOK_all {p e} {h : RawHeap}
    (idx : index p = some e) (sc : schemaOK e = true) (pk : packsOK e = true)
    (valid : p.statics.all (staticOK e) = true)
    (wf : h.wellFormed p.wordWidth = true) (installed : h.staticsOk p = true) :
    ∃ log, PackLogWf p log ∧ ∀ s ∈ p.statics, ∃ l, h.staticLocs.lookup s.id = some l ∧
      ∀ tid frame, ElemRangeSat p h log tid frame ⟨l,0,s.bytes.length⟩
        (Static.resolved s.elemTy) .empty := by
  have reg : Static.Register p (fun log => ∀ s ∈ p.statics, ∃ l,
      h.staticLocs.lookup s.id = some l ∧ ∀ tid frame, ElemRangeSat p h log tid frame
        ⟨l,0,s.bytes.length⟩ (Static.resolved s.elemTy) .empty) := by
    apply Static.Register.all
    intro s mem
    obtain ⟨l,loc,ready⟩ := staticOK_range idx sc pk valid mem wf installed
    exact ready.map fun _ sat => ⟨l,loc,sat⟩
  obtain ⟨log,_,history,ready⟩ := reg [] .nil
  exact ⟨log,history,ready _ (packLogExt_refl _)⟩

end Verify
end LambekSpec
