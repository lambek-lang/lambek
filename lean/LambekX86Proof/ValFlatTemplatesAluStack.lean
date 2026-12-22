import LambekX86Proof.ValFlatTemplatesAluImmCases

namespace LambekX86Proof.Flat.Alu
open LambekBackend hiding Flags
open LambekSpec hiding Instr
open _root_.X86 _root_.X86.User _root_.X86.User.Linux RuntimeWP
open LambekBackend.X86 (Atom)

/-- Stack writes are tracked at their actual addresses. In particular
the sign-mask slot for constant division is separate from all pushes. -/
inductive Changes (lo hi : Nat) (v : V) : V → Prop where
  | refl : Changes lo hi v v
  | store {y : V} {p : U64} (prev : Changes lo hi v y)
      (start : lo ≤ p.toNat) (stop : p.toNat + 8 ≤ hi) (val : U64) :
      Changes lo hi v (storeAt y p val)

variable {lo hi n : Nat} {v y : V} {c : Context} {t u z : FileRegs}
  {xs ys : Option Template} {a b : LambekBackend.X86.Code} {fp : Footprint}

theorem Changes.kernel (m : Changes lo hi v y) : y.kernel = v.kernel := by
  induction m with
  | refl => rfl
  | store _ _ _ _ ih => exact ih

theorem Changes.trans {w : V} (first : Changes lo hi v y) (next : Changes lo hi y w) :
    Changes lo hi v w := by
  induction next with
  | refl => exact first
  | store _ l h val ih => exact .store ih l h val

theorem Changes.expand {l h} (m : Changes lo hi v y) (left : l ≤ lo) (right : hi ≤ h) :
    Changes l h v y := by
  induction m with
  | refl => exact .refl
  | store _ a b val ih => exact .store ih (Nat.le_trans left a) (Nat.le_trans b right) val

theorem Changes.above (m : Changes lo hi v y) (apart : v.kernel.space.Apart) :
    Above fp v y hi := by
  induction m with
  | refl => exact fun _ h => h
  | store prev _ bound _ ih =>
    intro kind la bs le held
    exact (ih le held).store_outside (by rw [prev.kernel]; exact apart)
      (.inr (by rw [toBytes8]; omega))

theorem Changes.heap {h : RawHeap} {map : HeapMap} (m : Changes lo hi v y)
    (apart : v.kernel.space.Apart) (r : HeapRel fp v h map)
    (sep : ∀ l b, Live h l b → ∀ j, HeapMap.holds b (map l) j → j < lo ∨ hi ≤ j) :
    HeapRel fp y h map := by
  induction m with
  | refl => exact r
  | store prev start stop _ ih =>
    apply ih.scratch (by rw [prev.kernel]; exact apart)
    intro l b live j held
    have := sep l b live j held
    rw [toBytes8]; omega

structure Space (c : Context) (v : V) (top n : Nat) : Prop where
  code : RuntimeWP.Code c.view c.base c.fp v
  apart : v.kernel.space.Apart
  low : top ≤ taskSize
  align : top % 8 = 0
  below : c.base + c.view.baseVaddr + c.view.textBytes.length + n ≤ top
  room : Scratch c.fp v (top-n) top

theorem Space.weaken {m} (s : Space c v hi n) (le : m ≤ n) : Space c v hi m := by
  have := s.below
  exact {s with below := by omega,room := fun j l h => s.room j (by omega) h}

theorem Space.push (s : Space c v hi (n+8)) (val : U64) :
    let ptr := stackAt hi 8
    (∃ old, Slot c.fp v ptr old) ∧ ptr.toNat = hi-8 ∧
    ptr + 8#64 = BitVec.ofNat 64 hi ∧ Space c (storeAt v ptr val) ptr.toNat n := by
  have low := s.low
  unfold taskSize pageBytes at low
  have := s.below
  have := s.align
  let ptr := stackAt hi 8
  have eq : ptr.toNat = hi-8 := Nat.mod_eq_of_lt (by omega)
  obtain ⟨bs,len,rd,wr⟩ := s.room.slotBytes (j := hi-8) 8 (by omega) (by omega)
  refine ⟨⟨bs,?_⟩,eq,?_,?_⟩
  · constructor <;> first | exact len | rw [eq]; assumption | rw [eq]; omega
  · change BitVec.ofNat 64 (hi-8) + BitVec.ofNat 64 8 = _
    rw [← BitVec.ofNat_add,Nat.sub_add_cancel (by omega)]
  · change Space c _ ptr.toNat _
    rw [eq]
    refine ⟨⟨s.code.text.store_outside s.apart (.inl (by rw [eq]; omega)),s.code.low⟩,
      s.apart,by unfold taskSize pageBytes; omega,by omega,by omega,?_⟩
    exact fun j l h => s.room.changeMem _ j (by omega) (by omega)

/-- A balanced fragment can dirty at most n bytes below its entry RSP. -/
def Saves (n : Nat) (xs : Option Template) (t u : FileRegs) : Prop :=
  ∀ ⦃c : Context⦄ ⦃i j : Nat⦄ ⦃v : V⦄ ⦃Q : Post⦄ ⦃f : Flags⦄, Span c xs i j →
    Space c v (t.get .rsp).toNat n →
    (∀ y flags, RuntimeWP.Code c.view c.base c.fp y →
      Changes ((t.get .rsp).toNat-n) (t.get .rsp).toNat v y →
      c.wp Q ⟨u,c.pcAt j,flags⟩ y) → c.wp Q ⟨t,c.pcAt i,f⟩ v

theorem Effect.saves (a : Effect xs t u) : Saves n xs t u := by
  intro c i j v Q f span s k
  exact a f span s.code fun z _ => k v z s.code .refl

theorem Saves.pre (a : Effect xs t u) (b : Saves n ys u z) (sp : u.get .rsp = t.get .rsp) :
    Saves n (cat xs ys) t z := by
  intro c i j v Q f span s k
  obtain ⟨_,first,last⟩ := span.cut
  apply a f first s.code
  intro f' _
  apply b last <;> rwa [sp]

theorem Saves.post (a : Saves n xs t u) (b : Effect ys u z) :
    Saves n (cat xs ys) t z := by
  intro c i j v Q f span s k
  obtain ⟨_,first,last⟩ := span.cut
  exact a first s fun y flags code mem => b flags last code fun z _ => k y z code mem

theorem Saves.plain {p : PhysInstr} (run : Saves n (atoms a) t u)
    (lower : LambekBackend.X86.lower none p = LambekBackend.X86.plain a) :
    Saves n (native [.x p]) t u := by
  intro c i j v Q f span
  exact run (span.plain lower)

theorem Saves.weaken {m} (run : Saves n xs t u) (le : n ≤ m) : Saves m xs t u := by
  intro c i j v Q f span s k
  exact run span (s.weaken le) fun y flags code mem =>
    k y flags code (mem.expand (by omega) (Nat.le_refl _))

theorem Saves.wrap {r : X86Reg} (sp : u.get .rsp = t.get .rsp) (keep : u.get (reg r) = t.get (reg r))
    (body : ∀ p : U64, ∃ z : FileRegs, Saves n (atoms a) (t.set .rsp p) z ∧
      z.get .rsp = p ∧ ∀ g, g ≠ .rsp → g ≠ reg r → z.get g = u.get g) :
    Saves (n+8) (atoms ([LambekBackend.X86.push r] ++ a ++ [LambekBackend.X86.pop r])) t u := by
  rw [atoms_append,atoms_append]
  intro c i j v Q f span s k
  obtain ⟨_,front,last⟩ := span.cut
  obtain ⟨_,first,middle⟩ := front.cut
  obtain ⟨push,rfl⟩ := Span.one (n := (LambekBackend.X86.push r).bytes.length)
    (ins := .stack (.push .b64 (.reg (.low (reg r))))) first
  obtain ⟨pop,rfl⟩ := Span.one (n := (LambekBackend.X86.pop r).bytes.length)
    (ins := .stack (.pop .b64 (.reg (.low (reg r))))) last
  let top := (t.get .rsp).toNat
  let p := stackAt top 8
  have room := s.below
  obtain ⟨⟨old,slot⟩,ptr,up,child⟩ := s.push (t.get (reg r))
  have back : p+8#64 = t.get .rsp := up.trans (by rw [Bits.toNat,BitVec.ofNat_toNat,BitVec.setWidth_eq])
  obtain ⟨z,run,zsp,other⟩ := body p
  refine .compute (push.fetch s.code rfl c.ready rfl) fun _ _ _ pl rs =>
    .push pl rs slot.aligned slot.low back.symm slot.write slot.size ?_
  apply run middle
  · rw [Table.get_set_self]; exact child
  intro y flags code mem
  rw [Table.get_set_self] at mem
  have held := mem.above (fp := c.fp) s.apart (Nat.le_refl _) (slot.saved s.apart (t.get (reg r)))
  refine .compute (pop.fetch code rfl c.ready rfl) fun _ _ _ pl rs =>
    .pop pl rs slot.aligned slot.low zsp held ?_
  have eq : (z.set .rsp (p+8#64)).set (reg r) (t.get (reg r)) = u := by
    apply Table.ext; intro g
    rw [Table.get_set', Table.get_set']
    split
    · subst g; exact keep.symm
    split
    · subst g; exact back.trans sp.symm
    exact other g (by assumption) (by assumption)
  have change : Changes (top-(n+8)) top v (storeAt v p (t.get (reg r))) := by
    apply Changes.store .refl <;> unfold p top <;> rw [ptr] <;> omega
  have result := k y flags code (change.trans (mem.expand (by rw [ptr]; omega) (by rw [ptr]; omega)))
  rw [← eq] at result
  exact result

end LambekX86Proof.Flat.Alu
