import LambekX86Proof.ValMachRead

/-! Splitting a nonempty pack write into adjacent stores preserves the
entire heap, including the uninitialized suffix and block metadata. -/
namespace LambekX86Proof.ValMach
open LambekSpec LambekBackend

variable {h g : RawHeap} {l o : Nat} {xs ys : List UInt8}

theorem patchPair {cells : List (Option UInt8)} (le : o ≤ cells.length) (xs ys : List UInt8) :
    RawHeap.patch (RawHeap.patch cells o xs) (o+xs.length) ys =
      RawHeap.patch cells o (xs++ys) := by
  let pre := cells.take o ++ xs.map some
  have len : pre.length = o + xs.length := by
    rw [show pre = _ from rfl,List.length_append,List.length_take_of_le le,List.length_map]
  have first : RawHeap.patch cells o xs = pre ++ cells.drop (o+xs.length) :=
    (List.append_assoc ..).symm
  rw [first,RawHeap.patch,← len,List.take_left,← List.drop_drop,List.drop_left,List.drop_drop,len,RawHeap.patch,List.map_append,
    List.length_append,← Nat.add_assoc]
  simp only [pre,List.append_assoc]

theorem overwrite {a b : AllocBlock} (same : a.loc = b.loc) (bs : List AllocBlock) :
    RawHeap.replace a (RawHeap.replace b bs) = RawHeap.replace a bs := by
  induction bs with
  | nil => rfl
  | cons x xs ih =>
    change RawHeap.replace a (if x.loc = b.loc then b :: xs else x :: RawHeap.replace b xs) =
      (if x.loc = a.loc then a :: xs else x :: RawHeap.replace a xs)
    rw [same]
    split
    · rw [RawHeap.replace,ite_eq_left same.symm]
    · rename_i ne
      rw [RawHeap.replace,ite_eq_right (by rw [same]; exact ne),ih]

theorem writePair (write : h.writeBytes l o (xs++ys) = some g) :
    ∃ t, h.writeBytes l o xs = some t ∧ t.writeBytes l (o+xs.length) ys = some g := by
  unfold RawHeap.writeBytes at write ⊢
  cases get : h.getBlock l with
  | none => rw [get] at write; cases write
  | some b =>
    rw [get] at write
    dsimp only at write ⊢
    split at write <;> try contradiction
    rename_i ok
    cases write
    obtain ⟨alive,dyn,bound,len⟩ := ok
    rw [List.length_append] at bound
    have le : o ≤ b.bytes.length := by omega
    let a := {b with bytes := RawHeap.patch b.bytes o xs}
    have size : a.bytes.length = a.size := by
      change (RawHeap.patch b.bytes o xs).length = b.size
      rw [RawHeap.patch,List.length_append,List.length_take_of_le le,List.length_append,
        List.length_map,List.length_drop]
      omega
    rw [ite_eq_left ⟨alive,dyn,by omega,len⟩]
    refine ⟨_,rfl,?_⟩
    have found : ({h with blocks := RawHeap.replace a h.blocks}).getBlock l = some a :=
      RawHeap.find_replace get a (show b.loc = l from RawHeap.loc_of_find get)
    rw [found]
    dsimp only
    rw [ite_eq_left ⟨alive,dyn,by change o+xs.length+ys.length ≤ b.size; omega,size⟩]
    dsimp only [a]
    rw [patchPair le,overwrite (a := {b with bytes := RawHeap.patch b.bytes o (xs++ys)}) (b := a) rfl]

theorem writeGeometry (wf : h.wellFormed .w64 = true)
    (write : h.writeBytes l o xs = some g) : g.wellFormed .w64 = true := by
  obtain ⟨_,_,edited⟩ := ViewHeap.written write
  exact edited.edit.wf wf

theorem encodedBits {r x w} (enc : h.slotWord .w64 r x = some w) : mssaBits h x = some w := by
  cases r <;> cases x <;> rw [RawHeap.slotWord] at enc <;>
    first | contradiction | exact bitsOfPtrWord enc | split at enc <;> cases enc <;> rfl

inductive WordWrites : RawHeap → Nat →
    Nat → List IntWidth → List RawVal → RawHeap → Prop
  | last {h : RawHeap} {l o : Nat} {width : IntWidth} {x w g : _} : mssaBits h x = some w →
    h.writeBytes l o (encodeWidth width w) = some g → WordWrites h l o [width] [x] g
  | cons {h : RawHeap} {l o : Nat} {ws x xs w f g : _} : mssaBits h x = some w →
    h.writeBytes l o (encodeWidth .u64 w) = some f →
    WordWrites f l (o+8) ws xs g → WordWrites h l o (.u64::ws) (x::xs) g

theorem encodeMore {rs vs} (e : Extends h g) (enc : h.slotBytes .w64 rs vs = some xs) :
    g.slotBytes .w64 rs vs = some xs := by
  induction rs generalizing vs xs with
  | nil => cases vs <;> cases enc; rfl
  | cons r rs ih =>
    cases vs with
    | nil => cases enc
    | cons x vs =>
      rw [RawHeap.slotBytes] at enc ⊢
      obtain ⟨w,word,enc⟩ := option_bind_some enc
      obtain ⟨ys,tail,eq⟩ := option_bind_some enc
      have more : g.slotWord .w64 r x = some w := by
        cases r <;> cases x <;> simp only [RawHeap.slotWord] at word ⊢ <;> first | contradiction | exact word | skip
        all_goals
          unfold RawHeap.ptrWord at word ⊢
          obtain ⟨_,get,rest⟩ := option_bind_some word
          obtain ⟨_,found,addr,size⟩ := e.blocks _ _ get
          rw [found]
          simp only [addr,size,Option.bind_eq_bind,Option.bind_some]
          exact rest
      rw [more,ih tail]
      exact eq

theorem writeSlots {rs vs} (enc : h.slotBytes .w64 rs vs = some xs)
    (has : 0 < xs.length) (put : h.writeBytes l o xs = some g) :
    WordWrites h l o (List.replicate rs.length .u64) vs g := by
  induction rs generalizing vs h o xs with
  | nil => cases vs <;> cases enc; exact False.elim (Nat.not_lt_zero _ has)
  | cons r rs ih =>
    cases vs with
    | nil => cases enc
    | cons x vs =>
      rw [RawHeap.slotBytes] at enc
      obtain ⟨w,word,enc⟩ := option_bind_some enc
      obtain ⟨ys,tail,eq⟩ := option_bind_some enc
      cases eq
      rw [List.length_cons,List.replicate_succ]
      have nonempty : vs = [] ∧ rs = [] ∨ 0 < ys.length := by
        cases rs <;> cases vs <;> rw [RawHeap.slotBytes] at tail <;> try contradiction
        · exact .inl ⟨rfl,rfl⟩
        obtain ⟨_,_,tail⟩ := option_bind_some tail
        obtain ⟨_,_,eq⟩ := option_bind_some tail
        cases eq
        right
        rw [List.length_append]
        exact Nat.add_pos_left (Nat.zero_lt_succ _) _
      rcases nonempty with ⟨rfl,rfl⟩ | pos
      · cases tail
        rw [List.append_nil] at put
        exact .last (encodedBits word) put
      obtain ⟨_,first,second⟩ := writePair put
      exact .cons (encodedBits word) first (ih (encodeMore (.write first) tail) pos second)

end LambekX86Proof.ValMach
