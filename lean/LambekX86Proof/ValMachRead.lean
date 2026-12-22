import LambekX86Proof.ValMachAccess
import LambekX86Proof.ValMachAccessType

/-! A packed read splits at word boundaries. Decoding a pointer slot
recovers a location, but its projection is precisely the loaded word. -/
namespace LambekX86Proof.ValMach
open LambekSpec LambekBackend RawMachine

variable {h : RawHeap} {l o n : Nat} {bs : List UInt8} {x : RawVal} {w : UInt64}

theorem readSlice (read : h.readBytes l o n = some bs) {j len : Nat}
    (le : j + len ≤ n) : h.readBytes l (o+j) len = some ((bs.drop j).take len) := by
  unfold RawHeap.readBytes at read ⊢
  cases get : h.getBlock l with
  | none => rw [get] at read; cases read
  | some b =>
    rw [get] at read
    dsimp only at read ⊢
    split at read <;> try contradiction
    rename_i ok
    rw [ite_eq_left ⟨ok.1,by omega,ok.2.2⟩]
    have raw : (b.bytes.drop o).take n = bs.map some := by
      generalize (b.bytes.drop o).take n = xs at read ⊢
      induction xs generalizing bs with
      | nil => cases read; rfl
      | cons hd tl ih =>
        cases hd with
        | none => cases read
        | some z =>
          rw [RawHeap.collect,Option.map_eq_some_iff] at read
          obtain ⟨_,tail,rfl⟩ := read
          rw [List.map_cons,← ih tail]
    have sub := congrArg (fun xs => (xs.drop j).take len) raw
    rw [List.drop_take,List.take_take,Nat.min_eq_left (by omega),
      List.drop_drop,← List.map_drop,← List.map_take] at sub
    rw [sub,RawHeap.collect_map]

theorem memberBlock {a : AllocBlock} (wf : h.wellFormed .w64 = true)
    (m : a ∈ h.blocks) : h.getBlock a.loc = some a := by
  obtain ⟨bs,n,st,code⟩ := h
  induction bs with
  | nil => cases m
  | cons b bs ih =>
    obtain ⟨_,_,_,_,apart,tail⟩ := ViewHeap.valid_cons.mp wf
    change (if b.loc = a.loc then some b else RawHeap.findBlock a.loc bs) = _
    cases m with
    | head => rw [ite_eq_left rfl]
    | tail _ mem =>
      have ne := (Bool.and_eq_true_iff.mp (apart a mem)).1
      rw [ite_eq_right (bne_iff_ne.mp ne).symm]
      exact ih tail mem

theorem resolvedBits (wf : h.wellFormed .w64 = true) (res : resolvePtr h w = some x) :
    mssaBits h x = some w := by
  obtain ⟨b,get,eq⟩ := option_bind_some res
  cases eq
  have found := memberBlock wf (List.mem_of_find?_eq_some get)
  have hit := List.find?_some get
  unfold containsAddr at hit
  have bound := of_decide_eq_true (Bool.and_eq_true_iff.mp hit).2
  rw [mssaBits,found]
  simp only [Option.bind_eq_bind,Option.bind_some,guard,ite_eq_left (show w.toNat - b.baseAddr ≤ b.size by omega),Nat.add_sub_of_le bound.1,UInt64.ofNat_toNat]
  rfl

theorem decodedBits {rep} (wf : h.wellFormed .w64 = true) (res : decodeSlot h rep w = some x) :
    mssaBits h x = some w := by
  cases rep <;> rw [decodeSlot] at res
  · split at res <;> cases res
    rfl
  · exact resolvedBits wf res
  · split at res
    · cases res; rfl
    exact resolvedBits wf res

inductive WordReads (h : RawHeap) (l : Nat) : Nat → List IntWidth → List RawVal → Prop
  | nil {o : Nat} : WordReads h l o [] []
  | cons {o : Nat} {width : IntWidth} {ws x xs bs w : _} : h.readBytes l o width.byteWidth = some bs →
    decodeWidth width bs = some w → mssaBits h x = some w →
    WordReads h l (o+8) ws xs → WordReads h l o (width::ws) (x::xs)

theorem readSlots {rs : List SlotRep} {xs} (wf : h.wellFormed .w64 = true)
    (read : h.readBytes l o (rs.length * 8) = some bs)
    (decode : decodeSlotBytes .w64 h rs bs = some xs) :
    WordReads h l o (List.replicate rs.length .u64) xs := by
  induction rs generalizing o bs xs with
  | nil =>
    rw [decodeSlotBytes] at decode
    split at decode <;> cases decode
    exact .nil
  | cons r rs ih =>
    rw [List.length_cons,Nat.succ_mul] at read
    have size := SoundnessMemPack.Transfer.readSize read
    rw [List.length_cons,List.replicate_succ]
    rw [decodeSlotBytes] at decode
    obtain ⟨_,first,decode⟩ := option_bind_some decode
    obtain ⟨_,slot,decode⟩ := option_bind_some decode
    obtain ⟨_,rest,eq⟩ := option_bind_some decode
    cases eq
    have tail := readSlice read (j := 8) (len := rs.length * 8) (by omega)
    rw [List.take_of_length_le (by rw [List.length_drop]; omega)] at tail
    exact .cons (readSlice read (j := 0) (len := 8) (by omega)) first
      (decodedBits wf slot) (ih tail rest)

end LambekX86Proof.ValMach
