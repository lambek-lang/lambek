import LambekX86Proof.ValFlatTemplates

/-! Recover the actual first instruction of a checked function. The layout
builder checks label zero before reversing the accumulated label list. -/
namespace LambekX86Proof.Flat.Stitch
open LambekBackend LambekSpec Alu Ctrl
open _root_.X86 (Byte)

private def placeOne (text : Array Byte) (b : NativeBlock) (s : Placement) :
    Option (ForInStep Placement) := do
  let (n,code) ← blockCode s.2.2 b
  let (off,rev) := place text s.2.2 s.2.1 (pad n ++ code)
  return .yield ((b.id,s.2.2+n)::s.1,rev,off)

private theorem labelIds {text bs} {s z : Placement}
    (run : forIn (bs : List NativeBlock) s (placeOne text) = some z) :
    z.1.reverse.map Prod.fst = s.1.reverse.map Prod.fst ++ bs.map NativeBlock.id := by
  induction bs generalizing s with
  | nil =>
    rw [List.forIn_nil] at run
    cases run
    simp
  | cons b bs ih =>
    rw [List.forIn_cons] at run
    cases hit : blockCode s.2.2 b with
    | none => simp [placeOne,hit] at run
    | some val =>
      obtain ⟨n,code⟩ := val
      simp only [placeOne,hit,bind,pure,Option.bind_some] at run
      simpa using ih run

theorem entryLabel {text start fn f}
    (layout : layoutFunc text start fn = some f) :
    (fn.blocks.map NativeBlock.id).head? = some 0 ∧ f.labels.lookup 0 = some start := by
  unfold layoutFunc at layout
  simp only [bind,pure,Option.bind_eq_some_iff,Option.some.injEq] at layout
  obtain ⟨_,valid,⟨labels,rev,stop⟩,loop,_,guarded,rfl⟩ := layout
  have run : forIn fn.blocks ([],[],start) (placeOne text) = some (labels,rev,stop) := loop
  have ids : labels.reverse.map Prod.fst = fn.blocks.map NativeBlock.id := labelIds run
  simp [guard] at valid guarded
  obtain ⟨_,head,zero,unique⟩ := valid
  obtain ⟨_,hit⟩ := Option.isSome_iff_exists.mp unique
  have nd : (labels.reverse.map Prod.fst).Nodup := by
    rw [ids]
    simpa [Function.comp_def] using Verify.Table.make_keys_unique hit
  constructor
  · simp [head,zero]
  · apply Link.lookup nd
    apply List.mem_reverse.mpr
    have lookup : labels.lookup 0 = some start := guarded.2.1
    obtain ⟨_,_,eq,_⟩ := List.lookup_eq_some_iff.mp lookup
    rw [eq]
    simp

theorem entryCode (c : Context) :
    ∃ b tail j, c.fn.native.blocks = b :: tail ∧ b.id = 0 ∧
      AtCode c c.fn.start j b.code := by
  obtain ⟨_,_,placed,_⟩ := flatLayout_placed c.placed
  have layout := (placed.lookup c.member).2
  obtain ⟨head,label⟩ := entryLabel layout
  cases seq : c.fn.native.blocks with
  | nil => rw [seq] at head; contradiction
  | cons b tail =>
    rw [seq] at head
    have id : b.id = 0 := Option.some.inj head
    obtain ⟨i,j,ts,here,body,sites,stop,_⟩ :=
      PlacementProof.consecutive (pre := []) (b := b) (tail := tail) layout seq
    rw [id,label] at here
    cases here
    exact ⟨b,tail,j,rfl,id,ts,body,sites,stop⟩

private theorem framePrefix {f : NativeFunc} {b : NativeBlock} {tail : List NativeBlock}
    (blocks : f.blocks = b :: tail) (link : linked f = true)
    (fr : NativeLower.Frame) (on : fr.link = true) (spec : fr.spec = f.frame) :
    ∃ rest, b.code = NativeLower.prologue .x86_64 fr ++ rest := by
  simp only [linked,blocks,List.head?_cons,Option.map_some] at link
  simp only [NativeLower.prologue,on,Bool.not_true,Bool.false_eq_true,↓reduceIte,spec]
  split at link
  · rename_i n k rest eq
    simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at link
    obtain ⟨⟨wide,rfl⟩,rfl⟩ := link
    exact ⟨rest,by rw [ite_eq_left wide]; exact Option.some.inj eq⟩
  · rename_i rest eq
    have code := Option.some.inj eq
    simp only [Bool.and_eq_true,beq_iff_eq,Bool.or_eq_true] at link
    rw [link.1,ite_eq_right (by decide : ¬16 > 16)]
    by_cases zero : f.frame.bytes = 0
    · rw [zero]
      exact ⟨rest,code⟩
    have sub := link.2.resolve_left zero
    split at sub
    · rename_i n more
      rw [ite_eq_right (mt eq_of_beq zero)]
      have same := eq_of_beq sub
      rw [same] at code
      exact ⟨more,code⟩
    contradiction
  · contradiction

theorem entryPrologue (c : Context) (fr : NativeLower.Frame)
    (link : fr.link = linked c.fn.native) (spec : fr.spec = c.fn.native.frame) :
    ∃ b tail rest i j, c.fn.native.blocks = b :: tail ∧ b.id = 0 ∧
      b.code = NativeLower.prologue .x86_64 fr ++ rest ∧
      AtCode c c.fn.start i (NativeLower.prologue .x86_64 fr) ∧ AtCode c i j rest := by
  obtain ⟨b,tail,j,blocks,id,body⟩ := entryCode c
  have split : ∃ rest, b.code = NativeLower.prologue .x86_64 fr ++ rest := by
    cases on : fr.link with
    | true => exact framePrefix blocks (link.symm.trans on) fr on spec
    | false => exact ⟨b.code,by simp [NativeLower.prologue,on]⟩
  obtain ⟨rest,code⟩ := split
  rw [code] at body
  obtain ⟨i,first,more⟩ := cut body
  exact ⟨b,tail,rest,i,j,blocks,id,code,first,more⟩

end LambekX86Proof.Flat.Stitch
