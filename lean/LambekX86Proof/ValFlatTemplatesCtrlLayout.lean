import LambekX86Proof.ValFlatTemplatesCtrlRoom

namespace LambekX86Proof.Flat
open LambekBackend hiding Flags
open LambekSpec hiding Instr
open _root_.X86 _root_.X86.User _root_.X86.User.Linux RuntimeWP
open Alu

namespace Ctrl
variable {c : Context} {t u : FileRegs} {f : Flags} {v : V} {Q : Post}
  {i j n dest : Nat} {a : IntRegs} {r : X86Reg}

namespace PlacementProof
variable {text : Array Byte} {s z : Placement} {bs : List NativeBlock}

private def step (text : Array Byte) (b : NativeBlock) (s : Placement) :
    Option (ForInStep Placement) := do
  let (n,code) ← blockCode s.2.2 b
  let (off,rev) := place text s.2.2 s.2.1 (pad n ++ code)
  return .yield ((b.id,s.2.2+n)::s.1,rev,off)

private theorem more (i rev xs) : rev ⊆ (place text i rev xs).2 := by
  induction xs generalizing i rev with
  | nil => exact List.Subset.refl _
  | cons _ _ ih => exact fun _ h => ih _ _ (.tail _ h)

private theorem start (i rev xs) : (place text i rev xs).1 = startOf text i xs := by
  suffices ∀ rev', (place text i rev xs).1 = (place text i rev' xs).1 from this []
  induction xs generalizing i rev with
  | nil => intro; rfl
  | cons _ _ ih => intro; exact ih _ _ _

private theorem padded (text i n) : startOf text i (pad n) = i+n := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    change (place text (i+1) [_] (pad n)).1 = _
    rw [start,ih]; omega

private theorem slice {i rev xs sites} (incl : (place text i rev xs).2 ⊆ sites) :
    Slice text sites i xs := by
  intro pre n op post eq
  subst xs
  apply incl
  rw [placeAppend]
  exact more _ _ post (.head _)

private theorem run_ids (run : forIn bs s (step text) = some z) :
    z.1.reverse.map Prod.fst = s.1.reverse.map Prod.fst ++ bs.map NativeBlock.id ∧
    s.1 ⊆ z.1 ∧ s.2.1 ⊆ z.2.1 := by
  induction bs generalizing s with
  | nil =>
    rw [List.forIn_nil] at run
    cases run
    exact ⟨by simp,List.Subset.refl _,List.Subset.refl _⟩
  | cons b bs ih =>
    rw [List.forIn_cons] at run
    cases hit : blockCode s.2.2 b with
    | none => simp [step,hit] at run
    | some val =>
      obtain ⟨n,code⟩ := val
      simp only [step,hit,bind,pure,Option.bind_some] at run
      obtain ⟨ids,sub,mem⟩ := ih run
      exact ⟨by simpa using ids,fun _ h => sub (.tail _ h),(more ..).trans mem⟩

private theorem at_head {b : NativeBlock} (run : forIn (b::bs) s (step text) = some z) :
    ∃ (n : Nat) (code : Template) (y : Placement), blockCode s.2.2 b = some (n,code) ∧ (b.id,s.2.2+n) ∈ z.1.reverse ∧
      Slice text z.2.1 s.2.2 (pad n) ∧ Slice text z.2.1 (s.2.2+n) code ∧
      y.2.2 = startOf text (s.2.2+n) code ∧ forIn bs y (step text) = some z := by
  rw [List.forIn_cons] at run
  cases hit : blockCode s.2.2 b with
  | none => simp [step,hit] at run
  | some val =>
    obtain ⟨n,code⟩ := val
    simp only [step,hit,bind,pure,Option.bind_some] at run
    obtain ⟨_,sub,mem⟩ := run_ids run
    have parts := (slice mem).append
    rw [padded] at parts
    refine ⟨n,code,_,rfl,List.mem_reverse.mpr (sub (.head _)),parts.1,parts.2,?_,run⟩
    change (place text s.2.2 s.2.1 (pad n ++ code)).1 = _
    rw [placeAppend,padded,start]

private theorem at_tail {pre : List NativeBlock}
    (run : forIn (pre ++ bs) s (step text) = some z) :
    ∃ y, forIn bs y (step text) = some z := by
  induction pre generalizing s with
  | nil => exact ⟨_,run⟩
  | cons b pre ih =>
    obtain ⟨_,_,_,_,_,_,_,_,rest⟩ := at_head (bs := pre ++ bs) (b := b) run
    exact ih rest

theorem consecutive {fn : NativeFunc} {g : FlatFunc} {b : NativeBlock}
    {pre tail : List NativeBlock} {off}
    (layout : layoutFunc text off fn = some g) (seq : fn.blocks = pre ++ b::tail) :
    ∃ i j ts, g.labels.lookup b.id = some i ∧ native b.code = some ts ∧
      Slice text g.sites i ts ∧ j = startOf text i ts ∧
      ∀ next, tail.head? = some next → ∃ n, Slice text g.sites j (pad n) ∧
        g.labels.lookup next.id = some (j+n) := by
  unfold layoutFunc at layout
  simp only [bind,pure,Option.bind_eq_some_iff,Option.some.injEq] at layout
  obtain ⟨_,valid,⟨labels,rev,stop⟩,loop,_,_,rfl⟩ := layout
  have run : forIn fn.blocks ([],[],off) (step text) = some (labels,rev,stop) := loop
  have nd : (labels.reverse.map Prod.fst).Nodup := by
    have ids : labels.reverse.map Prod.fst = fn.blocks.map NativeBlock.id := (run_ids run).1
    rw [ids]
    simp [guard] at valid
    obtain ⟨_,_,_,unique⟩ := valid
    obtain ⟨_,hit⟩ := Option.isSome_iff_exists.mp unique
    simpa [Function.comp_def] using Verify.Table.make_keys_unique hit
  rw [seq] at run
  obtain ⟨s,rest⟩ := at_tail run
  obtain ⟨n,ts,y,code,mem,_,body,endAt,moreBlocks⟩ := at_head rest
  have sub : rev ⊆ (place text stop rev (pad (Phys.pad16 (stop-off)))).2.reverse :=
    fun _ h => List.mem_reverse.mpr (more _ _ _ h)
  simp only [blockCode,bind,pure,Option.bind_eq_some_iff,Option.some.injEq,Prod.mk.injEq] at code
  obtain ⟨_,_,parts,map,_,rfl⟩ := code
  refine ⟨_,y.2.2,_,Link.lookup nd mem,by rw [native,map]; rfl,body.mono sub,endAt,?_⟩
  intro next h
  cases tail with
  | nil => contradiction
  | cons x tail =>
    cases Option.some.inj h
    obtain ⟨m,_,_,_,hit,sl,_⟩ := at_head moreBlocks
    exact ⟨m,sl.mono sub,Link.lookup nd hit⟩

end PlacementProof

def planFor (fn : FuncId) (bs tail : List NativeBlock) : Plan :=
  let links := Flow.links fn bs
  let out := tail.foldr (Flow.emit fn links bs.length) []
  ⟨fn,links,bs.length,out.head?.map NativeBlock.id⟩

private theorem emit_tail (fn t n) (pre tail : List NativeBlock) :
    ∃ before, pre.foldr (Flow.emit fn t n) tail = before ++ tail := by
  induction pre with
  | nil => exact ⟨[],rfl⟩
  | cons b pre ih =>
    obtain ⟨before,eq⟩ := ih
    rw [List.foldr_cons,eq,Flow.emit]
    split
    · exact ⟨before,rfl⟩
    · exact ⟨_::before,rfl⟩

theorem forward_layout {b : NativeBlock} {bs pre tail : List NativeBlock}
    (seq : bs = pre ++ b::tail)
    (out : c.fn.native.blocks = NativeLower.forwardJumps c.fn.native.id bs)
    (keep : (Flow.links c.fn.native.id bs).get b.id = none) :
    let p := planFor c.fn.native.id bs tail
    ∃ i j, c.fn.labels.lookup b.id = some i ∧ AtCode c i j (p.finish b.code) ∧ Layout c p j := by
  let fn := c.fn.native.id
  let t := Flow.links fn bs
  let after := tail.foldr (Flow.emit fn t bs.length) []
  let p := planFor fn bs tail
  have localEq : Flow.emit fn t bs.length b after = {b with code := p.finish b.code}::after := by
    change t.get b.id = none at keep
    rw [Flow.emit,keep]
    simp only [Option.isSome_none,Bool.false_eq_true,↓reduceIte]
    change _ = {b with code := (match after.head?.map NativeBlock.id with
      | none => p.map b.code | some k => Flow.fallthrough fn k (p.map b.code))}::after
    cases after.head? <;> rfl
  have blocks : c.fn.native.blocks = (pre ++ b::tail).foldr (Flow.emit fn t bs.length) [] := by
    rw [out,Flow.replay]; exact congrArg (fun xs => xs.foldr (Flow.emit fn t bs.length) []) seq
  rw [List.foldr_append,List.foldr_cons,localEq] at blocks
  obtain ⟨before,eq⟩ := emit_tail fn t bs.length pre ({b with code := p.finish b.code}::after)
  obtain ⟨_,_,placed,_⟩ := flatLayout_placed c.placed
  obtain ⟨i,j,ts,loc,body,sl,last,pads⟩ :=
    PlacementProof.consecutive (placed.lookup c.member).2 (blocks.trans eq)
  refine ⟨i,j,loc,⟨ts,body,sl,last⟩,rfl,?_⟩
  intro id off next target
  obtain ⟨d,h,rfl⟩ := Option.map_eq_some_iff.mp
    (show after.head?.map NativeBlock.id = some id from next)
  obtain ⟨n,pad,addr⟩ := pads d h
  exact ⟨n,pad,Option.some.inj (target.1.symm.trans addr)⟩

end Ctrl
end LambekX86Proof.Flat
