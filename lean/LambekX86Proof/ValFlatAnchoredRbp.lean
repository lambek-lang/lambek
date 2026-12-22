import LambekX86Proof.ValFlatAnchoredBasePointer

namespace LambekX86Proof.Flat.Stitch
open LambekBackend RegAlloc LambekSpec
open _root_.X86 _root_.X86.User _root_.X86.User.Linux RuntimeWP Ctrl

variable {view : ElfView} {l : FlatLayout} {m : MSSAProg} {r : Run view l m} {pt : Point}
  {h g : RawHeap} {map updated : HeapMap} {fp : Footprint} {v y : V}
  {ss : MSSASlots} {limit sp top low high i n k cost off addr al : Nat} {b : AllocBlock}
  {s t : MSSAState} {op : MSSAInstr} {e : MSSAExpr} {core dst : MSSACore}
  {fn : MSSAFunc} {fr : NativeLower.Frame} {machine' : MSSAMachine} {log : List UInt64}
variable {cursor first ret next : Nat} {p target : U64}
variable {f : FlatFunc} {mem : f ∈ l.funcs} {a d : IntRegs} {bp : U64}
variable {caller entry : IntRegs} {returnAddr : U64}

namespace BasePointer

theorem protectedReg (fr : NativeLower.Frame) (ok : checkFlatX86 view m = true) (member : fn ∈ m.funcs)
    (site : pt ∈ liveness m.arch fn) :
    NativeReg.x86Gpr .rbp ∉ writes (targetABI .x86_64 fn.cc) fn.classes (homes fn) pt := by
  let a := targetABI .x86_64 fn.cc
  have eq : writes a fn.classes (homes fn) pt =
      (let pair := (Hint.compute a fn.classes (homes fn) pt).getD ([],[])
       let rs := pt.defs.filterMap (regAt (homes fn)) ++ (pair.1 ++ pair.2).map Prod.snd ++
         pt.constraint.clobbers
       ((if pt.cross then [] else []) ++ rs.filter a.calleeSaved.contains).eraseDups) := rfl
  change _ ∉ writes a _ _ _
  rw [eq,Hint.compute_eq]
  have abi := (checkAlloc_respects_abi (checkFlatX86_alloc ok) member).1
  have good := List.all_eq_true.mp (Bool.and_eq_true_iff.mp abi).2 _ site
  obtain ⟨⟨ins,outs⟩,tmp⟩ := Option.isSome_iff_exists.mp
    (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp good).1).2
  rw [(checkFlatX86_iff.mp ok).1] at tmp
  change temporaries a _ _ _ = _ at tmp
  rw [tmp]
  simp only [ite_self,List.nil_append,List.mem_eraseDups,Option.getD_some]
  intro hit
  rcases List.mem_append.mp (List.mem_filter.mp hit).1 with before|constraint
  · have no : ¬Hint.Allowed (.x86Gpr .rbp) := fun h => by obtain ⟨_,eq,_,ne⟩ := h; cases eq; exact ne rfl
    rcases List.mem_append.mp before with defs|temps
    · obtain ⟨x,_,get⟩ := List.mem_filterMap.mp defs
      exact no (Hint.located ok member get)
    obtain ⟨⟨x,g⟩,mem,eq⟩ := List.mem_map.mp temps
    cases eq
    by_cases ordinary : pt.ordinary = true
    · let c := {initialCtx m fn fr with ins,outs}
      have asgn := Hint.assignments (c := c) (pt := pt) ok member rfl ordinary
        (by rw [(checkFlatX86_iff.mp ok).1]; exact tmp)
      rcases List.mem_append.mp mem with input|output
      · exact no (asgn.inputs.assigned x _ input).2.2.1
      exact no (asgn.outputs.assigned x _ output).2.2.1
    rw [← Hint.compute_eq,Hint.compute,ite_eq_right ordinary] at tmp
    cases tmp
    contradiction
  exact point site constraint

theorem notSaved (fr : NativeLower.Frame) (ok : checkFlatX86 view m = true) (member : fn ∈ m.funcs)
    (i : Nat) : NativeReg.x86Gpr .rbp ∉ (fn.shrinkWrap.saves.lookup i).getD [] := by
  intro hit
  have valid := List.all_eq_true.mp (checkFlatX86_sw ok) fn member
  simp only [SW.valid,Bool.and_eq_true] at valid
  cases eq : fn.shrinkWrap.saves.lookup i with
  | none => rw [eq] at hit; contradiction
  | some xs =>
    rw [eq] at hit
    have check := List.all_eq_true.mp valid.1.1.2 _ (lookupMember eq)
    obtain ⟨p,hp,wrote⟩ := List.any_eq_true.mp (List.all_eq_true.mp
      (Bool.and_eq_true_iff.mp check).2 _ hit)
    have mem := List.contains_iff_mem.mp (Bool.and_eq_true_iff.mp wrote).2
    rw [(checkFlatX86_iff.mp ok).1] at mem
    exact protectedReg fr ok member hp mem

theorem fixed (ok : checkFlatX86 view m = true) (member : fn ∈ m.funcs)
    (saved : SavedRel fp v fr sp entry a (SW.savedAt fn.shrinkWrap pt)) :
    a.gpr.get .rbp = entry.gpr.get .rbp := by
  have miss : NativeReg.x86Gpr .rbp ∉ SW.savedAt fn.shrinkWrap pt := by
    intro hit
    obtain ⟨i,_,h⟩ := List.mem_flatMap.mp hit
    exact notSaved fr ok member i h
  have read := saved .rbp (.inr (.inl rfl))
  rw [ite_eq_right miss] at read
  exact read

end BasePointer

end LambekX86Proof.Flat.Stitch
