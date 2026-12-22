import LambekX86Proof.ValFlatAnchoredLinear
import LambekX86Proof.ValFlatAnchoredAlloc

namespace LambekX86Proof.Flat.Stitch.Listing
open LambekBackend NativeLower RegAlloc LambekSpec

variable {xs ys : Code} {c : Ctx} {pt : Point} {d x y z : X86Reg} {w : IntWidth}
  {n : Nat} {op : AluOp} {a : AddrMode} {store : Bool}

private def GPR (ms : Copies.Moves NativeReg) :=
  ∀ m ∈ ms, ∃ s d, m = (.x86Gpr s,.x86Gpr d)

private theorem scheduled {ms : Copies.Moves NativeReg} (h : GPR ms) (k : Nat) :
    GPR (Copies.schedule (.x86Gpr .r11) k ms) := by
  induction k generalizing ms with
  | zero => intro m bad; cases bad
  | succ k ih =>
    cases ms with
    | nil => intro m bad; cases bad
    | cons m ms =>
      obtain ⟨s,d,rfl⟩ := h m (.head _)
      have rest : GPR ms := fun u mem => h u (.tail _ mem)
      rw [Copies.schedule]
      split
      · rename_i e eq
        intro u mem
        rcases List.mem_cons.mp mem with rfl|later
        · exact h _ (List.mem_of_find?_eq_some eq)
        exact ih (fun _ m => h _ (List.mem_of_mem_erase m)) _ later
      split
      · exact ih rest
      intro u mem
      rcases List.mem_cons.mp mem with rfl|later
      · exact ⟨_,_,rfl⟩
      rcases List.mem_cons.mp later with rfl|more
      · exact ⟨_,_,rfl⟩
      refine ih ?_ _ more
      intro v hit
      obtain ⟨pair,hm,rfl⟩ := List.mem_map.mp hit
      obtain ⟨_,_,rfl⟩ := rest _ hm
      unfold Copies.redirect
      split <;> exact ⟨_,_,rfl⟩

theorem Linear.shuffle {ms : Mem.Moves} (h : Mem.Scalar ms)
    (ok : NativeLower.shuffle .x86_64 n ms = .ok xs) : Linear xs := by
  rw [NativeLower.shuffle] at ok
  obtain ⟨_,_,gpr,vec,rfl⟩ := Mem.concatCons ok
  obtain ⟨_,_,vs,tail,rfl⟩ := Mem.concatCons vec
  have empty : ms.filter (fun (s,d,_) => s != d && s.bank == .vec) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro m hit
    obtain ⟨_,_,_,rfl⟩ := h _ hit
    simp [NativeReg.bank]
  rw [empty] at vs
  cases vs; cases tail
  simp only [List.reverse_nil,List.flatten_nil,List.append_nil]
  refine Linear.concat ?_ gpr
  intro m hit zs move
  obtain ⟨_,_,rfl⟩ := scheduled (ms := Mem.edges ms) (Mem.scalarEdges h) (Mem.edges ms).length m hit
  simp only [show (RegBank.gpr == RegBank.vec) = false by rfl,Bool.false_and,
    Bool.false_eq_true,↓reduceIte] at move
  exact Linear.mov move

theorem Linear.one (arch : c.arch = .x86_64)
    (ok : runtimeArgs c [.x86Gpr x] = .ok xs) : Linear xs := by
  rw [runtimeArgs,arch] at ok
  exact Linear.shuffle (ms := [(.x86Gpr x,.x86Gpr .rdi,.v128)]) (n := 0)
    (by intro m h; cases List.mem_singleton.mp h; exact ⟨_,_,_,rfl⟩) ok

theorem Linear.two (arch : c.arch = .x86_64)
    (ok : runtimeArgs c [.x86Gpr x,.x86Gpr y] = .ok xs) : Linear xs := by
  rw [runtimeArgs,arch] at ok
  refine Linear.shuffle (ms := [(.x86Gpr x,.x86Gpr .rdi,.v128),(.x86Gpr y,.x86Gpr .rsi,.v128)])
    (n := 0) ?_ ok
  intro m h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl <;> exact ⟨_,_,_,rfl⟩

theorem Linear.runtime (arch : c.arch = .x86_64) (name : String) :
    Linear (NativeLower.runtime c name) := by
  unfold NativeLower.runtime upper
  rw [arch]
  split <;> rfl

theorem Linear.alloc {u v b t : Nat} (arch : c.arch = .x86_64) (asgn : Hint.Assignments c pt)
    (ok : NativeLower.alloc c u v b t = .ok xs) : Linear xs := by
  rw [NativeLower.alloc] at ok
  obtain ⟨_,h,ok⟩ := bindResult ok
  obtain ⟨_,rfl⟩ := regX asgn h
  obtain ⟨_,h,ok⟩ := bindResult ok
  obtain ⟨_,rfl⟩ := regX asgn h
  obtain ⟨_,args,ok⟩ := bindResult ok
  obtain ⟨_,out,ok⟩ := bindResult ok
  rw [runtimeOut,arch] at out
  change (c.reg t true >>= fun q => NativeLower.mov q (.x86Gpr .rax)) = _ at out
  obtain ⟨_,rd,mv⟩ := bindResult out
  obtain ⟨_,rfl⟩ := regX asgn rd
  cases Except.ok.inj ok
  apply Linear.append
  · apply Linear.append
    · apply Linear.append (Linear.two arch args)
      rw [arch]
      change Linear (Mem.minimum b)
      unfold Mem.minimum
      split <;> rfl
    exact Linear.runtime arch _
  exact Linear.mov mv

end LambekX86Proof.Flat.Stitch.Listing
