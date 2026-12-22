import LambekX86Proof.ValFlatAnchoredBinary
import LambekX86Proof.ValFlatTemplatesAluResult

/-! Lift the balanced templates to Linux stack accesses. The register
effects and arithmetic facts are the ones proved by Flat.Alu. -/
namespace LambekX86Proof.Flat.Stitch.ScratchAlu
open LambekBackend hiding Flags
open LambekSpec hiding Instr
open _root_.X86 _root_.X86.User _root_.X86.User.Linux RuntimeWP Alu
open LambekBackend.X86 (unary Atom push pop copy extend mov tmp)

theorem Saves.popInside (t : FileRegs) :
    Saves 16 (atoms ([push .rax] ++ ([push .rdx] ++ Alu.popInside ++ [pop .rdx]) ++ [pop .rax])) t
      (t.set .r11 (weight t)) := by
  generalize hw : weight t = w
  refine Saves.wrap (n := 8) ?_ ?_ ?_
  · rfl
  · rfl
  intro p
  refine ⟨((t.set .r11 w).set .rsp p).set .rax w,?_,rfl,fun g h ax => by simp [show reg .rax = Gpr.rax by rfl] at ax; simp [Table.get_set',h,ax]⟩
  refine Saves.wrap (n := 0) ?_ ?_ ?_
  · rfl
  · rfl
  intro q
  obtain ⟨z,run,eq,eqA,frame⟩ := popEntry ((t.set .rsp p).set .rsp q)
  have ew : weight ((t.set .rsp p).set .rsp q) = w := by
    unfold weight at hw ⊢
    simp only [Table.get_set',reduceCtorEq,↓reduceIte]; exact hw
  rw [ew] at eq eqA
  refine ⟨z,effect run,frame .rsp (by decide),?_⟩
  intro g sp dx
  change g ≠ Gpr.rdx at dx
  by_cases ax : g = .rax
  · subst g
    exact eqA
  by_cases tmp : g = .r11
  · subst g; exact eq
  rw [frame g (by simp [ax,dx,tmp])]
  simp [Table.get_set',tmp,sp,ax]

theorem Writes.population (w : IntWidth) (t : FileRegs) (d x : X86Reg) :
    Writes (native [.x (.unop (.popcnt w) d x)]) t d
      (evalUnOp .w64 (.popcnt w) ⟨t.get (reg x)⟩).toBitVec := by
  have a := Effect.extend w t .r11 x
  have b := Saves.pre a (Saves.popInside _) rfl
  have run := b.post (Effect.copy _ d .r11)
  rw [← atoms_append,← atoms_append] at run
  have eq : LambekBackend.X86.lower none (.unop (.popcnt w) d x) =
      LambekBackend.X86.plain (LambekBackend.X86.extend w .r11 x ++
        ([push .rax] ++ ([push .rdx] ++ Alu.popInside ++ [pop .rdx]) ++ [pop .rax]) ++ copy d .r11) := by
    change LambekBackend.X86.plain (LambekBackend.X86.population w d x) = _
    congr 1
    simp only [LambekBackend.X86.population,List.append_assoc]
    rfl
  have ok := (run.plain eq).weaken (by decide : 16 ≤ headroom)
  simp only [weight,show reg .r11 = Gpr.r11 by rfl,Table.get_set_self,set_twice] at ok
  rw [popEval]
  refine ⟨_,ok,Table.get_set_self ..,?_⟩
  intro g h
  simp at h
  simp [Table.get_set',h.1,h.2.2]

theorem Writes.unary (op : UnOp) (t : FileRegs) (d x : X86Reg) :
    Writes (native [.x (.unop op d x)]) t d (evalUnOp .w64 op ⟨t.get (reg x)⟩).toBitVec := by
  cases op with
  | popcnt w => exact Writes.population w t d x
  | clz w => exact Writes.ofEffect ((Effect.countZeros true w d x t).plain rfl)
  | ctz w => exact Writes.ofEffect ((Effect.countZeros false w d x t).plain rfl)
  | bswap w => rw [swapEval]; exact Writes.ofEffect ((Effect.swap w t d x).plain rfl)
  | bnot w => rw [bnotEval]; exact Writes.ofEffect ((Effect.bnot w t d x).plain rfl)
  | trunc w => rw [evalUnOp,← clip_word]; exact Writes.ofEffect (Effect.trunc t w d x)
  | sext w =>
    rw [sextEval]
    cases w with
    | u64 =>
      rw [show IntWidth.u64.bitWidth = 64 by rfl,BitVec.setWidth_eq,BitVec.signExtend_eq]
      exact Writes.ofEffect ((Effect.copy t d x).plain rfl)
    | u8 | u16 | u32 =>
      apply Writes.ofEffect
      apply Effect.plain _ rfl
      apply Effect.atom rfl
      intro _ _
      exact Run.one (fun _ => rfl) fun k => .extend _ _ _ (k _ trivial)

end LambekX86Proof.Flat.Stitch.ScratchAlu
