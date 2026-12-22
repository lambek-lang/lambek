import LambekX86Proof.ValFlatAnchoredClobbers
import LambekX86Proof.ValFlatAnchoredInputs

namespace LambekX86Proof.Flat.Stitch.Hint
open LambekBackend RegAlloc
open _root_.X86 _root_.X86.User _root_.X86.User.Linux RuntimeWP

variable {view : ElfView} {m : MSSAProg} {pt : Point} {c : NativeLower.Ctx}
  {x : Nat} {u : X86Reg} {s : MSSACore} {a b : IntRegs} {op : MSSAInstr}

theorem live (hit : x ∈ pt.through) : x ∈ pt.liveIn := by
  by_cases mem : x ∈ pt.uses.eraseDups
  · exact List.mem_append_left _ mem
  exact List.mem_append_right _ (List.mem_filter.mpr ⟨hit,by simp [mem]⟩)

theorem usable (good : Allowed (.x86Gpr u)) : Alu.Usable u := by
  obtain ⟨_,eq,ok,_⟩ := good
  cases eq
  exact ok

theorem noScratch (good : Alu.Usable u)
    (fixedAt : pt.constraint = fixed .x86_64 op false)
    (no : NativeReg.x86Gpr u ∉ pt.constraint.clobbers) : reg u ∉ Alu.scratchRegs op := by
  have nt : reg u ≠ Gpr.r10 := fun h => good.2.1 (toX86Gpr_injective (s := .r10) h)
  have nx : reg u ≠ Gpr.r11 := fun h => good.2.2 (toX86Gpr_injective (s := .r11) h)
  unfold Alu.scratchRegs
  split
  · rename_i d magic shift rem sign x z
    unfold Alu.temps
    split
    · simp [nt,nx]
    rename_i large
    rw [fixedAt,fixed] at no
    have eq : (!sign && d.toNat != 0 && d.toNat &&& (d.toNat-1) == 0) ≠ true := by
      simpa only [ISel.powerOfTwo,Bool.and_assoc] using large
    simp [eq] at no
    have na : reg u ≠ Gpr.rax := fun h => no.1 (toX86Gpr_injective (s := .rax) h)
    have nd : reg u ≠ Gpr.rdx := fun h => no.2 (toX86Gpr_injective (s := .rdx) h)
    simp [Alu.divTemps,nt,nx,na,nd]
  · simp
  simp [nt,nx]

structure PointOK (m : MSSAProg) (c : NativeLower.Ctx) (pt : Point) : Prop
    extends Assignments c pt where
  alloc : checkAlloc m = true
  sw : verifySW m = true
  arch : m.arch = .x86_64
  member : c.f ∈ m.funcs
  site : pt ∈ liveness m.arch c.f
  temps : temporaries (targetABI .x86_64 c.f.cc) c.f.classes c.h pt = some (c.ins,c.outs)

namespace PointOK
variable (ok : PointOK m c pt)
include ok

theorem protectedReg (cs : CalleeSaved (reg u)) (w : Written c pt (.x86Gpr u)) :
    NativeReg.x86Gpr u ∈ SW.savedAt c.f.shrinkWrap pt := by
  apply (verifySW_balanced ok.sw ok.member ok.site).1
  rw [ok.arch]
  exact covered ok.home ok.temps cs w

theorem avoid (hit : x ∈ pt.through) (home : regAt c.h x = some (.x86Gpr u)) :
    NativeReg.x86Gpr u ∉ pt.constraint.clobbers := by
  have abi := (checkAlloc_respects_abi ok.alloc ok.member).1
  simp only [V4.respectsABI,Bool.and_eq_true] at abi
  have h := List.all_eq_true.mp (Bool.and_eq_true_iff.mp (List.all_eq_true.mp abi.2 pt ok.site)).2 _ hit
  rw [V4.survives,← ok.home,home] at h
  intro mem
  simp [mem] at h

theorem different (hit : x ∈ pt.through) (home : regAt c.h x = some (.x86Gpr u))
    (d : Nat) (defd : d ∈ pt.defs) (z : X86Reg) (out : c.reg d true = .ok (.x86Gpr z)) :
    reg u ≠ reg z := by
  intro eq
  cases toX86Gpr_injective eq
  have ne : x ≠ d := by
    rintro rfl
    have := (List.mem_filter.mp hit).2
    simp [defd] at this
  have bad := checkAlloc_no_interference ok.alloc ok.member ok.site
    (xs := pt.defs ++ pt.through) (.tail _ (.tail _ (.head _)))
    (List.mem_append_right _ hit) (List.mem_append_left _ defd) ne
  rw [NativeLower.Ctx.reg] at out
  cases whereD : regAt c.h d with
  | none =>
    simp only [whereD,↓reduceIte] at out
    split at out <;> try contradiction
    rename_i g find
    cases out
    obtain ⟨l,r,parts,_⟩ := List.lookup_eq_some_iff.mp find
    exact (ok.outputs.assigned d _ (by rw [parts]; simp)).2.2.2
      (List.mem_filterMap.mpr ⟨x,List.mem_append_left _ hit,home⟩)
  | some g =>
    rw [whereD] at out
    cases out
    simp [V4.separate,← ok.home,resident home,resident whereD] at bad

theorem preserved (loaded : Mem.Loaded s c.ins a b) (hit : x ∈ pt.through)
    (home : regAt c.h x = some (.x86Gpr u)) : b.gpr.get (reg u) = a.gpr.get (reg u) :=
  loaded.2 _ (ok.excludes (live hit) home)

end PointOK
end LambekX86Proof.Flat.Stitch.Hint
