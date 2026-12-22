import LambekX86Proof.ValFlatTransferStart
import LambekX86Proof.ValFlatTransferExample

namespace LambekX86Proof.Flat.Stitch.EmptyEntry
open LambekBackend RegAlloc
open _root_.X86 _root_.X86.User _root_.X86.User.Linux RuntimeWP Ctrl

def second : NativeBlock := ⟨1,[.xv (.movImm32 .rax 252),.x .ret]⟩
def lowered : NativeFunc := ⟨0,⟨0,16,[],false⟩,[⟨0,[]⟩,second]⟩

variable {view : ElfView} {l : FlatLayout} {r : Run view l prog}
  {f : FlatFunc} {mem : f ∈ l.funcs}

private theorem address {text} (layout : layoutFunc text f.start lowered = some f) :
    f.labels.lookup 1 = some f.start := by
  unfold layoutFunc at layout
  simp only [bind,pure,Option.bind_eq_some_iff,Option.some.injEq] at layout
  obtain ⟨_,_,⟨labels,rev,stop⟩,loop,_,_,last⟩ := layout
  have lab : labels = [(1,f.start),(0,f.start)] := by
    exact (congrArg Prod.fst (Option.some.inj loop)).symm
  have eq := congrArg FlatFunc.labels last
  rw [← eq]
  change labels.reverse.lookup 1 = _
  rw [lab]
  rfl

theorem code (r : Run view l prog) (mem : f ∈ l.funcs) (result : f.native = lowered) :
    ∃ j, AtCode (r.context f mem) f.start j second.code := by
  have layout := ((flatLayout_placed r.layout).choose_spec.2.1.lookup mem).2
  rw [result] at layout
  obtain ⟨i,j,ts,loc,body,sl,last,_⟩ :=
    PlacementProof.consecutive (pre := [⟨0,[]⟩]) (b := second) (tail := []) layout rfl
  have eq : i = f.start := Option.some.inj (loc.symm.trans (address layout))
  subst i
  exact ⟨j,ts,body,sl,last⟩

end LambekX86Proof.Flat.Stitch.EmptyEntry
