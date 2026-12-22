import LambekX86Proof.ValFlatAnchoredStarts
import LambekX86Proof.ValFlatAnchoredLaunch

namespace LambekX86Proof.Flat.Stitch
open LambekBackend

/-- Both main entry conventions reach the same body invariant used
after ordinary calls. The continuation records the suspended callers. -/
theorem transfers {view : ElfView} {l : FlatLayout} {m : MSSAProg}
    (r : Run view l m) : r.AnchoredTransfers (activeAt r) := by
  have enter : Starts r := starts r
  refine ⟨?_,body enter.enters⟩
  intro t a v path first
  refine first.user path ?_
  rintro b y ⟨guarded,trace,fn,f,mem,main,id,anchor,a,v,bp,p,launch⟩
  change r.LaunchPath t fn f mem a v bp b y at launch
  obtain ⟨_,dock⟩ := launch.dock main id p anchor guarded trace
  exact Run.Fragment.seq (enter path dock) (fun d z h => body enter.enters t d z path h)

end LambekX86Proof.Flat.Stitch
