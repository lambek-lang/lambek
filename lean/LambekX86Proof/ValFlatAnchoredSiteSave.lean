import LambekX86Proof.ValFlatAnchoredSuccessor

/-! Enter the allocation site, extending the saved-register bank before
any transient operand is assigned. -/
namespace LambekX86Proof.Flat.Stitch
open LambekBackend RegAlloc
open _root_.X86 _root_.X86.User _root_.X86.User.Linux RuntimeWP Ctrl

variable {view : ElfView} {l : FlatLayout} {m : MSSAProg} {r : Run view l m} {pt : Point}
  {fn : MSSAFunc} {fr : NativeLower.Frame} {s : MSSAState} {entry a : IntRegs} {v y : V}
  {sp i j start low stop : Nat} {map : HeapMap} {prior : List Nat} {xs : List Nat}
  {rs : List NativeReg} {f : FlatFunc} {mem : f ∈ l.funcs} {ys : NativeLower.Code} {Q : Post}

theorem keepSpills (bounds : Spill.Bounds fn fr start low stop)
    (above : Above r.fp v y (sp+low))
    (regs : RegsRel r.fp v a s.toMSSACore fn fr sp xs) (rip : U64) :
    RegsRel r.fp y {a with rip} s.toMSSACore fn fr sp xs := by
  intro u hit
  obtain ⟨val,w,loc,get,rel,home,atLoc⟩ := regs u hit
  refine ⟨_,_,_,get,rel,home,?_⟩
  cases loc with
  | reg g => cases g <;> exact atLoc
  | remat => exact atLoc
  | spill k cl =>
    cases cl <;> try contradiction
    obtain ⟨off,h,read⟩ := atLoc
    exact ⟨_,h,above (Nat.add_le_add_left (bounds.bank.word _ _ h).1 _) read⟩

theorem FrameAt.protect (old : FrameAt r fn fr sp entry map (Live.saved fn prior) xs s a v)
    (path : Reached view l m r.base s) (site : pt ∈ liveness m.arch fn)
    (sub : pt.liveIn ⊆ xs)
    (saved : SW.savedAt fn.shrinkWrap pt =
      Live.saved fn prior ++ (fn.shrinkWrap.saves.lookup i).getD [])
    (plan : sequence fr true ((fn.shrinkWrap.saves.lookup i).getD []) = .ok ys)
    {k : Nat} (span : AtCode (r.context f mem) k j ys) (ip : a.rip = pc view r.base k)
    (next : ∀ b y, FrameAt r fn fr sp entry map (SW.savedAt fn.shrinkWrap pt) pt.liveIn s b y →
      b.rip = pc view r.base j → Above r.fp v y (sp+fr.spec.bytes) →
      r.block Q b y) : r.block Q a v := by
  let cur := old.current
  have member := cur.area.member
  obtain ⟨start,low,stop,bounds,_⟩ := Spill.checked r.valid member cur.area.plan
  have sw := checkFlatX86_sw r.valid
  have cal := Shrink.atSite sw (checkFlatX86_iff.mp r.valid).1 member i
  have nd := Shrink.once sw member site
  rw [saved] at nd
  have back : (a.gpr.get .rsp).toNat = sp := old.rsp
  have ready := old.saved
  rw [← back] at ready
  refine Run.saveList (sp := a.gpr.get .rsp) path cur.ambient cur.code
    (by rw [back]; exact cur.area.lo) (by rw [back]; exact cur.area.hi)
    (by rw [back]; exact Nat.le_trans cur.text cur.area.lo)
    (by rw [back]; exact cur.aligned) bounds.saves cal nd ready plan span ip rfl ?_
  intro y writes bank
  rw [back] at writes bank
  have high := bounds.bank.le
  have after := cur.privateStores bounds writes (by omega) (by omega)
  refine next _ y ⟨after,old.abi,old.rsp,?_,
    hiddenBelow old.abi old.hidden bounds.saves writes.keepBelow,?_⟩ rfl ?_
  · rw [saved]; exact bank
  · have regs := keepSpills (r := r) (s := s) bounds writes.above old.regs (pc view r.base j)
    exact fun u h => regs u (sub h)
  exact fun addr => writes.above (Nat.le_trans (Nat.add_le_add_left bounds.saves.hi sp) addr)

end LambekX86Proof.Flat.Stitch
