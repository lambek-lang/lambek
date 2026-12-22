import LambekX86Proof.ValFlatAnchoredBatch

namespace LambekX86Proof.Flat.Stitch.Copy
open LambekBackend NativeLower RegAlloc LambekSpec
open _root_.X86 _root_.X86.User _root_.X86.User.Linux RuntimeWP

variable {view : ElfView} {m : MSSAProg} {fn : MSSAFunc} {fr : Frame} {pt : Point}
  {low stop start limit stage n x y k : Nat} {s d : HomeSlot} {g : NativeReg}
  {xs ys : List Nat} {ps : MPorts} {slots : List CallSlot} {ms : List HomeMove}
  {c : Ctx} {out : Code} {a : IntRegs} {v : V} {z sp w : U64} {fp : Footprint}
  {core : MSSACore} {q : RematRecipe}
open Ctrl
variable {l : FlatLayout} {r : Run view l m} {state : MSSAState}
  {f : FlatFunc} {mem : f ∈ l.funcs} {i j cursor : Nat} {b : IntRegs} {u : V}
  {Q : Post} {src : X86Reg} {rs : RegEnv}

structure Bypass (c : Ctx) (fp : Footprint) (sp : U64) (a b : IntRegs) (v u : V)
    (low stop : Nat) (ys : List Nat) : Prop where
  bp : b.gpr.get .rbp = a.gpr.get .rbp
  keep : ∀ s, Normal low stop s → Avoids c ys s → ∀ z,
    original fp sp a v c.fr.stage s z → original fp sp b u c.fr.stage s z

theorem protectedDef {g : X86Reg} (ok : checkFlatX86 view m = true)
    (member : c.f ∈ m.funcs) (site : pt ∈ liveness m.arch c.f)
    (cs : CalleeSaved (reg g)) (defn : x ∈ pt.defs)
    (home : Home c.f c.fr x (.reg (.x86Gpr g))) :
    NativeReg.x86Gpr g ∈ writes (targetABI m.arch c.f.cc) c.f.classes (homes c.f) pt := by
  have abi := (checkAlloc_respects_abi (checkFlatX86_alloc ok) member).1
  have point := List.all_eq_true.mp (Bool.and_eq_true_iff.mp abi).2 _ site
  have done := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp point).1).2
  obtain ⟨⟨ins,outs⟩,temp⟩ := Option.isSome_iff_exists.mp done
  rw [(checkFlatX86_iff.mp ok).1] at temp ⊢
  let d := {c with h := homes c.f,ins,outs}
  apply Hint.covered (c := d) rfl temp cs
  cases home with
  | reg get =>
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_filterMap.mpr
      ⟨x,defn,by simp [d,regAt,get]⟩))

theorem Bypass.saved {entry : IntRegs} (keep : Bypass c fp sp a b v u low stop pt.defs)
    (ok : checkFlatX86 view m = true) (member : c.f ∈ m.funcs) (site : pt ∈ liveness m.arch c.f)
    (saved : SavedRel fp u c.fr sp.toNat entry a (SW.savedAt c.f.shrinkWrap pt)) :
    SavedRel fp u c.fr sp.toNat entry b (SW.savedAt c.f.shrinkWrap pt) := by
  apply saved.written (checkFlatX86_sw ok) member site
  intro g cs no
  by_cases same : g = .rbp
  · subst g; exact keep.bp
  have free : Alu.Usable g := by
    unfold CalleeSaved at cs
    cases g <;> first | (unfold Alu.Usable; decide) |
      (simp [toX86Gpr,X86Reg.encoding,_root_.X86.Gpr.ofNumber,_root_.X86.Gpr.ofBits] at cs)
  refine keep.keep (.reg (.x86Gpr g)) ⟨g,rfl,free,same⟩ ?_ _ rfl
  rintro x hit _ home rfl
  exact no (protectedDef ok member site cs hit home)

theorem Bypass.through {dst : MSSACore}
    (keep : Bypass c fp sp a b v u low stop pt.defs)
    (ok : checkFlatX86 view m = true) (member : c.f ∈ m.funcs) (site : pt ∈ liveness m.arch c.f)
    (bank : Spill.Bank low stop c.fr.spills) (hi : sp.toNat+stop ≤ 2^47)
    (old : RegsRel fp v a core c.f c.fr sp.toNat pt.through)
    (same : ∀ x ∈ pt.through, dst.regs.find? x = core.regs.find? x)
    (heap : dst.heap = core.heap) : RegsRel fp u b dst c.f c.fr sp.toNat pt.through := by
  intro x hit
  obtain ⟨val,w,loc,get,rel,hw,read⟩ := old x hit
  refine ⟨_,_,_,(same x hit).trans get,heap.symm ▸ rel,hw,?_⟩
  have push : ∀ h, Home c.f c.fr x h → HomeRel fp u b dst c.fr sp.toNat w loc := by
    intro h first
    have avoid : Avoids c pt.defs h := by
      intro y mem d home
      have ne : x ≠ y := by
        intro e
        have miss : x ∉ pt.defs := by simpa using (List.mem_filter.mp hit).2
        exact miss (e.symm ▸ mem)
      exact first.diff home bank.separate (checkAlloc_no_interference (checkFlatX86_alloc ok)
        member site (xs := pt.defs ++ pt.through) (by simp [V4.cliques])
        (List.mem_append_right _ hit) (List.mem_append_left _ mem) ne)
    exact (first.relate ok member bank hi hw).mpr (keep.keep _ (first.normal ok member bank)
      avoid _ ((first.relate ok member bank hi hw).mp read))
  cases loc with
  | reg g => exact push _ (.reg hw)
  | spill k cl w =>
    cases cl <;> try contradiction
    obtain ⟨off,slot,_⟩ := read
    exact push _ (.mem hw slot)
  | remat q =>
    rw [HomeRel,sameRecipe heap (scalarHome ok member hw)]
    exact read

end LambekX86Proof.Flat.Stitch.Copy
