import LambekX86Proof.ValFlatAnchoredBinder
import LambekX86Proof.ValFlatAnchoredArmScript

namespace LambekX86Proof.Flat.Stitch.Listing
open LambekBackend NativeLower RegAlloc Ctrl

variable {ctx : Alu.Context} {fn : MSSAFunc} {fr : Frame} {c : Ctx} {pt bp : Point}
  {bs : List NativeBlock} {s : Out} {b n : MSSAExpr} {ps : MPorts} {j : Nat}
  {env : Scope} {off i rank hops : Nat}

theorem ContextOK.bind {m} (h : ContextOK m fn fr c) (env : Scope) (l ps) :
    ContextOK m fn fr (bindTarget c env l ps).1 ∧
    (bindTarget c env l ps).2.joins = env.joins ∧
    (bindTarget c env l ps).2.back = env.back := by
  unfold bindTarget
  split
  · exact ⟨h.wide _,rfl,rfl⟩
  exact ⟨h,rfl,rfl⟩

theorem Script.join (h : ContextOK ctx.prog fn fr c) (mem : fn ∈ ctx.prog.funcs)
    (get : (liveness ctx.prog.arch fn)[s.site]? = some pt)
    (binder : (liveness ctx.prog.arch fn)[s.site+1+Live.count n]? = some bp)
    (empty : (fn.shrinkWrap.saves.lookup (s.site+1+Live.count n)).getD [] = [])
    (here : Cursor ctx bs s off i rank hops)
    (valid : checkScalarExpr ctx.prog (.jp j ps b n) = true)
    (script : Script bs c env s (.jp j ps b n)) :
    ∃ ys k labels next d x, labels.joins = env.joins ∧ labels.back = env.back ∧
      sequence fr true (savesAt fn s) = .ok ys ∧ AtCode ctx i k ys ∧
      next.site = s.site+1 ∧ Cursor ctx bs next off k rank hops ∧
      Script bs c {labels with joins := labels.joins.put j (s.fresh,ps)} next n ∧
      ContextOK ctx.prog fn fr d ∧ x.site = s.site+1+Live.count n+1 ∧
      x.rev = [] ∧ x.label = s.fresh ∧ Script bs d labels x b ∧
      s.fresh ∈ bs.map NativeBlock.id := by
  obtain ⟨body,more⟩ := Bool.and_eq_true_iff.mp valid
  obtain ⟨out,run,done⟩ := script
  rw [expr] at run
  obtain ⟨⟨d,u⟩,atSite,run⟩ := bindResult run
  dsimp only at run
  obtain ⟨_,_,_,ys,save,rfl⟩ := h.enter get atSite
  obtain ⟨v,cont,run⟩ := bindResult run
  obtain ⟨⟨g,z⟩,entered,rest⟩ := bindResult run
  dsimp only at rest
  have prior := done.before ((Extends.entered entered).trans (.expression rest))
  have plain := Straight.saves (Shrink.atSite (checkFlatX86_sw ctx.valid)
    (checkFlatX86_iff.mp ctx.valid).1 mem s.site) save
  let next : Out := {s.emit ys with site := s.site+1,fresh := s.fresh+1}
  obtain ⟨k,span,cursor⟩ := Cursor.advance (t := next) here plain rfl rfl rfl
    (Keeps.expression more cont) prior
  have index : v.site = s.site+1+Live.count n := Live.emitted more cont
  rw [← index] at binder empty
  obtain ⟨_,_,_,zs,protectedAt,rfl⟩ := h.enter (s := v.start s.fresh) binder entered
  change sequence fr true ((fn.shrinkWrap.saves.lookup v.site).getD []) = .ok zs at protectedAt
  rw [empty] at protectedAt
  have nil : ([] : Code) = zs := Except.ok.inj protectedAt
  subst zs
  obtain ⟨dh,joins,back⟩ := h.bind env s.fresh ps
  have hit := Script.label ⟨_,rest,done⟩ body
  exact ⟨_,_,_,next,_,_,joins,back,save,span,rfl,cursor,⟨_,cont,prior⟩,
    dh,congrArg (·+1) index,rfl,rfl,⟨_,rest,done⟩,hit⟩

end LambekX86Proof.Flat.Stitch.Listing
