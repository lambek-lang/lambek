import LambekX86Proof.ValFlatAnchoredSpot
import LambekX86Proof.ValFlatAnchoredLineSimple

/-! Synchronize a raw Out with a normalized control-flow position. Each
prefix advance is derived from the committed listing, even when the
whole raw block has been redirected elsewhere. -/
namespace LambekX86Proof.Flat.Stitch.Listing
open LambekBackend NativeLower RegAlloc Ctrl

structure ContextOK (m : MSSAProg) (fn : MSSAFunc) (fr : Frame) (c : Ctx) : Prop where
  arch : c.arch = .x86_64
  func : c.f = fn
  abi : c.abi = targetABI m.arch fn.cc
  frame : c.fr = fr
  homes : c.h = RegAlloc.homes fn
  points : c.points = (liveness m.arch fn).toArray
  cold : c.bmi2 = false

abbrev Cursor (ctx : Alu.Context) (bs : List NativeBlock) (s : Out) :=
  Spot ctx bs s.label s.rev.reverse

def Script (bs : List NativeBlock) (c : Ctx) (env : Scope) (s : Out) (e : MSSAExpr) :=
  ∃ t, NativeLower.expr c env s e = .ok t ∧ Committed t bs

variable {m : MSSAProg} {fn : MSSAFunc} {fr : Frame} {c d : Ctx} {pt : Point}
  {ctx : Alu.Context} {bs : List NativeBlock} {s t u : Out} {e : MSSAExpr}
  {env : Scope} {off i j rank hops : Nat} {xs : Code}

theorem ContextOK.initial (arch : m.arch = .x86_64) :
    ContextOK m fn fr (initialCtx m fn fr) := ⟨arch,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem ContextOK.wide (h : ContextOK m fn fr c) (flag : Bool) :
    ContextOK m fn fr {c with avxActive := flag} :=
  ⟨h.arch,h.func,h.abi,h.frame,h.homes,h.points,h.cold⟩

theorem ContextOK.enter (h : ContextOK m fn fr c)
    (get : (liveness m.arch fn)[s.site]? = some pt)
    (run : NativeLower.enter c s = .ok (d,t)) :
    ContextOK m fn fr d ∧ (pt.ordinary = true → d.liveVecs = []) ∧
    temporaries (targetABI m.arch fn.cc) fn.classes (RegAlloc.homes fn) pt = some (d.ins,d.outs) ∧
    ∃ ys, sequence fr true ((fn.shrinkWrap.saves.lookup s.site).getD []) = .ok ys ∧
      t = {s.emit ys with site := s.site+1} := by
  have found : c.points[s.site]? = some pt := by rw [h.points,List.getElem?_toArray]; exact get
  rw [NativeLower.enter,found] at run
  dsimp only at run
  split at run <;> try contradiction
  split at run <;> try contradiction
  rename_i ins outs temps
  obtain ⟨ys,saves,last⟩ := bindResult run
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Except.ok.inj last)
  rw [h.abi,h.func,h.homes] at temps
  refine ⟨⟨h.arch,h.func,h.abi,h.frame,h.homes,h.points,h.cold⟩,?_,temps,ys,?_,rfl⟩
  · intro ordinary
    simp only [ordinary,Bool.true_or,↓reduceIte]
  unfold protect at saves
  rw [h.func,h.frame] at saves
  exact saves

theorem ContextOK.ordinary (h : ContextOK ctx.prog fn fr c) (mem : fn ∈ ctx.prog.funcs)
    (site : pt ∈ liveness ctx.prog.arch fn) (ordinary : pt.ordinary = true)
    (temps : temporaries (targetABI ctx.prog.arch fn.cc) fn.classes (RegAlloc.homes fn) pt =
      some (c.ins,c.outs)) : Hint.PointOK ctx.prog c pt := by
  have ok := ctx.valid
  have arch := (checkFlatX86_iff.mp ok).1
  cases h.func
  rw [← h.homes] at temps
  exact ⟨Hint.assignments ok mem h.homes ordinary temps,checkFlatX86_alloc ok,
    checkFlatX86_sw ok,arch,mem,site,by rw [← arch]; exact temps⟩

theorem Cursor.advance (here : Cursor ctx bs s off i rank hops)
    (plain : Straight xs) (blocks : t.blocks = s.blocks) (label : t.label = s.label)
    (rev : t.rev = xs.reverseAux s.rev)
    (later : Keeps t u) (done : Committed u bs) :
    ∃ j, AtCode ctx i j xs ∧ Cursor ctx bs t off j rank hops := by
  have re : t.rev.reverse = s.rev.reverse ++ xs := by
    rw [rev,List.reverseAux_eq,List.reverse_append,List.reverse_reverse]
  obtain ⟨_,_,seq⟩ := later.printed done (here.plain.append plain).intel
    (by rw [re]; exact List.prefix_refl _)
  rw [label,blocks] at seq
  unfold Cursor
  rw [label,re]
  exact Spot.advance here plain seq

theorem Script.advance (here : Cursor ctx bs s off i rank hops)
    (valid : checkScalarExpr m e = true) (next : Script bs c env (s.emit xs) e)
    (plain : Straight xs) :
    ∃ j, AtCode ctx i j xs ∧ Cursor ctx bs (s.emit xs) off j rank hops := by
  obtain ⟨_,run,done⟩ := next
  exact Cursor.advance here plain rfl rfl rfl (Keeps.expression valid run) done

end LambekX86Proof.Flat.Stitch.Listing
