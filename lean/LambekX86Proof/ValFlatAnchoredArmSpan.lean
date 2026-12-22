import LambekX86Proof.ValFlatAnchoredArmScript

namespace LambekX86Proof.Flat.Stitch.Listing
open LambekBackend NativeLower RegAlloc Ctrl

variable {ctx : Alu.Context} {fn : MSSAFunc} {fr : Frame} {c : Ctx} {pt : Point}
  {bs : List NativeBlock} {s : Out} {es : List MSSAExpr} {q : MachCond}
  {env : Scope} {off i rank hops : Nat}

structure ForkAt (ctx : Alu.Context) (bs : List NativeBlock) (c : Ctx) (env : Scope)
    (s : Out) (q : MachCond) (es : List MSSAExpr) (ls : List Nat) (xs : Code)
    (off i rank hops : Nat) : Prop where
  lower : NativeLower.dispatch c q ls = .ok xs
  members : ls ⊆ bs.map NativeBlock.id
  here : ∃ pre front tail, Spot ctx bs s.label pre off i rank hops ∧
    bs = front ++ ⟨s.label,pre ++ xs⟩ :: tail
  arm : ∀ {id n e}, ls[n]? = some id → LambekSpec.listGet es n = some e →
    e ∈ es ∧ ∃ x : Out, x.site = s.site+1+Live.counts (es.take n) ∧ x.label = id ∧
      x.rev = [] ∧ ∃ d, ContextOK ctx.prog c.f c.fr d ∧ Script bs d env x e

theorem Script.branch (h : ContextOK ctx.prog fn fr c) (mem : fn ∈ ctx.prog.funcs)
    (get : (liveness ctx.prog.arch fn)[s.site]? = some pt) (ordinary : pt.ordinary = true)
    (here : Cursor ctx bs s off i rank hops) (valid : checkScalarArms ctx.prog es = true)
    (script : Script bs c env s (.branch q es)) :
    ∃ d j k ys loads ls xs, ContextOK ctx.prog fn fr d ∧ Hint.PointOK ctx.prog d pt ∧
      sequence fr true (savesAt fn s) = .ok ys ∧ NativeLower.reloads d = .ok loads ∧
      AtCode ctx i j ys ∧ AtCode ctx j k loads ∧ ForkAt ctx bs d env s q es ls xs off k rank hops := by
  obtain ⟨out,run,done⟩ := script
  rw [expr] at run
  obtain ⟨⟨d,u⟩,atSite,run⟩ := bindResult run
  dsimp only at run
  obtain ⟨dh,_,temps,ys,save,rfl⟩ := h.enter get atSite
  obtain ⟨xs,lower,run⟩ := bindResult run
  obtain ⟨loads,reload,run⟩ := bindResult run
  let ls := (List.range es.length).map (s.fresh+·)
  let t : Out := {((s.emit ys).emit (loads ++ xs)) with
    site := s.site+1, fresh := s.fresh+es.length}
  change NativeLower.arms c env t ls es = .ok out at run
  have bound : ∀ l ∈ ls, l < t.fresh := by
    intro l mem
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp mem
    exact Nat.add_lt_add_left (List.mem_range.mp hk) _
  have last : Ends t.fresh xs := Ends.dispatch dh.arch bound lower
  have re : t.rev.reverse = s.rev.reverse ++ (ys ++ loads) ++ xs := by
    simp [t,Out.emit,List.reverseAux_eq,List.append_assoc]
  obtain ⟨tail,seq⟩ := exactLast (done.arms run) (by rw [re]; exact last.prefixOf _)
  rw [re] at seq
  have point := dh.ordinary mem (List.mem_of_getElem? get) ordinary temps
  have saved := Straight.saves (Shrink.atSite (checkFlatX86_sw ctx.valid)
    (checkFlatX86_iff.mp ctx.valid).1 mem s.site) save
  obtain ⟨k,span,after⟩ := Spot.advance (ys := xs) here
    (saved.append (Linear.loads point.toAssignments reload).straight) seq
  obtain ⟨j,before,body⟩ := cut span
  refine ⟨_,_,_,_,_,_,_,dh,point,save,reload,before,body,lower,
    labels valid (by simp) run done,⟨_,_,_,after,seq⟩,?_⟩
  intro id n e pick chosen
  obtain ⟨hit,x,site,lab,rev,script⟩ := armScript valid run done pick chosen
  exact ⟨hit,x,site,lab,rev,c,by rw [dh.func,dh.frame]; exact h,script⟩

end LambekX86Proof.Flat.Stitch.Listing
