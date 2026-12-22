import LambekX86Proof.ValFlatAnchoredJoinScript

namespace LambekX86Proof.Flat.Stitch.Listing
open LambekBackend NativeLower RegAlloc Ctrl

variable {ctx : Alu.Context} {fn : MSSAFunc} {fr : Frame} {c : Ctx} {pt : Point}
  {bs : List NativeBlock} {s : Out} {b : MSSAExpr} {ps : MPorts} {j : Nat}
  {env : Scope} {off i rank hops id : Nat} {xs : List Nat}

def EdgeCode (ctx : Alu.Context) (fn : MSSAFunc) (fr : Frame) (bs : List NativeBlock)
    (s : Out) (id : Nat) (xs : List Nat) (ps : MPorts) :=
  ∃ d save moves tail, ContextOK ctx.prog fn fr d ∧
    sequence fr true (savesAt fn s) = .ok save ∧ NativeLower.edgeMoves d xs ps = .ok moves ∧
    bs = s.blocks.toList ++ ⟨s.label,s.rev.reverse ++ (save ++ moves) ++
      [.x (.jmp (ctx.fn.native.id,id))]⟩ :: tail

theorem Script.loop (h : ContextOK ctx.prog fn fr c) (owner : ctx.fn.native.id = fn.id)
    (get : (liveness ctx.prog.arch fn)[s.site]? = some pt)
    (valid : checkScalarExpr ctx.prog b = true)
    (script : Script bs c env s (.loop xs ps b)) :
    EdgeCode ctx fn fr bs s s.fresh xs ps ∧
    ∃ (d : Ctx) (scope : Scope) (t : Out), ContextOK ctx.prog fn fr d ∧ scope.joins = env.joins ∧
      t.label = s.fresh ∧ t.site = s.site+1 ∧ t.rev = [.align16] ∧
      Script bs d {scope with back := some (s.fresh,ps)} t b ∧ s.fresh ∈ bs.map NativeBlock.id := by
  obtain ⟨out,run,done⟩ := script
  rw [expr] at run
  obtain ⟨⟨d,u⟩,atSite,run⟩ := bindResult run
  dsimp only at run
  obtain ⟨dh,_,_,ys,save,rfl⟩ := h.enter get atSite
  obtain ⟨moves,edge,run⟩ := bindResult run
  simp only [dh.arch,NativeLower.jumpTo,dh.func,← owner] at run
  let early : Out := {s.emit ys with site := s.site+1}
  let before := early.emit (moves ++ [.x (.jmp (ctx.fn.native.id,s.fresh))])
  let start := (before.start s.fresh).emit [.align16]
  let entry : Out := {start with fresh := s.fresh+1}
  let scope := (bindTarget c env s.fresh ps).2
  obtain ⟨new,joins,_⟩ := h.bind env s.fresh ps
  have rest : Script bs (bindTarget c env s.fresh ps).1
      {scope with back := some (s.fresh,ps)} entry b := ⟨_,run,done⟩
  have prior : Committed before bs :=
    done.before ((Extends.same (s := before.start s.fresh) (t := entry) rfl).trans
      (Extends.expression (c := (bindTarget c env s.fresh ps).1)
        (env := {scope with back := some (s.fresh,ps)}) (e := b) run))
  refine ⟨?_,_,_,entry,new,joins,rfl,rfl,rfl,rest,rest.label valid⟩
  have re : before.rev = .x (.jmp (ctx.fn.native.id,s.fresh)) :: moves.reverseAux early.rev := by
    simp [before,Out.emit,List.reverseAux_eq]
  obtain ⟨tail,seq⟩ := prior.intel re
  refine ⟨d,ys,moves,tail,dh,save,edge,?_⟩
  simpa only [before,early,Out.emit,List.reverseAux_eq,List.reverse_append,
    List.reverse_reverse,List.append_assoc] using seq

theorem Script.edge {e : MSSAExpr}
    (h : ContextOK ctx.prog fn fr c) (owner : ctx.fn.native.id = fn.id)
    (cold : fr.spec.usesAvx2 = false)
    (get : (liveness ctx.prog.arch fn)[s.site]? = some pt)
    (which : (∃ j, e = .jmp j xs ∧ env.joins.get j = some (id,ps)) ∨
      e = .contLoop xs ∧ env.back = some (id,ps))
    (script : Script bs c env s e) : EdgeCode ctx fn fr bs s id xs ps := by
  obtain ⟨out,run,done⟩ := script
  rw [expr] at run
  obtain ⟨⟨d,u⟩,atSite,run⟩ := bindResult run
  have transfer : transferCode d env u id ps xs = .ok out := by
    rcases which with ⟨j,rfl,hit⟩|⟨rfl,hit⟩ <;> simpa only [hit] using run
  obtain ⟨dh,_,_,ys,save,rfl⟩ := h.enter get atSite
  let p : Plan := ⟨ctx.fn.native.id,.nil,0,none⟩
  obtain ⟨moves,zero,edge,clear,rfl⟩ := transfer_suffix (p := p) dh.arch
    (by change d.f.id = ctx.fn.native.id; rw [dh.func,owner]) transfer
  have nil : zero = [] := clear.elim (fun h => h) fun eq => by simp [eq,upper,dh.frame,cold]
  rw [nil,List.append_nil] at done
  let early : Out := {s.emit ys with site := s.site+1}
  have re : (early.emit (moves ++ [.x (.jmp (p.fn,id))])).rev =
      .x (.jmp (p.fn,id)) :: moves.reverseAux early.rev := by
    simp [Out.emit,List.reverseAux_eq]
  obtain ⟨tail,seq⟩ := done.intel re
  refine ⟨d,ys,moves,tail,dh,save,edge,?_⟩
  simpa only [early,p,Out.emit,List.reverseAux_eq,List.reverse_append,
    List.reverse_reverse,List.append_assoc] using seq

end LambekX86Proof.Flat.Stitch.Listing
