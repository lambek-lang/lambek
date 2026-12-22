import LambekX86Proof.ValFlatAnchoredExit

namespace LambekX86Proof.Flat.Stitch
open LambekBackend RegAlloc Listing
open _root_.X86 _root_.X86.User _root_.X86.User.Linux RuntimeWP Ctrl

variable {view : ElfView} {l : FlatLayout} {m : MSSAProg} {r : Run view l m} {pt : Point}
  {fn : MSSAFunc} {fr : NativeLower.Frame} {f : FlatFunc} {mem : f ∈ l.funcs}
  {bs : List NativeBlock} {env : RegAlloc.Env} {labels : NativeLower.Scope}
  {seed : Live.Seed} {prior : List Nat} {s : MSSAState} {entry a : IntRegs}
  {map : HeapMap} {v : V} {sp i rank hops x : Nat} {active : MSSAState → Post}

theorem Location.exit (loc : Location r fn fr f mem bs env labels seed prior (.exit x) i rank hops)
    (path : Reached view l m r.base s) (live : s.status = .running) (expr : s.expr = .exit x)
    (old : AtBody r fn fr sp entry map env seed prior (.exit x) s a v)
    (ip : a.rip = pc view r.base i) : r.Fragment active s a v := by
  obtain ⟨c,out,off,ctx,pos,⟨t,run,done⟩,cursor⟩ := loc.source
  have member := old.current.area.member
  have atPt := pos.toAt
  rw [analyze.eq_def] at atPt
  let p : Point := {uses := [x], terminal := true, ordinary := true}
  let pt := seed.stamp p
  have hit : (liveness m.arch fn)[out.site]? = some pt := atPt.get
  have site := List.mem_of_getElem? hit
  rw [NativeLower.expr] at run
  obtain ⟨⟨d,u⟩,entered,run⟩ := bindResult run
  dsimp only at run
  obtain ⟨dok,_,temps,ys,saves,rfl⟩ := ctx.enter hit entered
  have point := dok.ordinary (ctx := r.context f mem) member site rfl temps
  obtain ⟨_,regAt,run⟩ := bindResult run
  obtain ⟨src,rfl⟩ := regX point.toAssignments regAt
  obtain ⟨args,move,run⟩ := bindResult run
  obtain ⟨loads,reload,run⟩ := bindResult run
  obtain ⟨restores,restore,endEq⟩ := bindResult run
  have arch := dok.arch
  have sw := checkFlatX86_sw r.valid
  have cal := Shrink.atSite sw point.arch member out.site
  have back := (Shrink.restore sw point.arch member site rfl).1
  have restoreAt : sequence fr false (SW.restoredAt fn.shrinkWrap pt) = .ok restores := by
    change NativeLower.protect d (out.site+1-1) false = _ at restore
    have eq : pt.site = out.site := atPt.index
    unfold NativeLower.protect at restore
    rw [Nat.add_sub_cancel,dok.func,dok.frame,← eq] at restore
    exact restore
  have cold := checkFlatX86_noAvx2 r.valid r.layout mem
  rw [loc.spec] at cold
  have upper : NativeLower.upper d = [] := by simp [NativeLower.upper,dok.frame,cold]
  cases Except.ok.inj endEq
  rw [NativeLower.runtime,upper,arch,List.nil_append] at done
  let last := NativeLower.rt .x86_64 "rt_exit" ++ NativeLower.trap .x86_64
  have plain : Straight (ys ++ (loads ++ args ++ restores ++ last)) :=
    (Straight.saves cal saves).append
      ((((Linear.loads point.toAssignments reload).append (Linear.one arch move)).straight.append
        (Straight.restore back restoreAt)).append (Linear.straight (xs := last) rfl))
  have endSpan {u} (done : Committed u bs)
      (blocks : u.blocks = out.blocks) (label : u.label = out.label)
      (rev : u.rev = (ys ++ (loads ++ args ++ restores ++ last)).reverseAux out.rev) :=
    Cursor.advance cursor plain blocks label rev (Keeps.same rfl rfl rfl) done
  obtain ⟨j,span,_⟩ := endSpan done rfl rfl
    (by simp only [last,NativeLower.Out.emit,List.reverseAux_eq,List.reverse_append,List.append_assoc])
  obtain ⟨k,pre,body⟩ := cut span
  have incl : pt.liveIn ⊆ seed.input (analyze env (.exit x)) := by
    rw [analyze.eq_def]; exact atPt.input
  apply Run.Fragment.seq (P := r.Fragment active s) _ (fun _ _ h => h)
  refine old.protect path site incl (atPt.saves sw member) saves pre ip ?_
  intro b y frame here _
  rw [← dok.func,← dok.frame] at frame restoreAt
  exact .done (point.exit arch rfl rfl path live expr frame regAt move reload restoreAt body here)

end LambekX86Proof.Flat.Stitch
