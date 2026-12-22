import LambekX86Proof.ValFlatAnchoredJump
import LambekX86Proof.ValFlatAnchoredHop
import LambekX86Proof.ValFlatAnchoredRouting

namespace LambekX86Proof.Flat.Stitch
open LambekBackend RegAlloc Listing LambekSpec
open _root_.X86 _root_.X86.User _root_.X86.User.Linux RuntimeWP

variable {view : ElfView} {l : FlatLayout} {m : MSSAProg} {r : Run view l m}
  {fn : MSSAFunc} {fr : NativeLower.Frame} {f : FlatFunc} {mem : f ∈ l.funcs}
  {bs : List NativeBlock} {env : RegAlloc.Env} {labels : NativeLower.Scope}
  {seed : Live.Seed} {prior : List Nat} {s : MSSAState} {entry a : IntRegs}
  {map : HeapMap} {v : V} {sp i rank hops j key : Nat} {active : MSSAState → Post}
  {e b n : MSSAExpr} {ps : MPorts} {caps : Captures} {js : MSSAJoins} {loop : MSSALoop}


variable {regions liveIn xs : List Nat}

theorem Hop.execute
    (hop : Hop r fn fr f mem bs prior regions liveIn s i rank hops xs)
    (path : Reached view l m r.base s) (live : s.status = .running)
    (old : FrameAt r fn fr sp entry map (Live.saved fn prior) liveIn s a v)
    (ip : a.rip = pc view r.base i)
    (next : ∀ (rs : RegEnv) target back env labels child j n h b y,
      let t := Copy.jumpState s rs target back
      Edge m t s →
      Lexical r fn fr f mem bs env labels child regions t →
      Location r fn fr f mem bs env labels child regions target j n h →
      AtBody r fn fr sp entry map env child regions target t b y →
      b.rip = pc view r.base j → Above r.fp v y (sp+fr.spec.bytes) →
      active t b y ∧ (Earlier rank hops n h → r.Fragment active t b y)) :
    r.Fragment active s a v := by
  obtain ⟨out,off,id,ps,e,back,src,form,site,uses,cl,inc,save,saved,cursor,
    ⟨c,ys,moves,tail,ctx,protection,lower,blocks⟩,fit,
    env,labels,caps,need,lex,land,needIn⟩ := hop
  obtain ⟨dst,child,point,defs,atDest,through,same,locked,region,sub,arrive⟩ := land.arrive
  obtain ⟨_,edge,vals,rs,values,bound,rfl⟩ := form.edge path r.safe live
  have member := old.current.area.member
  rw [← ctx.func] at member point cl fit old site saved save atDest
  rw [← ctx.frame] at old
  have route : Copy.Routing m c dst xs ps moves :=
    ⟨by rw [ctx.func,ctx.frame]; exact ctx,point,defs,defs.symm ▸ land.bound.unique,cl,fit,lower⟩
  have args : xs ⊆ src.liveIn := by
    intro x h
    exact List.mem_append_left _ (List.mem_eraseDups.mpr (uses.symm ▸ h))
  have more : dst.through ⊆ src.liveIn := fun _ h => Hint.live (needIn (through h))
  have plain : Linear moves := by
    obtain ⟨_,_,_,_,bounds⟩ := Spill.stage r.valid member old.current.area.plan
    have hi := Nat.le_trans old.current.area.hi old.current.area.topLow
    rw [← old.rsp] at hi
    have regs := old.regs
    rw [← old.rsp] at regs
    exact (route.prepare r.valid member bounds hi (fun _ h => regs _ (inc (args h)))).linear ctx.arch
  rw [← ctx.frame,← ctx.func] at protection
  have saves := Straight.saves (Shrink.atSite (checkFlatX86_sw r.valid)
    (checkFlatX86_iff.mp r.valid).1 member out.site) protection
  obtain ⟨endAt,span,spot⟩ := Spot.advance cursor (saves.append plain.straight) blocks
  obtain ⟨mid,hd,tl⟩ := Ctrl.cut span
  apply Run.Fragment.seq (P := r.Fragment active s) _ (fun _ _ h => h)
  refine old.protect path site inc save protection hd ip ?_
  intro b y frame here keep
  rw [saved,← atDest] at frame
  refine route.execute (target := e) (back := back) path frame args more values bound tl here ?_
  intro d u rip above done
  rw [atDest,ctx.func,ctx.frame] at done
  rw [ctx.frame] at above keep
  let t := Copy.jumpState s rs e back
  have jump : Lexical r fn fr f mem bs env labels child regions t :=
    Lexical.enter (same.symm ▸ lex) land.fresh locked region
  have forward (j n h : Nat) (trail : Trail (r.context f mem) bs id j n h) :=
    next rs e back env labels child j n h {d with rip := pc view r.base j} u edge jump
      (arrive j n h trail)
      (by
        refine {done with regs := ?_}
        intro x hx
        obtain ⟨val,w,loc,get,rel,hw,read⟩ := done.regs x (sub hx)
        refine ⟨_,_,_,get,rel,hw,?_⟩
        cases loc with
        | reg g => cases g <;> exact read
        | _ => exact read)
      rfl (fun le h => above le (keep le h))
  exact .done (spot.jump blocks land.member done.current.code rip
    (fun j n h path => Run.Fragment.again edge (forward j n h path).1)
    (fun j n h path lt => Run.Fragment.prepend (.single edge) ((forward j n h path).2 lt)))

end LambekX86Proof.Flat.Stitch
