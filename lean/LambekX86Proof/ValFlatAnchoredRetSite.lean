import LambekX86Proof.ValFlatAnchoredReturned
import LambekX86Proof.ValFlatAnchoredExitSite

namespace LambekX86Proof.Flat.Stitch
open LambekBackend RegAlloc Listing
open _root_.X86 _root_.X86.User _root_.X86.User.Linux RuntimeWP Ctrl

variable {view : ElfView} {l : FlatLayout} {m : MSSAProg} {r : Run view l m} {pt : Point}
  {fn : MSSAFunc} {fr : NativeLower.Frame} {f : FlatFunc} {mem : f ∈ l.funcs}
  {bs : List NativeBlock} {env : RegAlloc.Env} {labels : NativeLower.Scope}
  {seed : Live.Seed} {prior : List Nat} {s : MSSAState} {entry a : IntRegs}
  {map : HeapMap} {v : V} {sp i rank hops x : Nat} {active : MSSAState → Post}
variable {xs : List Nat} {abi : CallABI} {caller : IntRegs} {target : U64}

theorem readValues {core : MSSACore} {fp : Footprint}
    (regs : RegsRel fp v a core fn fr sp xs) : ∃ vals, core.values xs = some vals := by
  induction xs with
  | nil => exact ⟨[],rfl⟩
  | cons x xs ih =>
    obtain ⟨val,_,_,get,_⟩ := regs x (.head _)
    obtain ⟨vs,tail⟩ := ih (fun u hit => regs u (.tail _ hit))
    exact ⟨val::vs,by simp [MSSACore.values] at tail ⊢; simp [get,tail]⟩

theorem Listing.epilogueStraight (fr : NativeLower.Frame) :
    Straight (NativeLower.epilogue .x86_64 fr) := by
  apply Linear.straight
  unfold NativeLower.epilogue
  split <;> rfl

theorem Location.ret (loc : Location r fn fr f mem bs env labels seed prior (.ret xs abi) i rank hops)
    (path : Reached view l m r.base s) (live : s.status = .running) (expr : s.expr = .ret xs abi)
    (old : AtBody r fn fr sp entry map env seed prior (.ret xs abi) s a v)
    (ip : a.rip = pc view r.base i)
    (act : Activation r.fp r.x.rsp fr sp caller entry v)
    (buf : Abi.Buffer r.x.rsp caller fn.abi)
    (priv : PrivateRange s.heap ((caller.gpr.get .rsp).toNat+8) (Abi.endOf caller fn.abi))
    (cover : Coverage ((caller.gpr.get .rsp).toNat+8) s.heap s.stackSlots)
    (slot : ReturnSlot r.fp v (caller.gpr.get .rsp) target)
    (next : ∀ vals ws b y j k, s.values xs = some vals → Abi.Words s.heap vals ws →
      Abi.Returned r s map caller fn.abi target ws v b y →
      AtCode (r.context f mem) j k [.x .ret] → b.rip = pc view r.base j →
      r.Fragment active s b y) : r.Fragment active s a v := by
  have member := old.current.area.member
  obtain ⟨rfl,len⟩ := scalarReturn r.valid member loc.inside
  obtain ⟨_,_,resume,_⟩ := path.control r.safe live (by simp [expr])
  simp only [MSSACore.control,expr,MSSACore.resume,bind,Option.bind_eq_some_iff] at resume
  have empty : s.stackSlots = [] := by
    obtain ⟨_,success,_⟩ := resume
    simpa [guard] using success
  rw [empty] at cover
  obtain ⟨c,out,off,ctx,pos,⟨t,run,done⟩,cursor⟩ := loc.source
  have atPt := pos.toAt
  rw [analyze.eq_def] at atPt
  let p : Point := {uses := xs,prefs := hints xs fn.abi.rets,terminal := true}
  let pt := seed.stamp p
  have hit : (liveness m.arch fn)[out.site]? = some pt := atPt.get
  have site := List.mem_of_getElem? hit
  rw [NativeLower.expr] at run
  obtain ⟨⟨d,u⟩,entered,run⟩ := bindResult run
  dsimp only at run
  obtain ⟨dok,_,_,ys,saves,rfl⟩ := ctx.enter hit entered
  obtain ⟨code,send,run⟩ := bindResult run
  obtain ⟨leave,lower,endEq⟩ := bindResult run
  rw [NativeLower.leave] at lower
  obtain ⟨restores,restore,res⟩ := bindResult lower
  cases Except.ok.inj res
  have sw := checkFlatX86_sw r.valid
  have arch := (checkFlatX86_iff.mp r.valid).1
  have cal := Shrink.atSite sw arch member out.site
  have back := (Shrink.restore sw arch member site rfl).1
  have restoreAt : sequence fr false (SW.restoredAt fn.shrinkWrap pt) = .ok restores := by
    change NativeLower.protect d (out.site+1-1) false = _ at restore
    have eq : pt.site = out.site := atPt.index
    unfold NativeLower.protect at restore
    rw [Nat.add_sub_cancel,dok.func,dok.frame,← eq] at restore
    exact restore
  have cold := checkFlatX86_noAvx2 r.valid r.layout mem
  rw [loc.spec] at cold
  have upper : NativeLower.upper d fn.abi.rets = [] := by simp [NativeLower.upper,dok.frame,cold]
  cases Except.ok.inj endEq
  rw [upper,List.append_nil,dok.arch,dok.frame] at done
  let mid : NativeLower.Out := {out.emit ys with site := out.site+1}
  obtain ⟨j,pre,here⟩ := Cursor.advance (t := mid) cursor (Straight.saves cal saves) rfl rfl rfl
    (Keeps.emit _ _) done
  have incl : pt.liveIn ⊆ seed.input (analyze env (.ret xs fn.abi)) := by
    rw [analyze.eq_def]; exact atPt.input
  apply Run.Fragment.seq (P := r.Fragment active s) _ (fun _ _ h => h)
  refine old.protect path site incl (atPt.saves sw member) saves pre ip ?_
  intro b y frame rip keep
  have atUse : FrameAt r fn fr sp entry map (SW.savedAt fn.shrinkWrap pt) xs s b y :=
    {frame with regs := fun x hit => frame.regs x (Live.memInput.mpr (.inl hit))}
  have moved := act.above keep
  have ret : ReturnSlot r.fp y (caller.gpr.get .rsp) target :=
    {slot with held := keep act.geom.hi slot.held}
  have bound := act.geom.hi
  have mapped := frame.current.ambient.reservation.word frame.current.guard (by omega) ret
  obtain ⟨vals,values⟩ := readValues atUse.regs
  have budget := loc.budget
  have home := dok.homes
  rw [← dok.func,← dok.frame] at atUse
  rw [← dok.frame] at moved
  rw [← dok.func] at home budget buf priv len send site
  obtain ⟨ws,words,linear,plan⟩ := Abi.returnPlan (f := f) dok.arch home atUse moved buf
    mapped budget values len.symm send
  have plain := (linear.straight.append ((Straight.restore back restoreAt).append
    (epilogueStraight fr))).append (Linear.straight (xs := NativeLower.retCode .x86_64) rfl)
  obtain ⟨_,span,_⟩ := Cursor.advance (t := mid.emit (code ++ (restores ++ NativeLower.epilogue .x86_64 fr) ++ NativeLower.retCode .x86_64)) here plain rfl rfl rfl (Keeps.same rfl rfl rfl) done
  obtain ⟨k,body,last⟩ := cut span
  obtain ⟨_,first,after⟩ := cut body
  rw [← dok.func,← dok.frame] at restoreAt
  rw [← dok.frame] at after
  refine plan path first rip ?_
  intro d z here sent
  refine sent.leave atUse moved buf priv cover ret site rfl restoreAt after here ?_
  intro u endp result
  rw [dok.func] at result
  exact .done (next vals ws _ _ k _ values words
    {result with link := fun lo hi h => result.link lo hi (keep (by omega) h)
                 outer := fun lo h => result.outer lo (keep (by
                   have := buf.lower
                   unfold Abi.endOf at lo
                   rw [dok.func] at this
                   omega) h)} last endp)

end LambekX86Proof.Flat.Stitch
