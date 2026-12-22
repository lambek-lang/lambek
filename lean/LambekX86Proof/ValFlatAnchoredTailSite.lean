import LambekX86Proof.ValFlatAnchoredTailFlight

namespace LambekX86Proof.Flat.Stitch
open LambekBackend RegAlloc LambekSpec
open _root_.X86 _root_.X86.User _root_.X86.User.Linux RuntimeWP Ctrl

variable {view : ElfView} {l : FlatLayout} {m : MSSAProg} {r : Run view l m} {pt : Point}
  {h g : RawHeap} {map updated : HeapMap} {fp : Footprint} {v y : V}
  {ss : MSSASlots} {limit sp top low high i n k cost off addr al : Nat} {b : AllocBlock}
  {s t : MSSAState} {op : MSSAInstr} {e : MSSAExpr} {core dst : MSSACore}
  {fn : MSSAFunc} {fr : NativeLower.Frame} {machine' : MSSAMachine} {log : List UInt64}
variable {cursor first ret next : Nat} {p target : U64}
variable {f : FlatFunc} {mem : f ∈ l.funcs} {a d : IntRegs} {bp : U64}
variable {caller entry : IntRegs} {returnAddr : U64}
variable {rs : List NativeReg} {original : IntRegs} {j : Nat} {xs : NativeLower.Code}
  {Q : Post}
variable {abi other : CallABI} {cs : List MSSAFrame} {prev : MSSAFrame}
  {vals : List RawVal} {ws : List U64} {args : List Nat} {regs : MSSAEnv} {z : V}
  {active : MSSAState → Post}
variable {calleeFn : MSSAFunc} {kind : MCallTarget} {ctx : NativeLower.Ctx}
  {ds : List Nat} {scope : NativeLower.Scope} {dest : Nat}
  {bs : List NativeBlock} {env : RegAlloc.Env} {labels : NativeLower.Scope}
  {seed : Live.Seed} {prior : List Nat} {rank hops : Nat}


open Listing NativeLower

theorem callLinear {code : NativeLower.Code} {tail : Bool}
    (arch : ctx.arch = .x86_64) (internal : ∀ id, kind ≠ .extern id)
    (lower : NativeLower.callCode ctx kind tail = .ok code) : Linear code := by
  unfold NativeLower.callCode at lower
  rw [arch] at lower
  cases kind with
  | extern id => exact (internal _ rfl).elim
  | _ => cases lower; cases tail <;> rfl

theorem tailParts {out t : Out} (internal : ∀ id, kind ≠ .extern id)
    (lower : NativeLower.expr ctx labels out (.tailCall kind args abi) = .ok t) :
    ∃ d u code leave jump,
      NativeLower.enter ctx out = .ok (d,u) ∧ setupCall d kind args abi true = .ok code ∧
      NativeLower.leave d u = .ok leave ∧ callCode d kind true = .ok jump ∧
      t = u.emit (code ++ leave ++ upper d abi.args ++ jump) := by
  rw [NativeLower.expr] at lower
  obtain ⟨⟨d,u⟩,entered,lower⟩ := bindResult lower
  dsimp only at lower
  cases kind with
  | extern id => exact (internal _ rfl).elim
  | _ =>
    obtain ⟨code,send,lower⟩ := bindResult lower
    obtain ⟨leave,part,lower⟩ := bindResult lower
    obtain ⟨jump,go,last⟩ := bindResult lower
    exact ⟨_,_,_,_,_,entered,send,part,go,(Except.ok.inj last).symm⟩

theorem Location.tail
    (loc : Location r fn fr f mem bs env labels seed prior (.tailCall kind args abi) i rank hops)
    (enters : Enters r) (path : Reached view l m r.base s)
    (live : Running r (continuation r s.callStack) fn fr sp caller entry target s v)
    (expr : s.expr = .tailCall kind args abi)
    (old : AtBody r fn fr sp entry map env seed prior (.tailCall kind args abi) s a v)
    (ip : a.rip = pc view r.base i) : r.Fragment (activeAt r) s a v := by
  have member := old.current.area.member
  obtain ⟨empty,dst,src,edge⟩ := path.tailEdge r.safe live.live expr
  have ok := (enter_target (c := r.context f mem) src).1
  have internal : ∀ id, kind ≠ .extern id := by rintro _ rfl; contradiction
  obtain ⟨sig,len,kindEq,_,size⟩ := Abi.tail r.valid member loc.inside
  obtain ⟨c,out,off,ctx,pos,⟨t,run,done⟩,cursor⟩ := loc.source
  have atPt := pos.toAt
  rw [analyze.eq_def] at atPt
  let p : Point := {uses := targetRegs kind ++ args,prefs := hints args abi.args,terminal := true}
  let pt := seed.stamp p
  have hit : (liveness m.arch fn)[out.site]? = some pt := atPt.get
  have site := List.mem_of_getElem? hit
  obtain ⟨d,u,code,leave,jump,entered,send,lower,go,rfl⟩ := tailParts internal run
  obtain ⟨dok,_,_,ys,saves,rfl⟩ := ctx.enter hit entered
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
  have upper : NativeLower.upper d abi.args = [] := by simp [NativeLower.upper,dok.frame,cold]
  rw [upper,List.append_nil,dok.arch,dok.frame,List.append_assoc code] at done
  let mid : Out := {out.emit ys with site := out.site+1}
  obtain ⟨j,pre,here⟩ := Cursor.advance (t := mid) cursor (Straight.saves cal saves) rfl rfl rfl
    (Keeps.emit _ _) done
  have incl : pt.liveIn ⊆ seed.input (analyze env (.tailCall kind args abi)) := by
    rw [analyze.eq_def]; exact atPt.input
  apply Run.Fragment.seq (P := r.Fragment (activeAt r) s) _ (fun _ _ h => h)
  refine old.protect path site incl (atPt.saves sw member) saves pre ip ?_
  intro b y frame rip keep
  have atUse : FrameAt r fn fr sp entry map (SW.savedAt fn.shrinkWrap pt)
      (targetRegs kind ++ args) s b y :=
    {frame with regs := fun x hit => frame.regs x (Live.memInput.mpr (.inl hit))}
  have moved := live.above keep
  obtain ⟨vals,values⟩ := readValues (core := s.toMSSACore) (xs := args)
    (fun x h => atUse.regs x (List.mem_append_right _ h))
  have budget := loc.budget
  have sub := loc.inside
  have home := dok.homes
  rw [← dok.func,← dok.frame] at atUse moved
  rw [← dok.func] at home budget size kindEq site sub
  obtain ⟨_,_,_,_,layout⟩ := Spill.stage r.valid atUse.current.area.member atUse.current.area.plan
  obtain ⟨linear,plan⟩ := Abi.tailSetup (f := f) atUse moved empty dok.arch home layout sig ok
    budget size kindEq values len send
  let suffix := (restores ++ NativeLower.epilogue .x86_64 fr) ++ jump
  have plain := linear.straight.append (((Straight.restore back restoreAt).append
    (epilogueStraight fr)).append (callLinear dok.arch internal go).straight)
  obtain ⟨_,span,_⟩ := Cursor.advance (t := mid.emit (code ++ suffix)) here plain
    rfl rfl rfl (Keeps.same rfl rfl rfl) done
  obtain ⟨_,first,after⟩ := cut span
  rw [← dok.func,← dok.frame] at restoreAt
  rw [← dok.frame] at after
  refine plan path first rip ?_
  intro d z here ready
  exact .done (ready.leave enters path atUse moved empty sub src edge values site rfl
    restoreAt dok.arch go after here)

end LambekX86Proof.Flat.Stitch
