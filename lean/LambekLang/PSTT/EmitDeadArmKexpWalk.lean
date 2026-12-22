import LambekLang.PSTT.EmitDeadArmKexpArithmetic

namespace LambekLang.PSTT.EmitDeadArmKexp
open LambekSpec RawMachine LambekProof VCGenReplay Lean VCGen
local instance : ToExpr Nat := ⟨mkRawNatLit,mkConst ``Nat⟩

private structure Jump where
  ds : List Nat
  k : Lean.Expr
  resume : Store → List APred → Emit Lean.Expr

private def replayWalk (b : Block) (be : Lean.Expr) :
    Nat → List (Nat × Jump) → Lean.Expr → Handler → Lean.Expr → BranchPath →
    LambekSpec.Expr → Store → List APred → Emit Lean.Expr
  | 0,_,_,_,_,_,_,_,_ => throw "VCGen walk depth exceeded"
  | fuel+1,js,je,back,bk,path,e,x,ps => do
    let go := replayWalk b be fuel
    let descend := fun i => go js je back bk (path ++ [i])
    let base := #[be,je,bk,toExpr path]
    let args := base ++ #[toExpr x,toExpr ps]
    let a := reflArg
    match e with
    | .step .. =>
      let (ops,next) := segment 4 e
      let (y,vs) ← requireSome (runSteps b ps ops x)
      let (vsE,g) ← discharge 16 vs
      let h ← go js je back bk (path ++ List.replicate ops.length 0) next y ps
      applyRule (inlineProof := true) (replayRule% walkSteps) (args ++ #[toExpr ops,toExpr next,toExpr y,vsE,a,g,h])
    | .jp j vs cs q body next =>
      let k := mkAppN (mkConst ``walk) (base.set! 3 (toExpr (path ++ [0])) |>.push (toExpr body))
      let jump : Jump := ⟨vs.map Prod.fst,k,descend 0 body⟩
      let push := mkAppN (mkConst ``pushJoin) (base ++ #[toExpr j,toExpr vs,toExpr body])
      let h ← go ((j,jump)::js) push back bk (path ++ [1]) next x ps
      applyRule (inlineProof := true) (replayRule% walkJoin) (args ++ #[toExpr j,toExpr vs,toExpr cs,toExpr q,toExpr body,toExpr next,a,h])
    | .jmp j rs cs w =>
      let dest ← requireSome (js.lookup j)
      let y ← requireSome (x.bind dest.ds rs)
      let h ← dest.resume y ps
      applyRule (inlineProof := true) (replayRule% walkJump) (args ++ #[toExpr j,toExpr rs,toExpr cs,toExpr w,toExpr dest.ds,dest.k,toExpr y,a,a,h])
    | .branch test [l,r] =>
      let (u,v) ← requireSome (legs b x ps test)
      let arms := base ++ #[toExpr l,toExpr r]
      let proveLeg := fun leg => do
        match leg with
        | Leg.live i y qs =>
          let h ← descend i (if i == 0 then l else r) y qs
          applyRule (inlineProof := true) (replayRule% liveLeg) (arms ++ #[toExpr i,toExpr y,toExpr qs,h,a])
        | .dead vc =>
          applyRule (inlineProof := true) (replayRule% deadLeg) #[mkAppN (mkConst ``armsOf) arms,toExpr vc,← evidence vc]
      let branch := args ++ #[toExpr test,toExpr l,toExpr r,toExpr u]
      let h ← proveLeg u
      match v with
      | none => applyRule (replayRule% walkPack) (branch ++ #[a,h])
      | some z => applyRule (replayRule% walkFork) (branch ++ #[toExpr z,a,h,← proveLeg z])
    | .loop rs cs w vs es q body =>
      let ds := vs.map Prod.fst
      let ann ← requireSome (b.ctx.ann.loopInvs.find? fun i => decide (i.funcId = b.id ∧ i.path = path))
      let shape ← requireSome (x.bind ds rs)
      let head := shape.header ds
      let (us,hu) ← discharge 16 (← requireSome (shape.cut shape b.fixed ds ps ann.inv))
      let (ws,hw) ← discharge 16 (← requireSome (bufferVC head [ann.inv] ann.bufs))
      let k := mkApp4 (mkConst ``loopBack) (toExpr shape) (toExpr b.fixed) (toExpr ds) (toExpr ann.inv)
      let h ← go js je (loopBack shape b.fixed ds ann.inv) k (path ++ [0]) body head [ann.inv]
      applyRule (replayRule% walkLoop) (args ++ #[toExpr rs,toExpr cs,toExpr w,toExpr vs,toExpr es,toExpr q,
        toExpr body,toExpr shape,toExpr ann.inv,us,ws,a,hu,hw,h])
    | .call (.direct id) rs cs ds es sub q next =>
      let spec ← requireSome (b.ctx.ann.fnSpecs.find? (·.funcId == id))
      let (fn,_,region) ← requireSome (resolve b.ctx spec)
      let r ← requireSome (File.assign [] (fn.paramVals.map Prod.fst) (← requireSome (x.regs.args rs)))
      let input : Store := ⟨r,if region.isPure then .pure else x.region⟩
      let n := nextFresh b.fixed x input ps
      let xs := symbols (n + fn.paramVals.length) ds.length
      let kept := if region.isPure then x.regs else x.regs.keep
      let out ← requireSome (kept.assign ds (retTemplate b.ctx.prog fn xs))
      let y : Store := ⟨out,if region.isPure then x.region else region⟩
      let post := (postSub fn (resumeSub fn region input n) xs).inst spec.post
      let qs := post :: returnFacts region.isPure ps
      let (us,hu) ← discharge 16 (← requireSome (bufferVC input ps spec.bufs))
      let (ws,hw) ← discharge 16 (← requireSome (matchFile ps (input.sub 0) r (params fn)))
      let pre := (input.sub 0).inst spec.pre
      let h ← descend 0 next y qs
      applyRule (replayRule% walkCall) (args ++ #[toExpr id,toExpr rs,toExpr cs,toExpr ds,toExpr es,toExpr sub,
        toExpr q,toExpr next,toExpr y,toExpr qs,us,ws,toExpr pre,a,hu,hw,← evidence ⟨ps,pre⟩,h])
    | .ret .. | .contLoop .. =>
      let (vs,h) ← discharge 16 (← requireSome (walk b [] back path e x ps))
      let o := mkAppN (mkConst ``walk) (base ++ #[toExpr e,toExpr x,toExpr ps])
      applyRule (inlineProof := true) (replayRule% leaf) #[o,vs,a,h]
    | _ => throw "unsupported VCGen control flow"

private def replayBody (b : Block) (block : Lean.Expr) (fn : Func) (x : Store) (ps : List APred) :
    Emit Lean.Expr := do
  let be ← save (mkConst ``Block) block false
  let je := mkApp (mkConst ``List.nil [0]) (mkApp2 (mkConst ``Prod [0,0]) (mkConst ``Nat) (mkConst ``Handler))
  replayWalk b be 256 [] je missing (mkConst ``missing) [] fn.body x ps

private def replayFns (ctx : VCGen.Context) (ce : Lean.Expr) : List FnSpecAnn → Emit Lean.Expr
  | [] => return mkApp (mkConst ``checkNil) ce
  | s::ss => do
    let (fn,t,reg) ← requireSome (resolve ctx s)
    let args := #[ce,toExpr fn,toExpr t,toExpr s,toExpr reg]
    let h ← replayBody (VCGenReplay.contract ctx fn t s reg) (mkAppN (mkConst ``VCGenReplay.contract) args)
        fn ⟨params fn,reg⟩ [s.pre]
    let head ← applyRule (replayRule% checkOne) (args ++ #[reflArg,h])
    applyRule (replayRule% checkCons) #[ce,toExpr s,toExpr ss,head,← replayFns ctx ce ss]

def replayGeneration (ctx : VCGen.Context) (ce : E) : Emit E := do
  let a := reflArg
  let fs ← replayFns ctx ce ctx.ann.fnSpecs
  let fn ← requireSome (ctx.prog.lookupFunc? ctx.prog.main)
  let slots ← requireSome (ctx.types.get fn.id)
  let block := mkApp5 (mkConst ``Block.mk) ce (toExpr fn.id) (toExpr slots) (toExpr 0) (mkConst ``halt)
  let main ← replayBody ⟨ctx,fn.id,slots,0,halt⟩ block fn VCGen.start []
  applyRule (replayRule% checkSplit) #[ce,toExpr fn,toExpr slots,a,a,a,a,a,fs,main]

end LambekLang.PSTT.EmitDeadArmKexp
