import LambekX86Proof.ValFlatAnchoredAllowance
import LambekX86Proof.ValFlatAnchoredOrdinary
import LambekX86Proof.ValFlatAnchoredCalls

namespace LambekX86Proof.Flat.Stitch
open LambekBackend RegAlloc Listing
open _root_.X86 _root_.X86.User _root_.X86.User.Linux RuntimeWP Ctrl

/-- Static information retained by a transfer target. Both environments
are lexical. One tracks label offsets and the other tracks captures. -/
structure Location (r : Run view l m) (fn : MSSAFunc) (fr : NativeLower.Frame)
    (f : FlatFunc) (mem : f ∈ l.funcs) (bs : List NativeBlock)
    (env : RegAlloc.Env) (labels : NativeLower.Scope) (seed : Live.Seed) (prior : List Nat)
    (e : MSSAExpr) (i rank hops : Nat) : Prop where
  inside : Inside e fn.body
  budget : Budget m fn labels e
  scope : Defs.Scope fn env e
  id : f.native.id = fn.id
  spec : f.native.frame = fr.spec
  source : ∃ c s off, ContextOK m fn fr c ∧ Live.Here seed m fn env e prior s.site ∧
    Script bs c labels s e ∧ Cursor (r.context f mem) bs s off i rank hops

variable {view : ElfView} {l : FlatLayout} {m : MSSAProg} {r : Run view l m}
  {fn : MSSAFunc} {fr : NativeLower.Frame} {f : FlatFunc} {mem : f ∈ l.funcs}
  {bs : List NativeBlock} {env : RegAlloc.Env} {labels : NativeLower.Scope}
  {seed : Live.Seed} {prior : List Nat} {e : MSSAExpr} {op : MSSAInstr}
  {s : MSSAState} {entry a : IntRegs} {map : HeapMap} {v : V}
  {sp i rank hops : Nat} {active : MSSAState → Post}

theorem descend {e n b : MSSAExpr} (inside : Inside e b) (sub : Inside n e) : Inside n b := by
  induction inside with
  | here => exact sub
  | step _ ih => exact .step ih
  | call _ ih => exact .call ih
  | join _ ih => exact .join ih
  | loop _ ih => exact .loop ih
  | jpLeft _ ih => exact .jpLeft ih
  | jpRight _ ih => exact .jpRight ih
  | spawnLeft _ ih => exact .spawnLeft ih
  | spawnRight _ ih => exact .spawnRight ih
  | arm h _ ih => exact .arm h ih

abbrev AtBody (r : Run view l m) (fn : MSSAFunc) (fr : NativeLower.Frame)
    (sp : Nat) (entry : IntRegs) (map : HeapMap) (env : RegAlloc.Env)
    (seed : Live.Seed) (prior : List Nat) (e : MSSAExpr) :=
  FrameAt r fn fr sp entry map (Live.saved fn prior) (seed.input (analyze env e))

theorem Location.step (loc : Location r fn fr f mem bs env labels seed prior (.step op e) i rank hops)
    (path : Reached view l m r.base s) (live : s.status = .running)
    (expr : s.expr = .step op e) (aligned : fr.link = true → sp % 16 = 0)
    (old : AtBody r fn fr sp entry map env seed prior (.step op e) s a v)
    (ip : a.rip = pc view r.base i)
    (next : ∀ t updated b y seed' j,
      Edge m t s → t.expr = e → Unchanged s.toMSSACore t.toMSSACore →
      seed'.caps = seed.caps → seed'.locked = seed.locked → seed'.regions = seed.regions →
      Location r fn fr f mem bs env labels seed' seed.regions e j rank hops →
      AtBody r fn fr sp entry updated env seed' seed.regions e t b y →
      b.rip = pc view r.base j →
      Change r.fp (sp+fr.spec.bytes) r.x.rsp s.heap map v t.heap updated y →
      r.Fragment active t b y) : r.Fragment active s a v := by
  obtain ⟨c,out,off,ctx,pos,script,cursor⟩ := loc.source
  have member := old.current.area.member
  have valid := scalarInside r.valid member loc.inside
  obtain ⟨pt,new,get,uses,defs,ordinary,fixedAt,cross,incl,after,save,caps,locked,regions,priorEq,whereAt⟩ := pos.step
  obtain ⟨d,c',t,j,k,ys,xs,dok,newCtx,point,saves,print,pre,body,site,advance,tail⟩ :=
    Script.step ctx member get ordinary uses defs fixedAt cursor valid script
  have h := save (checkFlatX86_sw r.valid) member
  have sw : SW.savedAt fn.shrinkWrap pt = Live.saved fn pt.regions := rfl
  have upper : NativeLower.upper d = [] := by
    have cold := checkFlatX86_noAvx2 r.valid r.layout mem
    rw [loc.spec] at cold
    simp [NativeLower.upper,dok.frame,cold]
  have align : pt.cross = true → sp % 16 = 0 := fun hit =>
    aligned (callLink point.arch old.current.area.plan loc.inside (cross.symm.trans hit))
  have rest : Location r fn fr f mem bs env labels new pt.regions e k rank hops :=
    ⟨descend loc.inside (.step .here),loc.budget.step,(Defs.stepped loc.scope).2,loc.id,loc.spec,
      c',t,off,newCtx,site.symm ▸ whereAt,tail,advance⟩
  apply Run.Fragment.seq (P := r.Fragment active s) _ (fun _ _ h => h)
  refine old.protect path (List.mem_of_getElem? get) incl h saves pre ip ?_
  intro b y frame here keep
  have inside := loc.inside
  have scope := loc.scope
  rw [← dok.func] at inside scope frame
  rw [← dok.frame] at frame
  refine point.transfer cross upper align path live expr inside scope frame print body here ?_
  intro u updated q z edge eq control final rip changed
  unfold AtPoint at final
  rw [dok.func,dok.frame,after,sw] at final
  rw [dok.frame] at changed
  rw [priorEq] at rest final
  exact .done (Run.Fragment.prepend (.single edge)
    (next _ _ _ _ _ _ edge eq control caps locked regions rest final rip (changed.before keep)))

end LambekX86Proof.Flat.Stitch
