import LambekX86Proof.ValFlatPreserveWrites

/-! Cuts at an allocation point or at the last instruction sequence of
a root return or explicit exit. Terminal cuts have already performed
the result transfers, so they do not demand live homes in those registers. -/
namespace LambekX86Proof.Flat.Stitch
open LambekBackend RegAlloc
open _root_.X86 _root_.X86.User _root_.X86.User.Linux RuntimeWP Ctrl

namespace Run
variable {view : ElfView} {l : FlatLayout} {m : MSSAProg} (r : Run view l m)

def BodyCut (t : MSSAState) : Post := fun a v =>
  t.status = .running ∧
  ∃ (fn : MSSAFunc) (f : FlatFunc) (mem : f ∈ l.funcs), ∃ fr pt img root map,
    r.Physical fn pt fr img root map t a v ∧ f.native.id = fn.id ∧
    f.native.frame = fr.spec ∧ Inside t.expr fn.body ∧
    ∃ (bs : List NativeBlock), ∃ avx env, ∃ (s u start : NativeLower.Out), ∃ d tail suffix i j k,
      let ctx := {initialCtx m fn fr with avxActive := avx}
      let p := planFor fn.id bs tail
      let c := r.context f mem
      NativeLower.expr ctx env s t.expr = .ok u ∧ Committed u bs ∧
      NativeLower.enter ctx s = .ok (d,start) ∧ ctx.points[s.site]? = some pt ∧
      bs = start.blocks.toList ++ ⟨start.label,start.rev.reverse ++ suffix⟩ :: tail ∧
      f.native.blocks = NativeLower.forwardJumps fn.id bs ∧
      f.labels.lookup start.label = some i ∧
      p.finish (start.rev.reverse ++ suffix) = p.map start.rev.reverse ++ p.finish suffix ∧
      AtCode c i j (p.map start.rev.reverse) ∧ AtCode c j k (p.finish suffix) ∧
      Layout c p k ∧ a.rip = pc view r.base j

def Returning (t : MSSAState) : Post := fun a v =>
  t.status = .running ∧ t.callStack = [] ∧ TraceRel v t.ioLog ∧
  ∃ (f : FlatFunc) (mem : f ∈ l.funcs), ∃ i j sp x xs ports word,
    t.expr = .ret (x :: xs) ports ∧ t.word x = some word ∧
    AtCode (r.context f mem) i j (NativeLower.retCode .x86_64) ∧
    Code view r.base r.fp v ∧ a.rip = pc view r.base i ∧ a.gpr.get .rsp = sp ∧
    ((a.gpr.get .rax = word.toBitVec ∧ sp+8#64 = stackAt r.x.rsp 0 ∧
        ReturnSlot r.fp v sp (pc view r.base 63)) ∨
     ∃ (w : FlatFunc) (mw : w ∈ l.funcs), ∃ g off saved,
       ReturnSlot r.fp v sp (pc view r.base off) ∧
       ReturnCode (r.context w mw) g r.x.rsp off saved ∧
       WrapperReturn (r.context w mw) g (stackAt r.x.rsp 16) saved off
         {a.set .rsp (sp+8#64) with rip := pc view r.base off} v word)

def Exiting (t : MSSAState) : Post := fun a v =>
  t.status = .running ∧ TraceRel v t.ioLog ∧
  ∃ (f : FlatFunc) (mem : f ∈ l.funcs), ∃ i j, ∃ (sp : U64), ∃ x cursor,
    t.expr = .exit x ∧ (∀ w, t.word x = some w → a.gpr.get .rdi = w.toBitVec) ∧
    AtCode (r.context f mem) i j
      (NativeLower.rt .x86_64 "rt_exit" ++ NativeLower.trap .x86_64) ∧
    Code view r.base r.fp v ∧ a.rip = pc view r.base i ∧
    Reservation r.fp v r.x.frames r.x.rsp cursor ∧ cursor ≤ sp.toNat ∧
    sp.toNat + 8 ≤ r.x.rsp ∧ sp.toNat % 8 = 0 ∧
    r.base + view.baseVaddr + view.textBytes.length ≤ sp.toNat ∧
    a.gpr.get .rsp = sp + 8#64

def ActiveRel (t : MSSAState) : Post := fun a v =>
  r.BodyCut t a v ∨ r.Returning t a v ∨ r.Exiting t a v

variable {r} {t : MSSAState} {a : IntRegs} {v : V} {active : MSSAState → Post}

/-- Use the checked layout of the retained block. The prefix ends just
after the saves at this allocation site. The plan applies fallthrough to
the remaining suffix, which can be empty. -/
theorem BodyCut.of_lower {fn : MSSAFunc} {f : FlatFunc} {mem : f ∈ l.funcs}
    {fr pt img root map avx env s u start d bs tail suffix}
    (live : t.status = .running) (physical : r.Physical fn pt fr img root map t a v)
    (id : f.native.id = fn.id) (spec : f.native.frame = fr.spec)
    (sub : Inside t.expr fn.body)
    (lower : NativeLower.expr {initialCtx m fn fr with avxActive := avx} env s t.expr = .ok u)
    (done : Committed u bs)
    (enter : NativeLower.enter {initialCtx m fn fr with avxActive := avx} s = .ok (d,start))
    (point : (initialCtx m fn fr).points[s.site]? = some pt)
    (seq : bs = start.blocks.toList ++ ⟨start.label,start.rev.reverse ++ suffix⟩ :: tail)
    (forward : f.native.blocks = NativeLower.forwardJumps fn.id bs)
    (keep : (Flow.links fn.id bs).get start.label = none)
    (stable : StableEnd (planFor fn.id bs tail) suffix)
    (rip : ∀ i j, f.labels.lookup start.label = some i →
      AtCode (r.context f mem) i j ((planFor fn.id bs tail).map start.rev.reverse) →
      a.rip = pc view r.base j) : r.BodyCut t a v := by
  have blocks := forward
  have retained := keep
  rw [← id] at blocks retained
  obtain ⟨i,k,label,span,layout⟩ :=
    forward_layout (c := r.context f mem) seq blocks retained
  change AtCode (r.context f mem) i k
    ((planFor f.native.id bs tail).finish (start.rev.reverse ++ suffix)) at span
  change Layout (r.context f mem) (planFor f.native.id bs tail) k at layout
  rw [id,stable] at span
  rw [id] at layout
  obtain ⟨j,before,after⟩ := Ctrl.cut span
  exact ⟨live,fn,f,mem,fr,pt,img,root,map,physical,id,spec,sub,bs,avx,env,s,u,start,d,tail,
    suffix,i,j,k,lower,done,enter,point,seq,forward,label,stable _,before,after,layout,
    rip _ _ label before⟩

theorem BodyCut.classify (here : r.BodyCut t a v) :
    (∃ fn pt fr img root map, FlatStackRel view r.base img m fn pt fr root r.fp map t a v) ∨
    (Pending v ((a.gpr.get .rsp).toNat-headroom) ∧
      Ambient r.fp r.x.frames r.x.rsp ((a.gpr.get .rsp).toNat-headroom) t.ioLog v) := by
  obtain ⟨_,fn,_,_,fr,pt,img,root,map,p,_⟩ := here
  rcases p.classify with ready|wait
  · exact .inl ⟨fn,pt,fr,img,root,map,ready⟩
  exact .inr ⟨wait,p.ambient⟩

theorem Returning.fragment (cut : r.Returning t a v) (path : Reached view l m r.base t) :
    r.Fragment active t a v := by
  obtain ⟨live,root,trace,f,mem,i,j,sp,x,xs,ports,word,expr,read,span,code,ip,rsp,ret⟩ := cut
  rcases ret with ⟨rax,up,slot⟩|⟨w,mw,g,off,saved,slot,back,result⟩
  · exact Fragment.root path live expr root trace read rax span code ip rsp up slot
  exact Fragment.sret path live expr root trace read span code ip rsp slot back result

theorem Exiting.fragment (cut : r.Exiting t a v) (path : Reached view l m r.base t) :
    r.Fragment active t a v := by
  obtain ⟨live,trace,f,mem,i,j,sp,x,cursor,expr,arg,span,code,ip,res,lo,hi,al,above,rsp⟩ := cut
  exact Fragment.exit path live expr trace arg span code ip res.pages (res.probe lo hi al) above rsp

/-- Decompose preservation into the two initial transfers and ordinary
body cuts. Trap, explicit exit, and both forms of root RET are closed. -/
theorem preserved_of_body
    (small : ∀ f ∈ l.funcs, f.start = l.mainOff → stackNeed f.native ≤ pageBytes)
    (direct : ∀ t a v, Reached view l m r.base t → r.Direct t a v →
      r.Fragment r.ActiveRel t a v)
    (indirect : ∀ t a v, Reached view l m r.base t → r.Indirect t a v →
      r.block (r.resume r.ActiveRel t) a v)
    (body : ∀ t a v, Reached view l m r.base t → r.BodyCut t a v →
      t.expr ≠ .trap → r.Fragment r.ActiveRel t a v) :
    r.Preserved r.ActiveRel := by
  rintro t a v path (first|here|ret|exit)
  · exact Fragment.first path first small (direct t a v path) (fun u z => indirect t u z path)
  · by_cases bad : t.expr = .trap
    · exact Fragment.trap path here.1 bad
    exact body t a v path here bad
  · exact ret.fragment path
  exact exit.fragment path

end Run
end LambekX86Proof.Flat.Stitch
