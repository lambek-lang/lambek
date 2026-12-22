import LambekX86Proof.ValFlatBodyPrologue
import LambekX86Proof.ValFlatBodyJump

/-! Composition with the allocation tree and the ABI-specific entry
history retained. The invariant at a body point can record additional
facts about suspended frames and jump targets. -/
namespace LambekX86Proof.Flat.Stitch.Run
open LambekBackend RegAlloc
open _root_.X86 _root_.X86.User _root_.X86.User.Linux RuntimeWP Ctrl

variable {view : ElfView} {l : FlatLayout} {m : MSSAProg} {r : Run view l m}
  {t : MSSAState} {a : IntRegs} {v : V} {fn : MSSAFunc} {pt : Point}
  {fr : NativeLower.Frame} {img : ImageOffsets} {root : U64} {map : HeapMap}

theorem Physical.word (p : r.Physical fn pt fr img root map t a v)
    {x rx} (used : x ∈ pt.uses) (home : (homes fn)[x]?.join = some (.reg (.x86Gpr rx))) :
    ∃ w, t.word x = some w ∧ a.gpr.get (toX86Gpr rx) = w.toBitVec := by
  obtain ⟨_,_,_,get,bits,loc,atLoc⟩ :=
    p.regs x (List.mem_append_left _ (List.mem_eraseDups.mpr used))
  cases Option.some.inj (loc.symm.trans home)
  obtain ⟨w,hw,rfl⟩ := Option.map_eq_some_iff.mp bits
  exact ⟨w,by rw [MSSACore.word,get]; exact hw,atLoc⟩

theorem Physical.returnReg (p : r.Physical fn pt fr img root map t a v)
    (pos : Position m.arch fn t.expr pt.site)
    (point : (liveness m.arch fn)[pt.site]? = some pt)
    {x xs abi} (expr : t.expr = .ret (x :: xs) abi)
    (home : (homes fn)[x]?.join = some (.reg (.x86Gpr .rax))) :
    ∃ w, t.word x = some w ∧ a.gpr.get .rax = w.toBitVec := by
  rw [expr] at pos
  exact p.word (by rw [(pos.ret point).1]; exact .head _) home

/-- Use the same allocation point for the register relation, the
lowering cursor and the expression in the numbered allocation tree. -/
def SiteCut (r : Run view l m) (t : MSSAState) : Post := fun a v =>
  t.status = .running ∧
  ∃ (fn : MSSAFunc) (f : FlatFunc) (mem : f ∈ l.funcs), ∃ fr pt img root map,
    r.Physical fn pt fr img root map t a v ∧ f.native.id = fn.id ∧
    f.native.frame = fr.spec ∧ Inside t.expr fn.body ∧
    Position m.arch fn t.expr pt.site ∧ (liveness m.arch fn)[pt.site]? = some pt ∧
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

theorem SiteCut.of_lower {fn : MSSAFunc} {f : FlatFunc} {mem : f ∈ l.funcs}
    {fr pt img root map avx env s u start d bs tail suffix}
    (live : t.status = .running) (physical : r.Physical fn pt fr img root map t a v)
    (id : f.native.id = fn.id) (spec : f.native.frame = fr.spec)
    (sub : Inside t.expr fn.body)
    (pos : Position m.arch fn t.expr s.site)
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
      a.rip = pc view r.base j) : r.SiteCut t a v := by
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
  obtain ⟨q,_,get,index,_⟩ := enterPoint enter
  cases Option.some.inj (get.symm.trans point)
  have atSite : pt.site = s.site := index
  refine ⟨live,fn,f,mem,fr,pt,img,root,map,physical,id,spec,sub,?_,?_,bs,avx,env,s,u,start,d,tail,
    suffix,i,j,k,lower,done,enter,point,seq,forward,label,stable _,before,after,layout,
    rip _ _ label before⟩
  · rw [atSite]; exact pos
  · rw [atSite]
    simpa only [initialCtx,List.getElem?_toArray] using point

theorem SiteCut.forget (cut : r.SiteCut t a v) : r.BodyCut t a v := by
  obtain ⟨live,fn,f,mem,fr,pt,img,root,map,p,id,spec,sub,_,_,rest⟩ := cut
  exact ⟨live,fn,f,mem,fr,pt,img,root,map,p,id,spec,sub,rest⟩

theorem SiteCut.returnReg (cut : r.SiteCut t a v)
    {x xs abi} (expr : t.expr = .ret (x :: xs) abi)
    (home : ∀ fn ∈ m.funcs, fn.id = t.funcId →
      (homes fn)[x]?.join = some (.reg (.x86Gpr .rax))) :
    ∃ w, t.word x = some w ∧ a.gpr.get .rax = w.toBitVec := by
  obtain ⟨_,fn,_,_,_,_,_,_,_,p,_,_,_,pos,point,_⟩ := cut
  obtain ⟨_,_,frame,_⟩ := p.frames
  exact p.returnReg pos point expr (home fn frame.member p.active)

/-- The runtime CALL writes the word below RSP. The reservation
covers this address even while the next stack page is unmapped. -/
theorem Physical.callSlot (p : r.Physical fn pt fr img root map t a v) :
    ∃ sp : U64,
      (a.gpr.get .rsp).toNat-headroom ≤ sp.toNat ∧ sp.toNat + 8 ≤ r.x.rsp ∧
      sp.toNat % 8 = 0 ∧ r.base + view.baseVaddr + view.textBytes.length ≤ sp.toNat ∧
      a.gpr.get .rsp = sp + 8#64 := by
  obtain ⟨_,_,frame,_⟩ := p.frames
  have before := frame.bound
  have limit := frame.limit
  have al := p.aligned
  have enough := p.below
  let sp := Bits.ofNat 64 ((a.gpr.get .rsp).toNat-8)
  have addr : sp.toNat = (a.gpr.get .rsp).toNat-8 :=
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.sub_le _ _) (a.gpr.get .rsp).isLt)
  unfold headroom at *
  refine ⟨sp,by omega,by omega,by omega,by omega,?_⟩
  apply BitVec.eq_of_toNat_eq
  have plus : sp.toNat + 8 = (a.gpr.get .rsp).toNat := by omega
  rw [BitVec.toNat_add,Nat.mod_eq_of_lt]
  · exact plus.symm
  change sp.toNat + 8 < 2^64
  rw [plus]
  exact (a.gpr.get .rsp).isLt

def AtCursor (r : Run view l m) (a : IntRegs) (xs : NativeLower.Code) : Prop :=
  ∃ (f : FlatFunc) (mem : f ∈ l.funcs), ∃ i j,
    AtCode (r.context f mem) i j xs ∧ a.rip = pc view r.base i

def InReg (m : MSSAProg) (t : MSSAState) (x : MVReg) (rx : X86Reg) : Prop :=
  ∀ fn ∈ m.funcs, fn.id = t.funcId →
    (homes fn)[x]?.join = some (.reg (.x86Gpr rx))

theorem SiteCut.exiting (cut : r.SiteCut t a v) {x} (expr : t.expr = .exit x)
    (arg : InReg m t x .rdi)
    (atExit : r.AtCursor a (NativeLower.rt .x86_64 "rt_exit" ++ NativeLower.trap .x86_64)) :
    r.Exiting t a v := by
  obtain ⟨live,fn,_,_,_,_,_,_,_,p,_,_,_,pos,point,_⟩ := cut
  obtain ⟨_,_,frame,_⟩ := p.frames
  obtain ⟨f,mem,i,j,span,ip⟩ := atExit
  obtain ⟨sp,slot⟩ := p.callSlot
  rw [expr] at pos
  obtain ⟨w,read,value⟩ := p.word (by rw [(pos.exit point).1]; exact .head _)
    (arg fn frame.member p.active)
  refine ⟨live,p.trace,f,mem,i,j,sp,x,_,expr,?_,span,p.code,ip,p.reservation,slot⟩
  intro u h
  cases Option.some.inj (read.symm.trans h)
  exact value

theorem SiteCut.returning (cut : r.SiteCut t a v) {x xs abi}
    (expr : t.expr = .ret (x :: xs) abi) (rootCall : t.callStack = [])
    (home : InReg m t x .rax) (atRet : r.AtCursor a (NativeLower.retCode .x86_64))
    (top : a.gpr.get .rsp + 8#64 = stackAt r.x.rsp 0)
    (slot : ReturnSlot r.fp v (a.gpr.get .rsp) (pc view r.base 63)) : r.Returning t a v := by
  obtain ⟨w,read,value⟩ := cut.returnReg expr home
  obtain ⟨live,_,_,_,_,_,_,_,_,p,_⟩ := cut
  obtain ⟨f,mem,i,j,span,ip⟩ := atRet
  exact ⟨live,rootCall,p.trace,f,mem,i,j,_,x,xs,abi,w,expr,read,span,p.code,ip,rfl,
    .inl ⟨value,top,slot⟩⟩

def Active (r : Run view l m) (inv : MSSAState → Post) (t : MSSAState) : Post := fun a v =>
  (r.SiteCut t a v ∧ inv t a v) ∨ r.Returning t a v ∨ r.Exiting t a v

def Supported : MSSAExpr → Prop
  | .trap | .spawn .. | .join .. => False
  | _ => True

theorem supported (path : Reached view l m r.base t) (live : t.status = .running)
    (ok : t.expr ≠ .trap) : Supported t.expr := by
  cases h : t.expr <;> try trivial
  all_goals
    obtain ⟨_,_,step,_⟩ := path.control r.safe live (by simp [h])
    simp [MSSACore.control,h] at step

/-- Both entry paths finish the physical prologue before the first
expression. No virtual instruction has executed at this stage. -/
def Entry (r : Run view l m) (t : MSSAState) : Post := fun b y =>
  (r.Direct t b y ∨ r.Wrapped t b y) ∧
  ∃ fn, r.Main fn t ∧ Position m.arch fn t.expr 1

theorem Main.position (main : r.Main fn t) : Position m.arch fn t.expr 1 :=
  main.expr.symm ▸ Position.first m.arch fn

structure Transfers (r : Run view l m) (inv : MSSAState → Post) : Prop where
  entry : ∀ t a v, Reached view l m r.base t → r.Entry t a v →
    r.Fragment (r.Active inv) t a v
  body : ∀ t a v, Reached view l m r.base t → r.SiteCut t a v → inv t a v →
    Supported t.expr → ¬r.Returning t a v → ¬r.Exiting t a v →
    r.Fragment (r.Active inv) t a v

theorem Transfers.preserved {inv} (proof : r.Transfers inv) : r.Preserved (r.Active inv) := by
  apply preserved_of_entries
  · intro t a v path h
    refine proof.entry t a v path ⟨.inl h,?_⟩
    obtain ⟨fn,_,_,_,_,main,_⟩ := h
    exact ⟨fn,main,main.position⟩
  · intro t a v path h
    apply h.enter
    intro b y wrapped
    refine .step (proof.entry t b y path ⟨.inr wrapped,?_⟩) (fun _ _ block => block)
    obtain ⟨fn,_,_,_,_,_,main,_⟩ := wrapped
    exact ⟨fn,main,main.position⟩
  · rintro t a v path (⟨cut,extra⟩|ret|exit) ok
    · by_cases ret : r.Returning t a v
      · exact ret.fragment path
      by_cases exit : r.Exiting t a v
      · exact exit.fragment path
      exact proof.body t a v path cut extra (supported path cut.1 ok) ret exit
    · exact ret.fragment path
    exact exit.fragment path
  · rintro t a v (⟨cut,_⟩|ret|exit)
    · exact cut.1
    · exact ret.1
    exact exit.1

end LambekX86Proof.Flat.Stitch.Run
