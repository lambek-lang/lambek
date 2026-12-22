import LambekX86Proof.ValFlatAnchoredSpan

/-! Common first body position. Both entry paths retain the real return
address, the pre-prologue registers, and the complete emitted script. -/
namespace LambekX86Proof.Flat.Stitch
open LambekBackend RegAlloc
open _root_.X86 _root_.X86.User _root_.X86.User.Linux RuntimeWP Ctrl

variable {view : ElfView} {l : FlatLayout} {m : MSSAProg} {r : Run view l m}
  {t : MSSAState} {fn : MSSAFunc} {fr : NativeLower.Frame} {f : FlatFunc} {mem : f ∈ l.funcs}
  {a b : IntRegs} {bp : U64} {v y z : V} {c : Alu.Context}

theorem Prologue.unsaved (p : Prologue c a v bp b y) (fr : NativeLower.Frame) :
    SavedRel c.fp y fr (b.gpr.get .rsp).toNat (a.set .rbp (b.gpr.get .rbp)) b [] := by
  intro x cs
  rw [ite_eq_right (List.not_mem_nil)]
  change CalleeSaved (reg x) at cs
  rw [p.regs]
  unfold entered
  split
  · have ne : reg x ≠ Gpr.rsp := by
      intro eq
      rw [eq] at cs
      unfold CalleeSaved at cs
      contradiction
    change ((a.gpr.set .rbp bp).set .rsp _).get (reg x) =
      (a.gpr.set .rbp (((a.gpr.set .rbp bp).set .rsp _).get .rbp)).get (reg x)
    simp [Table.get_set',ne]
  change a.gpr.get (reg x) = (a.gpr.set .rbp (a.gpr.get .rbp)).get (reg x)
  rw [Table.get_set']
  split <;> first | rfl | subst_vars; simp_all

namespace Run

def LaunchPath (r : Run view l m) (t : MSSAState) (fn : MSSAFunc) (f : FlatFunc)
    (mem : f ∈ l.funcs) (a : IntRegs) (v : V) (bp : U64) (b : IntRegs) (y : V) : Prop :=
  (MainEntry view l r.base r.x.frames r.x.rsp r.launch r.fp a v ∧
    Body (r.context f mem) r.x.frames r.x.rsp a v b y ∧ bp = stackAt r.x.rsp 16 ∧
    fn.abi.returnABI = .direct ∧ fn.abi.sretBytes = 0 ∧
    ∃ cl rest, fn.abi.rets = .reg (.x86Gpr .rax) cl :: rest) ∨
  (r.CheckedIndirect t a v ∧ r.StartupCall t a v ∧ a.rip = pc view r.base f.start ∧ StackGuard v)

theorem LaunchPath.origin (main : r.Main fn t) (launch : r.LaunchPath t fn f mem a v bp b y) :
    r.Origin a v ∧ ScalarResult fn := by
  rcases launch with ⟨entry,_,_,abi,_⟩|⟨indirect,call,_⟩
  · exact ⟨.direct entry,.inl abi⟩
  obtain ⟨g,_,_,_,_,_,_,_,start,_,_,_,_,_,_,_,size,abi,_⟩ := indirect
  cases Option.some.inj (start.found.symm.trans main.found)
  exact ⟨.wrapped call,.inr (.inr ⟨abi,by omega⟩)⟩

def FirstBody (r : Run view l m) (t : MSSAState) : Post := fun d z =>
  let sp := (d.gpr.get .rsp).toNat
  StackGuard z ∧ Ambient r.fp r.x.frames r.x.rsp (sp-headroom) t.ioLog z ∧
  ImageBelow (r.base+view.bssVaddr+32) z ∧ Code view r.base r.fp z ∧
  ∃ (fn : MSSAFunc) (f : FlatFunc) (mem : f ∈ l.funcs) (fr : NativeLower.Frame),
    ∃ saves out a v bp b y i j,
      r.Main fn t ∧ f.native.id = fn.id ∧ f.native.frame = fr.spec ∧
      r.LaunchPath t fn f mem a v bp b y ∧ Prologue (r.context f mem) a v bp b y ∧
      Anchored (r.context f mem) b ∧ d = {b with rip := pc view r.base j} ∧
      b.rip = pc view r.base i ∧
      AtCode (r.context f mem) i j (saves ++ hiddenSlot fn fr) ∧
      NativeLower.protect (initialCtx m fn fr) 0 true = .ok saves ∧
      NativeLower.expr (initialCtx m fn fr) {} (firstOut fr fn saves) t.expr = .ok out ∧
      out.site = (liveness m.arch fn).length ∧
      f.native.blocks = NativeLower.forwardJumps fn.id (completed out) ∧
      Position m.arch fn t.expr 1 ∧ Geometry fr.spec sp (a.gpr.get .rsp).toNat ∧
      Area m fn fr sp (sp-headroom) r.x.rsp r.fp z (fun _ => none) t ∧
      Stores r.fp r.x.frames r.x.rsp (sp-headroom) sp (sp+fr.spec.bytes) y z ∧
      SavedRel r.fp z fr sp (a.set .rbp (d.gpr.get .rbp)) d
        ((fn.shrinkWrap.saves.lookup 0).getD []) ∧
      Hidden r.fp z fn fr sp (a.gpr.get .r10)

theorem UserStart.prepare (path : Reached view l m r.base t) (user : r.UserStart t b y) :
    r.block (r.FirstBody t) b y := by
  obtain ⟨guarded,trace,fn,f,mem,main,id,anchor,a,v,bp,p,launch⟩ := user
  change r.LaunchPath t fn f mem a v bp b y at launch
  obtain ⟨old,abi⟩ := launch.origin main
  obtain ⟨fr,saves,out,plan,spec,save,script,count,blocks,pos⟩ := main.script mem id
  obtain ⟨i,j,ip,span⟩ := main.saveSpan abi plan spec save script blocks anchor
  obtain ⟨origin,geom,res⟩ := old.prologue p guarded
  rw [spec] at geom
  have area := origin.area guarded main plan geom
  have ambient : Ambient r.fp r.x.frames r.x.rsp
      ((b.gpr.get .rsp).toNat-headroom) t.ioLog y := ⟨res,origin.ready,origin.spare,trace⟩
  have floor := geom.floor guarded origin.below (by omega) origin.mapped
  have below := r.image.parsed.afterText
  have room : r.base+view.baseVaddr+view.textBytes.length ≤ (b.gpr.get .rsp).toNat := by
    rw [r.image.parsed.size]
    omega
  have arch := (checkFlatX86_iff.mp r.valid).1
  obtain ⟨start,stop,bounds⟩ := SavedLayout.extract (arch ▸ plan :
    NativeLower.frame .x86_64 fn (requirements m fn) = .ok fr)
  refine saveEntry path ambient guarded p.code area.lo area.hi room geom.aligned
    bounds area.member abi (p.unsaved fr) save span ip rfl ?_
  intro z writes saved hidden
  have full := writes.widen (Nat.le_refl _) (Nat.add_le_add_left bounds.hi _)
  obtain ⟨last,guarded'⟩ := full.ambient ambient guarded
  have heap := full.pending area.heap (by
    intro k block live j h
    rcases area.free k block live with free | ⟨_,_,hit⟩
    · exact free.2 j h
    rw [main.slots] at hit
    contradiction)
  refine .done ⟨guarded',last,full.image origin.below (by omega),full.code p.code room,
    fn,f,mem,fr,saves,out,a,v,bp,b,y,i,j,main,id,spec,launch,p,anchor,rfl,ip,span,
    save,script,count,blocks,pos,geom,{area with heap},full,saved,?_⟩
  rw [← p.hidden]
  exact hidden

theorem AnchoredFirst.prepare {active : MSSAState → Post}
    (path : Reached view l m r.base t) (first : r.AnchoredFirst t b y)
    (body : ∀ d z, r.FirstBody t d z → r.Fragment active t d z) : r.Fragment active t b y :=
  first.user path fun _ _ user => Fragment.seq (user.prepare path) body

end Run
end LambekX86Proof.Flat.Stitch
