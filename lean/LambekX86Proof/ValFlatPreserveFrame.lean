import LambekX86Proof.ValFlatPreserveFirst
import LambekX86Proof.ValFlatPreserveTerminal

/-! The current frame can still be waiting for its first store. Older
frames have already been probed by the CALL below them. The reserve
bounds replace the blanket scratch hypothesis for the current frame. -/
namespace LambekX86Proof.Flat.Stitch
open LambekBackend RegAlloc LambekSpec
open _root_.X86 _root_.X86.User _root_.X86.User.Linux RuntimeWP

variable {view : ElfView} {l : FlatLayout} {m : MSSAProg} {r : Run view l m}
  {t : MSSAState} {a : IntRegs} {v : V} {fn : MSSAFunc} {pt : Point}
  {fr : NativeLower.Frame} {img : ImageOffsets} {root : U64} {map : HeapMap}

namespace Run
variable (r)

structure CurrentFrame (fn : MSSAFunc) (pt : Point) (fr : NativeLower.Frame)
    (t : MSSAState) (a : IntRegs) (v : V) (entry : IntRegs) (target : U64) : Prop where
  member : fn ∈ m.funcs
  point : pt ∈ liveness m.arch fn
  plan : NativeLower.frame m.arch fn (requirements m fn) = .ok fr
  ret : ReturnSlot r.fp v (entry.gpr.get .rsp) target
  callerAlign : ((entry.gpr.get .rsp).toNat + 8) % 16 = 0
  linked : fr.link = true →
    (a.gpr.get .rbp).toNat + 8 = (entry.gpr.get .rsp).toNat ∧
    PointsTo v.kernel.space r.fp v.mem .read (a.gpr.get .rbp).toNat (entry.gpr.get .rbp).toBytes ∧
    (a.gpr.get .rsp).toNat % fr.spec.align = 0 ∧
    ∃ pad, pad ≤ fr.spec.align - 16 ∧
      (a.gpr.get .rsp).toNat + fr.spec.bytes + pad = (a.gpr.get .rbp).toNat
  leaf : fr.link = false → fr.spec.bytes = 0 ∧ a.gpr.get .rsp = entry.gpr.get .rsp ∧
    a.gpr.get .rbp = entry.gpr.get .rbp
  limit : (entry.gpr.get .rsp).toNat + 8 ≤ r.x.rsp
  saved : SavedRel r.fp v fr (a.gpr.get .rsp).toNat (entry.set .rbp (a.gpr.get .rbp)) a
    (SW.savedAt fn.shrinkWrap pt)
  saveSlots : ∀ reg off, fr.saved.lookup reg = some off → off % 8 = 0 ∧ off + 8 ≤ fr.spec.bytes
  spills : SpillLayout fr
  spillSlots : ∀ i off : Nat, fr.spills[i]? = some off → off % 8 = 0 ∧ off + 8 ≤ fr.spec.bytes
  locals : ∀ k loc padded, (k,loc,padded) ∈ t.stackSlots → ∃ off b,
    fr.stack.lookup k = some off ∧ Live t.heap loc b ∧ b.isStack = true ∧
    b.baseAddr = (a.gpr.get .rsp).toNat + off ∧ off + b.size ≤ fr.spec.bytes ∧
    padded = rawPaddedStackBytes b.size b.align

/-- The caller snapshot must lead back to the recorded continuation.
In particular an empty virtual stack still has a physical return slot. -/
def RootReturn (entry : IntRegs) (root : U64) (v : V) : Prop :=
  (root = pc view r.base 63 ∧ entry.gpr.get .rsp + 8#64 = stackAt r.x.rsp 0) ∨
    ∃ (w : FlatFunc) (mw : w ∈ l.funcs), ∃ g off saved,
      root = pc view r.base off ∧ entry.gpr.get .rbp = stackAt r.x.rsp 16 ∧
      entry.gpr.get .rsp + 8#64 = Ctrl.reserved g (stackAt r.x.rsp 16) ∧
      WrapperFrame (r.context w mw) r.x.frames r.x.rsp off (entry.gpr.get .rsp) saved v ∧
      ReturnCode (r.context w mw) g r.x.rsp off saved

def ResumeSite (fn : MSSAFunc) (pt : Point) (fr : NativeLower.Frame)
    (frame : MSSAFrame) (caller : IntRegs) : Prop :=
  ∃ (f : FlatFunc) (mem : f ∈ l.funcs), ∃ kind args abi recv off next, ∃ ctx : NativeLower.Ctx,
    f.native.id = fn.id ∧ f.native.frame = fr.spec ∧
    Inside (.call kind args frame.retDsts abi frame.nextExpr) fn.body ∧
    ctx.f = fn ∧ ctx.fr = fr ∧ ctx.arch = m.arch ∧ ctx.h = homes fn ∧
    ctx.points[pt.site]? = some pt ∧
    NativeLower.receive ctx frame.retDsts
      (abi.rets.map (NativeLower.adjust (if abi.returnABI == .bare then 0 else fr.result)))
      .sp = .ok recv ∧
    Ctrl.AtCode (r.context f mem) off next recv ∧ caller.rip = pc view r.base off

inductive ReturnChain (v : V) (h : RawHeap) (root : U64) :
    List MSSAFrame → IntRegs → U64 → Prop
  | nil {entry} (finish : r.RootReturn entry root v) : ReturnChain v h root [] entry root
  | cons {c : MSSAFrame} {cs} {entry : IntRegs} {ret caller parent target}
      {fn : MSSAFunc} {pt : Point} {fr}
      (id : fn.id = c.funcId) (cross : pt.cross = true)
      (frame : FrameRel m r.fp v h fn pt fr c.stackSlots parent caller target)
      (site : r.ResumeSite fn pt fr c caller)
      (regs : RegsRel r.fp v caller (suspended h c) fn fr (caller.gpr.get .rsp).toNat pt.through)
      (link : caller.rip = ret)
      (sp : (entry.gpr.get .rsp).toNat + 8 = (caller.gpr.get .rsp).toNat)
      (keep : PreservesCallee caller entry)
      (tail : ReturnChain v h root cs parent target) :
      ReturnChain v h root (c::cs) entry ret

theorem ReturnChain.callers {r : Run view l m} {h cs entry target}
    (chain : r.ReturnChain v h root cs entry target) :
    CallersRel m r.fp v h root cs entry target := by
  induction chain with
  | nil => exact .nil
  | cons id cross frame _ regs link sp keep _ ih =>
    exact .cons id cross frame regs link sp keep ih

structure Physical (fn : MSSAFunc) (pt : Point) (fr : NativeLower.Frame)
    (img : ImageOffsets) (root : U64) (map : HeapMap)
    (t : MSSAState) (a : IntRegs) (v : V) : Prop where
  code : Code view r.base r.fp v
  image : AddressRel view r.base img t.heap
  raw : AddressRel view 0 img l.heap
  text : img.text = textOffsets m l
  ready : HeapReady v
  spare : Spare r.fp v
  heap : HeapRel r.fp v t.heap map
  active : fn.id = t.funcId
  frames : ∃ entry ret, r.CurrentFrame fn pt fr t a v entry ret ∧
    r.ReturnChain v t.heap root t.callStack entry ret
  used : t.stackUsed = (t.stackSlots.map (·.2.2)).sum +
    (t.callStack.map fun f => rawCallFrameOverhead .w64 + (f.stackSlots.map (·.2.2)).sum).sum
  complete : ∀ loc b, Live t.heap loc b → b.isStack = true →
    ∃ k n, (k,loc,n) ∈ t.stackSlots ++ t.callStack.flatMap MSSAFrame.stackSlots
  regs : RegsRel r.fp v a t.toMSSACore fn fr (a.gpr.get .rsp).toNat pt.liveIn
  trace : TraceRel v t.ioLog
  aligned : (a.gpr.get .rsp).toNat % 8 = 0
  below : r.base + view.baseVaddr + view.textBytes.length + headroom ≤ (a.gpr.get .rsp).toNat
  reservation : Reservation r.fp v r.x.frames r.x.rsp ((a.gpr.get .rsp).toNat-headroom)
  separate : ∀ loc b, Live t.heap loc b → ∀ j, HeapMap.holds b (map loc) j →
    j < (a.gpr.get .rsp).toNat-headroom ∨ (a.gpr.get .rsp).toNat ≤ j

variable {r} {entry : IntRegs} {target : U64}

theorem CurrentFrame.bound (current : r.CurrentFrame fn pt fr t a v entry target) :
    (a.gpr.get .rsp).toNat + fr.spec.bytes ≤ (entry.gpr.get .rsp).toNat := by
  cases link : fr.link with
  | false =>
    obtain ⟨zero,sp,_⟩ := current.leaf link
    rw [zero,sp,Nat.add_zero]
    exact Nat.le_refl _
  | true =>
    obtain ⟨offset,_,_,_,_,eq⟩ := current.linked link
    omega

theorem CurrentFrame.mapped (current : r.CurrentFrame fn pt fr t a v entry target)
    (room : Scratch r.fp v ((a.gpr.get .rsp).toNat-headroom) r.x.rsp) :
    FrameRel m r.fp v t.heap fn pt fr t.stackSlots entry a target := by
  have bound := current.bound
  have limit := current.limit
  exact ⟨current.member,current.point,current.plan,current.ret,current.callerAlign,
    current.linked,current.leaf,fun j lo hi => room j (by omega) (by omega),
    current.saved,current.saveSlots,current.spills,current.spillSlots,current.locals⟩

theorem Physical.classify (p : r.Physical fn pt fr img root map t a v) :
    FlatStackRel view r.base img m fn pt fr root r.fp map t a v ∨
      Pending v ((a.gpr.get .rsp).toNat-headroom) := by
  rcases p.reservation.state with ⟨_,room⟩|wait
  · obtain ⟨en,ret,current,callers⟩ := p.frames
    have := current.bound
    have := current.limit
    have := p.reservation.pages.low
    have := p.below
    unfold headroom at *
    exact .inl ⟨(checkFlatX86_iff.mp r.valid).1,p.code,p.image,p.ready,p.reservation.pages.apart,
      p.spare,p.heap,⟨p.active,⟨en,ret,current.mapped room,callers.callers⟩,p.used,p.complete⟩,
      p.regs,p.trace,by omega,by omega,fun j lo hi => room j lo (by omega),p.separate⟩
  exact .inr wait

end Run
end LambekX86Proof.Flat.Stitch
