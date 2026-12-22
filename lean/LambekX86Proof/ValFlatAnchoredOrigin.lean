import LambekX86Proof.ValFlatAnchoredGeometry

/-! The two launch paths establish the same memory facts immediately
before the user prologue. The wrapper's call may have grown the stack. -/
namespace LambekX86Proof.Flat.Stitch
open LambekBackend
open _root_.X86 _root_.X86.User _root_.X86.User.Linux RuntimeWP Alu Ctrl

namespace Run
variable {view : ElfView} {l : FlatLayout} {m : MSSAProg} {r : Run view l m}
  {a b : IntRegs} {v y : V} {t : MSSAState} {bp : U64} {f : FlatFunc}

structure Origin (r : Run view l m) (a : IntRegs) (v : V) : Prop where
  pages : StackPages r.fp v r.x.frames r.x.rsp
  mapped : v.kernel.stack.low * pageBytes ≤ (a.gpr.get .rsp).toNat
  bound : (a.gpr.get .rsp).toNat + 8 ≤ r.x.rsp
  below : ImageBelow (r.base+view.bssVaddr+32) v
  ready : HeapReady v
  spare : Spare r.fp v
  ro : ∀ file addr bs, view.roRange = some (file,addr,bs) →
    addr + bs.length ≤ view.bssVaddr ∧
    PointsTo v.kernel.space r.fp v.mem .read (r.base+addr) bs

theorem Origin.direct (entry : MainEntry view l r.base r.x.frames r.x.rsp r.launch r.fp a v) :
    r.Origin a v := by
  obtain ⟨_,sp,room,stack,_⟩ := entry
  have enough := Nat.le_trans (Nat.le_add_left 8 (v.kernel.stack.low * pageBytes + 8)) room
  refine ⟨.loaded stack,?_,?_,.loaded stack,stack.heap,stack.spare,stack.ro⟩
  · rw [sp,stack.addr]
    exact Nat.le_sub_of_add_le (Nat.le_trans (Nat.add_le_add_left (by decide : 8 ≤ 16) _) room)
  rw [sp,stack.addr,Nat.sub_add_cancel enough]
  exact Nat.le_refl _

theorem Origin.wrapped (call : r.StartupCall t a v) : r.Origin a v := by
  obtain ⟨fn,g,mem,x,w,u,z,off,_,_,entry,here,offset,done⟩ := call
  have stack := here.2.2.2.1
  have small := r.small g mem
  have enough : pageBytes ≤ r.x.rsp := by
    have := stack.before
    have := stack.above
    unfold pageBytes at *
    omega
  obtain ⟨_,_,hi,_⟩ := here.bounds entry (Nat.le_trans small enough)
  have bound : (a.gpr.get .rsp).toNat + 8 ≤ r.x.rsp := by omega
  have write := done.write u (here.reserve entry small) (by unfold headroom; omega) bound
  have below := (ImageBelow.loaded stack).call (by omega) done
  refine ⟨done.stack,done.above,bound,below,write.ready stack.heap,write.spare stack.spare,?_⟩
  intro file addr bs range
  obtain ⟨endp,pt⟩ := stack.ro _ _ _ range
  refine ⟨endp,write.below ?_ pt⟩
  change ImageBelow (r.base+view.bssVaddr+32) v at below
  change addr + bs.length ≤ view.bssVaddr at endp
  have := below.before
  have := done.above
  omega

variable {mem : f ∈ l.funcs} {fn : MSSAFunc} {fr : NativeLower.Frame}

theorem Origin.prologue (old : r.Origin a v)
    (p : Prologue (r.context f mem) a v bp b y) (guarded : StackGuard y) :
    r.Origin a y ∧ Geometry f.native.frame (b.gpr.get .rsp).toNat (a.gpr.get .rsp).toNat ∧
      Reservation r.fp y r.x.frames r.x.rsp ((b.gpr.get .rsp).toNat-headroom) := by
  have below := old.below.prologue p
  have mapped := old.mapped
  rw [← p.low] at mapped
  have gap := below.gap guarded (by omega)
  have addr := p.addr
  have al := p.aligned
  have fit : y.kernel.stack.low * pageBytes ≤ bp.toNat := by
    unfold pageBytes at *
    omega
  have geometry := p.geometry (by omega)
  have pages := p.pages old.pages
  refine ⟨⟨pages,mapped,old.bound,below,?_,?_,?_⟩,geometry,
    geometry.reserve pages mapped guarded⟩
  · rw [p.store]
    unfold pushed
    split
    · exact storeHeap old.ready _ _
    exact old.ready
  · rw [p.store]
    unfold pushed
    split <;> exact old.spare
  intro file la bs eq
  obtain ⟨endp,pt⟩ := old.ro _ _ _ eq
  exact ⟨endp,(p.preserve old.pages.apart).1 (by omega) pt⟩

theorem Origin.area (old : r.Origin a y) (guarded : StackGuard y)
    (main : r.Main fn t) (plan : NativeLower.frame m.arch fn (requirements m fn) = .ok fr)
    (geom : Geometry fr.spec (b.gpr.get .rsp).toNat (a.gpr.get .rsp).toNat) :
    Area m fn fr (b.gpr.get .rsp).toNat ((b.gpr.get .rsp).toNat-headroom) r.x.rsp
      r.fp y (fun _ => none) t := by
  have floor := geom.floor guarded old.below (by omega) old.mapped
  have hi := geom.hi
  have bound := old.bound
  have heap := Statics.initialHeap (v := y) main (fun _ _ _ h => (old.ro _ _ _ h).2)
  refine ⟨List.mem_of_find?_eq_some main.found,plan,geom.small,geom.align,geom.power,geom.pad,
    by omega,Nat.sub_le ..,by omega,?_,?_,.ofHeap heap,?_,Statics.indexed main,
    Statics.cursor main,?_,?_⟩
  · have := old.pages.low
    unfold taskSize pageBytes at this
    omega
  · rw [main.slots]; exact Locals.nil
  · intro l block live
    have endp : block.baseAddr + block.size ≤ (b.gpr.get .rsp).toNat :=
      Nat.le_trans (Statics.before main live.1) (by omega)
    refine .inl ⟨.inr endp,?_⟩
    intro j h
    change block.baseAddr ≤ j ∧ j < block.baseAddr + block.size at h
    exact .inl (Nat.lt_of_lt_of_le h.2 endp)
  · rw [main.stackUsed,main.slots,main.root]; rfl
  rw [main.root]
  simp only [savedCost,List.map_nil,List.sum_nil]
  omega

end Run
end LambekX86Proof.Flat.Stitch
