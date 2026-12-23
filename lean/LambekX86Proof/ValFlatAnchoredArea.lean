import LambekX86Proof.ValFlatAnchoredIsolation

/-! The area of the current function can straddle the stack frontier.
Its local slot lifecycle never requires a write to uninitialized storage. -/
namespace LambekX86Proof.Flat.Stitch
open LambekBackend LambekSpec
open _root_.X86 _root_.X86.User _root_.X86.User.Linux RuntimeWP

structure Area (m : MSSAProg) (fn : MSSAFunc) (fr : NativeLower.Frame)
    (sp cursor top : Nat) (fp : Footprint) (v : V) (map : HeapMap) (s : MSSAState) : Prop where
  member : fn ∈ m.funcs
  plan : NativeLower.frame m.arch fn (requirements m fn) = .ok fr
  small : fr.spec.bytes ≤ pageBytes
  align : fr.spec.bytes ≠ 0 → fr.spec.align ≤ pageBytes
  power : fr.spec.align.IsPowerOfTwo
  pad : fr.spec.bytes ≠ 0 → sp % fr.spec.align = 0
  pos : 0 < sp
  lo : cursor ≤ sp
  hi : sp + fr.spec.bytes ≤ top
  topLow : top ≤ 2^47
  locals : Locals (requirements m fn).stack fr sp s.heap s.stackSlots
  heap : PendingHeapRel fp v cursor top s.heap map
  free : Isolated sp fr.spec.bytes s.heap map s.stackSlots
  index : BlockIndex s.heap
  next : s.nextAddr ≤ 2^47
  used : s.stackUsed = localCost s.stackSlots + savedCost s.callStack
  outer : savedCost s.callStack + 8192*(sp+fr.spec.bytes) ≤ 8192*top

namespace Area
variable {view : ElfView} {l : FlatLayout} {m : MSSAProg} {base sp top cursor : Nat}
  {fp : Footprint} {v y : V} {s : MSSAState} {map : HeapMap}
  {fn : MSSAFunc} {fr : NativeLower.Frame} {k n a d off : Nat} {next : MSSAExpr}

theorem usage (area : Area m fn fr sp cursor top fp v map s) (arch : m.arch = .x86_64) :
    Usage s.toMSSACore sp top := by
  obtain ⟨room,sep⟩ := LocalLayout.fromFrame arch area.plan
  exact Usage.ofFrame area.used (area.locals.bounds room sep area.small area.align)
    area.outer (Nat.le_refl _) area.topLow

theorem alloc (area : Area m fn fr sp cursor top fp v map s)
    (path : Reached view l m base s) (safe : Safe view l m base)
    (valid : checkFlatX86 view m = true) (live : s.status = .running)
    (expr : s.expr = .step (.stackAlloc k n a d) next)
    (inside : Inside (.step (.stackAlloc k n a d) next) fn.body) :
    ∃ p g, fr.stack.lookup k = some p ∧
      s.heap.allocBlock .w64 (sp+p) n a true = some (s.heap.nextLoc,g) ∧
      let u := after s (Mem.pushed s.toMSSACore k n a d (sp+p) g) next []
      Edge m u s ∧ Area m fn fr sp cursor top fp v map u ∧
      ValRel g (.ptr s.heap.nextLoc 0) (Bits.ofNat 64 (sp+p)) := by
  have arch := (checkFlatX86_iff.mp valid).1
  obtain ⟨p,g,get,step,edge,heap,locals,ptr⟩ := path.placeLocal safe valid area.member
    area.plan live expr inside area.next (area.usage arch) area.small area.align area.power
    area.pad area.pos area.lo area.hi area.locals area.heap area.free area.index.indexed area.index.fresh
  obtain ⟨q,find,_,fits,_⟩ := (LocalLayout.fromFrame arch area.plan).1.slot
    (stackCovers arch inside) (scalarStackAlloc valid area.member inside)
  cases Option.some.inj (get.symm.trans find)
  have bound : sp+p+n ≤ 2^47 := by have := area.hi; have := area.topLow; omega
  refine ⟨p,g,get,step,edge,?_,ptr⟩
  refine {area with
    locals, heap, free := area.free.push step,
    index := area.index.alloc step bound, next := Nat.max_le.mpr ⟨area.next,bound⟩, used := ?_}
  change s.stackUsed + rawPaddedStackBytes n a =
    rawPaddedStackBytes n a + localCost s.stackSlots + savedCost s.callStack
  rw [area.used]; omega

theorem release (area : Area m fn fr sp cursor top fp v map s)
    (path : Reached view l m base s) (safe : Safe view l m base)
    (arch : m.arch = .x86_64) (live : s.status = .running)
    (expr : s.expr = .step (.stackFree k) next) :
    ∃ loc sz rest g, s.stackSlots = (k,loc,sz)::rest ∧ s.heap.freeBlock loc = some g ∧
      let u := after s {s.toMSSACore with
        heap := g, stackSlots := rest,
        stackUsed := s.stackUsed-sz} next []
      Edge m u s ∧ Area m fn fr sp cursor top fp v map u := by
  obtain ⟨loc,sz,rest,g,slots,step,edge,heap,keep⟩ := path.freeEdge safe live expr area.heap
  have locals := area.locals
  have free := area.free
  have used := area.used
  rw [slots] at locals free used
  refine ⟨loc,sz,rest,g,slots,step,edge,?_⟩
  refine {area with
    locals := locals.pop (LocalLayout.fromFrame arch area.plan).2 keep,
    heap, free := free.pop step, index := area.index.free step, used := ?_}
  change s.stackUsed - sz = localCost rest + savedCost s.callStack
  change s.stackUsed = sz + localCost rest + savedCost s.callStack at used
  omega

theorem write {g : RawHeap} {bs : List UInt8}
    (area : Area m fn fr sp cursor top fp v map s)
    (step : s.heap.writeBytes k off bs = some g)
    (heap : PendingHeapRel fp y cursor top g map) :
    Area m fn fr sp cursor top fp y map (after s {s.toMSSACore with heap := g} next []) :=
  {area with
    locals := area.locals.write step,heap,free := area.free.write step,
    index := area.index.write step}

end Area
end LambekX86Proof.Flat.Stitch
