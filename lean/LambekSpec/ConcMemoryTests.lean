import LambekSpec.ConcMemory

namespace LambekSpec.ConcMemoryTests

private def image : Prog := {
  schema := [], packs := [], sigs := [], externs := [], funcs := [], main := 0
  statics := [⟨5,8,.bits (.int .u8),[11,22,33],[]⟩] }

theorem rodata :
    (ViewHeap.initStatic image).map ViewHeap.projectRawHeap = RawHeap.initStaticHeap image ∧
    (ViewHeap.initStatic image >>= fun h => h.readBytesAtView .empty 0 1 2) = some [22,33] ∧
    (ViewHeap.initStatic image >>= fun h => h.writeOrdinary? 0 0 1 [44]) = none :=
  ⟨rfl,rfl,rfl⟩

private def initialized : Option (ViewHeap × MemMsg) := do
  let (l,h) ← ({} : ViewHeap).allocBlock .w64 8192 4 4
  h.writeOrdinary? 0 l 0 [1,2]

theorem visibility :
    (initialized >>= fun (h,_) => h.readBytesAtView .empty 0 0 2) = none ∧
    (initialized >>= fun (h,m) => h.readBytesAtView m.stamp 0 0 2) = some [1,2] ∧
    (initialized >>= fun (h,_) => h.readBytesAtView h.maxView 0 0 2) = some [1,2] ∧
    (initialized >>= fun (h,_) => h.readBytesAtView h.maxView 0 1 2) = none ∧
    (initialized >>= fun (h,_) => h.writeOrdinary? 0 0 0 []) = none :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩

private def disjoint : Option (List UInt8 × List UInt8 × Nat) := do
  let (h,m) ← initialized
  let (g,w) ← h.writeOrdinary? 1 0 2 [3,4]
  return (← g.readBytesAtView m.stamp 0 0 2, ← g.readBytesAtView g.maxView 0 0 4,w.ts)

-- Independent intervals both start at timestamp one.
theorem frame : disjoint = some ([1,2],[1,2,3,4],1) := rfl

private def overlap : Option (List UInt8 × List UInt8 × Bool) := do
  let (h,m) ← initialized
  let (g,_) ← h.writeOrdinary? 1 0 1 [9]
  return (← g.readBytesAtView m.stamp 0 0 2, ← g.readBytesAtView g.maxView 0 0 2,
    (g.promoteAtomic 1 0 0 2 m.stamp (by decide)).isNone)

theorem noRollback : overlap = some ([1,2],[1,9],true) := rfl

private def promoted : Option (ViewHeap × MemMsg × Nat) := do
  let (h,_) ← initialized
  h.promoteAtomic 0 0 0 2 h.maxView (by decide)

theorem wholeObjects :
    (promoted >>= fun (h,_,_) => h.promoteAtomic 1 0 1 1 h.maxView (by decide)) = none ∧
    (promoted >>= fun (h,_,_) => h.demoteAtomic 0 0 1) = none ∧
    (promoted >>= fun (h,_,_) => h.writeAtomic 1 0 0 [3,4] (by decide) 7 .empty false) = none :=
  ⟨rfl,rfl,rfl⟩

private def atomicHistory : Option (List UInt8 × List UInt8 × Nat × Nat × Bool × Bool) := do
  let (h,initial,pid) ← promoted
  let (g,w) ← h.writeAtomic 1 0 0 [7,8] (by decide) pid h.maxView true
  let first ← g.findAtomicMsg 0 0 2 pid initial.ts
  let last ← g.findAtomicMsg 0 0 2 pid w.ts
  return (first.bytes,last.bytes,first.ts,last.ts,
    g.eligibleAtomicMsg initial.stamp 0 0 2 pid false first,
    g.eligibleAtomicMsg initial.stamp 0 0 2 pid true first)

theorem atomicVersions : atomicHistory = some ([1,2],[7,8],2,3,true,false) := rfl

private def nextPhase : Option (Bool × Nat × List UInt8 × Bool) := do
  let (h,initial,pid) ← promoted
  let (g,_) ← h.writeAtomic 1 0 0 [7,8] (by decide) pid .empty false
  let d ← g.demoteAtomic 0 0 2
  let (r,m,fresh) ← d.promoteAtomic 2 0 0 2 d.maxView (by decide)
  return ((d.phases.active.find? (0,1)).isNone,fresh,m.bytes,
    (r.findAtomicMsg 0 0 2 fresh initial.ts).isNone)

theorem demoteAndRepromote : nextPhase = some (true,2,[7,8],true) := rfl

-- rbuf has a pointer at byte 4 and its word at byte 12.
private def pointer : View := .singleton (9,0) 3
private def word : View := .singleton (9,8) 4
private def origins : FieldOriginMap := FieldOriginMap.recordPackSlots .w64 .empty 9 4 6
  [(0,7,pointer),(1,8,word)]

theorem rbufSlots :
    origins.lookupSlot .w64 9 4 0 = some ⟨7,pointer,some 6,0⟩ ∧
    origins.lookupSlot .w64 9 4 1 = some ⟨8,word,some 6,1⟩ ∧
    (origins.eraseRange 9 4 8).lookupSlot .w64 9 4 0 = none ∧
    (origins.eraseRange 9 4 8).lookupSlot .w64 9 4 1 = some ⟨8,word,some 6,1⟩ ∧
    (origins.eraseRange 9 4 16).lookupSlot .w64 9 4 1 = none :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩

end LambekSpec.ConcMemoryTests
