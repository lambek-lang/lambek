import LambekX86Proof.ValMachBirth
import LambekX86Proof.ValMachAllocate

/-! A stack request is a control boundary. The machine is allowed to
block only on a failed explicit placement. Overflow traps on either side
before attempting to use the chosen address. -/
namespace LambekX86Proof.ValMach
open LambekSpec LambekBackend

variable {p : Prog} {types : RawProgTypes} {r : RawState} {s : MSSAState}
  {a : MSSAMachine} {depth n align len ptr al cell lo hi brand i j frame mem : Nat}
  {ft : RawFuncTypes} {rest : MSSAExpr} {e : Expr}

def reserveAt (r : RawState) (choice : RawChoice) (align : Nat) :=
  choice.allocAddr.getD (rawPaddedStackBytes r.nextAddr align)

def stackRaw (r : RawState) (e : Expr) (g : RawHeap) (k n align len ptr al : Nat) :=
  let size := rawPaddedStackBytes n align
  let u := born r len ptr al r.heap.nextLoc (.ofNat n)
  {u with expr := e,heap := g,
          nextAddr := max r.nextAddr (k+n),hwStack := (r.heap.nextLoc,size)::r.hwStack,
          stackUsed := r.stackUsed+size}

def stackMach (s : MSSAState) (rest : MSSAExpr) (g : RawHeap) (l k n align ptr depth : Nat) :
    MSSAState :=
  let size := rawPaddedStackBytes n align
  {s with expr := rest,regs := s.regs.insert ptr (.ptr l 0),heap := g,
          nextAddr := max s.nextAddr (k+n),stackSlots := (depth,l,size)::s.stackSlots,
          stackUsed := s.stackUsed+size,attempts := s.attempts+1}

def request (r : RawState) (s : MSSAState) (n align : Nat) :=
  r.heap.allocBlock .w64 (reserveAt r s.choice align) n align true

theorem pushState (st : Storage depth r s.toMSSACore)
    (safe : Safe p types r) (width : p.wordWidth = .w64) (closed : p.hasExtern = false)
    (table : types.get r.funcId = some ft) (live : r.status = .running)
    (pc : r.expr = .step (.mem (.pushStack n align cell lo hi brand len ptr al i j frame mem)) e)
    (done : s.expr = .step (.stackAlloc depth n align ptr) rest) :
    let go := RawMachine.transition p types zeroMmio noRawExtern a.stackLimit s.choice r
    let k := reserveAt r s.choice align
    (go = some {r with expr := e,status := .trapped} ∧
      MSSAStep a s {s with expr := rest,status := .trapped}) ∨
    (¬MSSAPlacementOK s ∧ stepMSSA a s = none) ∨
    ∃ g, request r s n align = some (r.heap.nextLoc,g) ∧
      go = some (stackRaw r e g k n align len ptr al) ∧
      MSSAStep a s (stackMach s rest g r.heap.nextLoc k n align ptr depth) ∧
      Safe p types (stackRaw r e g k n align len ptr al) := by
  have matching (valid : MSSAPlacementOK s) :
      ∃ out, RawMachine.transition p types zeroMmio noRawExtern a.stackLimit s.choice r = some out ∧
        Safe p types out := by
    apply safe.step closed live
    unfold Placement
    unfold MSSAPlacementOK at valid
    rw [pc,width,← st.heap]
    rw [done] at valid
    exact valid
  dsimp only
  have run := st.status.trans live
  by_cases trap : (r.stackUsed + rawPaddedStackBytes n align > a.stackLimit ||
      reserveAt r s.choice align + n ≥ WordWidth.w64.maxAddr) = true
  · left
    unfold reserveAt at trap
    constructor
    · simp only [RawMachine.transition,pc,table,RawMachine.memory,RawMachine.push,width,trap,
        ↓reduceIte,Option.bind_eq_bind,Option.bind_some,Option.pure_def]
    simp only [MSSAStep,stepMSSA,run,MSSACore.transition,done,stepMSSAInstr,MSSACore.push,
      st.used,st.next,trap,↓reduceIte,Option.bind_eq_bind,Option.bind_some,Option.pure_def,
      Option.map_some,List.append_nil]
  right
  have fits (valid : request r s n align = none) :
      RawMachine.transition p types zeroMmio noRawExtern a.stackLimit s.choice r = none := by
    unfold request reserveAt at valid
    unfold reserveAt at trap
    simp only [RawMachine.transition,pc,table,RawMachine.memory,RawMachine.push,width,trap,Bool.false_eq_true,
      ↓reduceIte,RawMachine.allocate,valid,Option.bind_eq_bind,Option.bind_some,Option.bind_none]
  cases alloc : request r s n align with
  | none =>
    left
    constructor
    · intro ok
      obtain ⟨_,go,_⟩ := matching ok
      rw [fits alloc] at go
      cases go
    unfold request reserveAt at alloc
    unfold reserveAt at trap
    simp only [stepMSSA,run,MSSACore.transition,done,stepMSSAInstr,MSSACore.push,
      st.used,st.next,st.heap,st.slots,st.levels,trap,Bool.false_eq_true,↓reduceIte,colours_fresh _ (Nat.le_refl _),
      Option.isNone_none,guard,Option.bind_eq_bind,Option.bind_some,Option.pure_def,
      alloc,Option.bind_none,Option.map_none]
  | some pair =>
    right
    obtain ⟨l,g⟩ := pair
    obtain ⟨_,rfl,_,_⟩ := RawHeap.alloc_fresh alloc
    refine ⟨g,rfl,?_⟩
    have place : MSSAPlacementOK s := by
      unfold MSSAPlacementOK
      rw [done]
      intro addr hit
      unfold request reserveAt at alloc
      rw [hit,Option.getD_some] at alloc
      rw [st.heap,alloc]
      rfl
    obtain ⟨_,act,safe'⟩ := matching place
    unfold request reserveAt at alloc
    unfold reserveAt at trap
    have go : RawMachine.transition p types zeroMmio noRawExtern a.stackLimit s.choice r =
        some (stackRaw r e g (reserveAt r s.choice align) n align len ptr al) := by
      simp only [RawMachine.transition,pc,table,RawMachine.memory,RawMachine.push,width,trap,Bool.false_eq_true,
        ↓reduceIte,RawMachine.allocate,alloc,Option.bind_eq_bind,Option.bind_some,Option.pure_def]
      rfl
    rw [go] at act
    cases act
    refine ⟨go,?_,safe'⟩
    simp only [MSSAStep,stepMSSA,run,MSSACore.transition,done,stepMSSAInstr,MSSACore.push,
      st.used,st.next,st.heap,st.slots,st.levels,trap,Bool.false_eq_true,↓reduceIte,colours_fresh _ (Nat.le_refl _),
      Option.isNone_none,guard,Option.bind_eq_bind,Option.bind_some,Option.pure_def,alloc,
      Option.map_some,List.append_nil,stackMach,reserveAt,MSSACore.put]

end LambekX86Proof.ValMach
