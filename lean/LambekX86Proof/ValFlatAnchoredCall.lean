import LambekX86Proof.ValFlatAnchoredUsage
import LambekX86Proof.ValFlatTemplatesCtrlABI

/-! Match both ordinary and tail calls to the selected function. Direct
calls use the same lookup as the validator. For code pointers, successful
parameter binding selects the arity class checked at the call site. -/
namespace LambekX86Proof.Flat.Stitch
open LambekBackend LambekSpec

variable {view : ElfView} {l : FlatLayout} {m : MSSAProg} {base sp top : Nat}
  {s : MSSAState} {k : MCallTarget} {xs ds : List MVReg} {a : CallABI}
  {next : MSSAExpr} {fn : MSSAFunc} {src dst : MSSACore}

theorem enteredABI {c : Alu.Context} (member : fn ∈ c.prog.funcs)
    (site : Ctrl.Site fn k xs ds a next) (enter : src.enter c.prog k xs = some dst) :
    ∃ g ∈ c.prog.funcs, g.id = dst.funcId ∧ dst.expr = g.body ∧
      g.params.length = xs.length ∧ g.abi = a ∧
      ∃ vs, src.values xs = some vs ∧
        RawMachine.bindVals .empty (g.params.map Prod.fst) vs = some dst.regs ∧
        dst = {src with
          funcId := g.id, expr := g.body, regs := dst.regs, joins := .empty,
          loopTarget := none, stackSlots := []} := by
  have form : src.enter c.prog k xs = (do
      let id ← Ctrl.callee src k
      let g ← c.prog.funcs.find? (·.id == id)
      let regs ← RawMachine.bindVals .empty (g.params.map Prod.fst) (← src.values xs)
      return { src with funcId := id, expr := g.body, regs, joins := .empty, loopTarget := none, stackSlots := [] }) := by
    cases k <;> simp only [MSSACore.enter,Ctrl.callee,bind,Option.bind_assoc] <;> rfl
  rw [form] at enter
  simp only [bind,pure,Option.bind_eq_some_iff,Option.some.injEq] at enter
  obtain ⟨id,target,g,hit,vs,read,regs,bound,rfl⟩ := enter
  have mem := List.mem_of_find?_eq_some hit
  have eq : g.id = id := by have checked := List.find?_some hit; exact eq_of_beq checked
  have length : g.params.length = xs.length := by
    suffices ∀ (ps : List VReg) (rs : RegEnv) (ws : List RawVal),
        RawMachine.bindVals rs ps ws = some regs → ps.length = ws.length by
      have count := this _ _ _ bound
      rw [List.length_map] at count
      apply count.trans
      clear count bound site form
      unfold MSSACore.values at read
      induction xs generalizing vs with
      | nil => cases read; rfl
      | cons x xs ih =>
        simp only [List.mapM_cons,bind,Option.bind_eq_some_iff,pure,Option.some.injEq] at read
        obtain ⟨_,_,_,tail,rfl⟩ := read
        exact congrArg Nat.succ (ih _ tail)
    intro ps
    induction ps with
    | nil => intro rs ws h; cases ws <;> first | rfl | contradiction
    | cons x ps ih =>
      intro rs ws h
      cases ws with
      | nil => contradiction
      | cons v ws => exact congrArg Nat.succ (ih (rs.insert x v) ws h)
  refine ⟨g,mem,eq,rfl,length,?_,vs,read,bound,by rw [eq]⟩
  cases k with
  | extern => contradiction
  | direct key =>
    have checked : directTargetOK c.prog key xs a = true := by
      rcases site with call | tail
      · exact (Bool.and_eq_true_iff.mp (scalarInside c.valid member call)).1
      exact scalarInside c.valid member tail
    cases Option.some.inj (show some key = some id from target)
    simpa [directTargetOK,hit,length] using checked
  | indirect x =>
    apply indirectABI _ mem length
    exact scalarIndirect (x := x) (ds := ds) (e := next) c.valid member
      (site.imp_right (fun h => .inr (.inl h)))
  | closure x =>
    apply indirectABI _ mem length
    exact scalarIndirect (x := x) (ds := ds) (e := next) c.valid member
      (.inr (site.imp_right (fun h => .inr h)))

def suspend (s : MSSACore) (ds : List MVReg) (next : MSSAExpr) : MSSACore :=
  let frame : MSSAFrame := ⟨s.funcId,s.regs,s.joins,s.loopTarget,s.stackSlots,ds,next⟩
  {s with callStack := frame::s.callStack, stackUsed := s.stackUsed + rawCallFrameOverhead .w64}

theorem Reached.callEdge (path : Reached view l m base s) (safe : Safe view l m base)
    (live : s.status = .running) (expr : s.expr = .call k xs ds a next)
    (usage : Usage s.toMSSACore sp top) :
    ∃ dst, (suspend s.toMSSACore ds next).enter m k xs = some dst ∧
      Edge m ⟨dst,s.ioLog,s.mmioLog⟩ s := by
  obtain ⟨_,dst,ok,edge⟩ := path.control safe live (by simp [expr])
  refine ⟨dst,?_,edge⟩
  have no : ¬s.stackUsed + rawCallFrameOverhead .w64 > WordWidth.w64.maxAddr :=
    Nat.not_lt.mpr usage.call
  cases k <;> simp only [MSSACore.control,expr,no,↓reduceIte] at ok <;>
    first | exact ok | contradiction

theorem Reached.tailEdge (path : Reached view l m base s) (safe : Safe view l m base)
    (live : s.status = .running) (expr : s.expr = .tailCall k xs a) :
    s.stackSlots = [] ∧ ∃ dst, s.enter m k xs = some dst ∧
      Edge m ⟨dst,s.ioLog,s.mmioLog⟩ s := by
  obtain ⟨_,dst,ok,edge⟩ := path.control safe live (by simp [expr])
  simp only [MSSACore.control,expr,bind,Option.bind_eq_some_iff] at ok
  obtain ⟨_,empty,enter⟩ := ok
  exact ⟨by simpa [guard] using empty,dst,enter,edge⟩

end LambekX86Proof.Flat.Stitch
