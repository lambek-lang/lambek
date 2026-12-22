import LambekX86Proof.ValFlatTemplatesCtrlReturn
import LambekX86Proof.ValFlatTemplatesCtrlEdge

namespace LambekX86Proof.Flat
open LambekBackend hiding Flags
open LambekSpec hiding Instr
open _root_.X86 _root_.X86.User _root_.X86.User.Linux RuntimeWP
open Alu

namespace Ctrl
variable {c : Context} {t u : FileRegs} {f : Flags} {v : V} {Q : Post}
  {i j n dest : Nat} {a : IntRegs} {r : X86Reg}

variable {s : MSSAState} {dst : MSSACore} {limit : Nat} {ctx : NativeLower.Ctx}
  {p : Plan} {args : List MVReg} {ps : MPorts} {body next : MSSAExpr} {id : Nat}
  {fn : MSSAFunc} {env : NativeLower.Scope} {key : JoinId}


variable {src : MSSACore} {kind : MCallTarget} {sig : CallABI} {ds : List MVReg}
  {img : ImageOffsets} {xs : NativeLower.Code}

private theorem arity {vs : List RawVal} {regs out : RegEnv}
    (bind : RawMachine.bindVals regs args vs = some out) : args.length = vs.length := by
  induction args generalizing regs vs with
  | nil => cases vs <;> first | rfl | contradiction
  | cons x args ih =>
    cases vs with
    | nil => contradiction
    | cons y vs => exact congrArg Nat.succ (ih (regs := regs.insert x y) (vs := vs) bind)

private theorem values_length {vs} (read : src.values args = some vs) :
    vs.length = args.length := by
  unfold MSSACore.values at read
  induction args generalizing vs with
  | nil => cases read; rfl
  | cons x args ih =>
    simp only [List.mapM_cons,bind,Option.bind_eq_some_iff,pure,Option.some.injEq] at read
    obtain ⟨_,_,_,tail,rfl⟩ := read
    exact congrArg Nat.succ (ih tail)

def callee (src : MSSACore) : MCallTarget → Option FuncId
  | .direct fn => some fn
  | .indirect x => do RawMachine.codeId src.heap (← src.word x)
  | .closure x => do RawMachine.codeId src.heap (← src.load .u64 (← src.word x))
  | .extern _ => none

theorem enter_target (enter : src.enter c.prog kind args = some dst) :
    callee src kind = some dst.funcId ∧
    ∃ fn ∈ c.prog.funcs, fn.id = dst.funcId ∧ dst.expr = fn.body ∧
      fn.params.length = args.length := by
  have form : src.enter c.prog kind args = (do
      let id ← callee src kind
      let fn ← c.prog.funcs.find? (·.id == id)
      let regs ← RawMachine.bindVals .empty (fn.params.map Prod.fst) (← src.values args)
      return { src with funcId := id, expr := fn.body, regs, joins := .empty, loopTarget := none, stackSlots := [] }) := by
    cases kind <;> simp only [MSSACore.enter,callee,bind,Option.bind_assoc] <;> rfl
  rw [form] at enter
  simp only [bind,pure,Option.bind_eq_some_iff,Option.some.injEq] at enter
  obtain ⟨id,target,fn,hit,vs,read,regs,bound,rfl⟩ := enter
  refine ⟨?_,fn,List.mem_of_find?_eq_some hit,(by have h := List.find?_some hit; exact eq_of_beq h),rfl,?_⟩
  · exact target
  have count := arity bound
  rw [List.length_map] at count
  exact count.trans (values_length read)

def Site (fn : MSSAFunc) (kind : MCallTarget) (args ds : List MVReg)
    (sig : CallABI) (next : MSSAExpr) :=
  Inside (.call kind args ds sig next) fn.body ∨ Inside (.tailCall kind args sig) fn.body

theorem checked_abi (member : fn ∈ c.prog.funcs) (path : Site fn kind args ds sig next)
    (enter : src.enter c.prog kind args = some dst) :
    ∃ g ∈ c.prog.funcs, g.id = dst.funcId ∧ dst.expr = g.body ∧
      g.params.length = args.length ∧ ((∀ id, kind ≠ .direct id) → g.abi = sig) := by
  obtain ⟨target,g,mem,eq,body,len⟩ := enter_target enter
  refine ⟨g,mem,eq,body,len,?_⟩
  intro dyn
  apply indirectABI _ mem len
  cases kind with
  | direct id => exact (dyn id rfl).elim
  | extern => contradiction
  | indirect x =>
    apply scalarIndirect (x := x) (ds := ds) (e := next) c.valid member
    exact path.imp_right (fun h => .inr (.inl h))
  | closure x =>
    apply scalarIndirect (x := x) (ds := ds) (e := next) c.valid member
    exact .inr (path.imp_right (fun h => .inr h))

def Prepared (src : MSSACore) (a : IntRegs) : MCallTarget → Prop
  | .direct _ => True
  | .indirect x => ∀ w, src.word x = some w → a.gpr.get .r11 = w.toBitVec
  | .closure x => ∀ ptr w, src.word x = some ptr → src.load .u64 ptr = some w →
      a.gpr.get .r11 = w.toBitVec
  | .extern _ => False

private theorem address_of_id {id : FuncId} {w : UInt64}
    (image : AddressRel c.view c.base img src.heap)
    (target : RawMachine.codeId src.heap w = some id) :
    ∃ off, (id,off) ∈ img.text ∧ w.toBitVec = c.pcAt off := by
  unfold RawMachine.codeId at target
  obtain ⟨pair,hit,rfl⟩ := Option.map_eq_some_iff.mp target
  have found := List.find?_some hit
  have value : pair.2 = w.toNat := eq_of_beq found
  have mem := List.mem_of_find?_eq_some hit
  rw [image.code] at mem
  obtain ⟨⟨k,off⟩,atAddr,rfl⟩ := List.mem_map.mp mem
  refine ⟨off,atAddr,?_⟩
  apply BitVec.eq_of_toNat_eq
  change w.toNat = (c.base+c.view.baseVaddr+(c.view.entryOff+off))%2^64
  change c.base+c.view.baseVaddr+(c.view.entryOff+off) = w.toNat at value
  rw [value,Nat.mod_eq_of_lt (show w.toNat < 2^64 from w.toBitVec.isLt)]

theorem internal_target (image : AddressRel c.view c.base img src.heap)
    (placed : ∀ id, id = dst.funcId → ∃ off, (id,off) ∈ img.text ∧
      c.layout.heap.codeAddrs.lookup id = some (origin c.view+off))
    (enter : src.enter c.prog kind args = some dst) (ready : Prepared src a kind) :
    ∃ off, (dst.funcId,off) ∈ img.text ∧ Internal c a off kind := by
  have hit := (enter_target enter).1
  cases kind with
  | extern => contradiction
  | direct id =>
    have eq : id = dst.funcId := Option.some.inj hit
    rw [← eq]
    exact placed id eq
  | indirect x =>
    obtain ⟨w,read,target⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨off,mem,eq⟩ := address_of_id image target
    exact ⟨off,mem,(ready w read).trans eq⟩
  | closure x =>
    simp only [callee,bind,Option.bind_eq_some_iff] at hit
    obtain ⟨ptr,read,w,load,target⟩ := hit
    obtain ⟨off,mem,eq⟩ := address_of_id image target
    exact ⟨off,mem,(ready ptr w read load).trans eq⟩

end Ctrl
end LambekX86Proof.Flat
