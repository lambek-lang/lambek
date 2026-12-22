import LambekX86Proof.ValFlatTemplatesCtrlMoves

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


variable {kind : MCallTarget} {sig : CallABI} {xs : NativeLower.Code}
  {tail : Bool} {P : Post} {src : MSSACore}

def capture (ctx : NativeLower.Ctx) (kind : MCallTarget) :=
  NativeLower.concat (RegAlloc.targetRegs kind) fun x => do
    return (← NativeLower.reloadCode ctx x (.x86Gpr .r11)) ++
      NativeLower.slot true (.x86Gpr .r11) ctx.fr.target

def resultCode (ctx : NativeLower.Ctx) (tail : Bool) : ReturnABI → NativeLower.Code
  | .sret (.x86Gpr r) =>
    if tail then NativeLower.slot false (.x86Gpr r) ctx.fr.hidden
    else [.x (.leaDisp r .rsp ctx.fr.result)]
  | _ => []

def targetCode (ctx : NativeLower.Ctx) (kind : MCallTarget) : NativeLower.Code :=
  (if (RegAlloc.targetRegs kind).isEmpty then [] else NativeLower.slot false (.x86Gpr .r11) ctx.fr.target) ++
    match kind with
    | .closure _ => [NativeInstr.x (.loadMem .u64 .r11 .r11 0)]
    | _ => []

def ValidResult (sig : CallABI) :=
  ∀ r, sig.returnABI = .sret r → r = .x86Gpr .r10

theorem setup_parts (arch : ctx.arch = .x86_64) (valid : ValidResult sig)
    (lower : NativeLower.setupCall ctx kind args sig tail = .ok xs) :
    ∃ pre moves, capture ctx kind = .ok pre ∧
      NativeLower.sendValues ctx args sig.args (if tail then .incoming else .sp) = .ok moves ∧
      xs = pre ++ moves ++ resultCode ctx tail sig.returnABI ++ targetCode ctx kind := by
  rw [NativeLower.setupCall] at lower
  dsimp only at lower
  rw [arch] at lower
  obtain ⟨pre,first,more⟩ := Mem.bindOk lower
  obtain ⟨moves,second,last⟩ := Mem.bindOk more
  refine ⟨pre,moves,first,second,?_⟩
  have eq : Except.ok (ε := String)
      (pre ++ moves ++ resultCode ctx tail sig.returnABI ++ targetCode ctx kind) = .ok xs := by
    unfold targetCode
    rw [← List.append_assoc]
    cases h : sig.returnABI with
    | direct | bare => rw [h] at last; cases kind <;> exact last
    | sret g =>
      have key := valid _ h
      subst g
      rw [h] at last
      cases tail <;> cases kind <;> exact last
  exact (Except.ok.inj eq).symm

def hiddenWP (c : Context) (ctx : NativeLower.Ctx) (tail : Bool) (sig : CallABI)
    (P : Post) : Post :=
  match sig.returnABI with
  | .sret (.x86Gpr r) =>
    if tail then Mem.copyWP c.view c.layout c.fn c.base c.fp P
      (NativeLower.slot false (.x86Gpr r) ctx.fr.hidden)
    else fun a v => P (a.set (reg r) (Mem.plus a .rsp ctx.fr.result)) v
  | _ => P

theorem hidden_block (code : Code c.view c.base c.fp v) (apart : v.kernel.space.Apart)
    (ip : a.rip = c.pcAt i) (valid : ValidResult sig)
    (span : AtCode c i j (resultCode ctx tail sig.returnABI))
    (wp : hiddenWP c ctx tail sig P a v)
    (k : ∀ t y, Code c.view c.base c.fp y → y.kernel.space.Apart → P t y →
      c.wp Q {t with rip := c.pcAt j} y) : c.wp Q a v := by
  unfold hiddenWP at wp
  cases h : sig.returnABI with
  | direct | bare =>
    rw [h] at span wp
    rw [span.empty,← ip] at k
    exact k _ _ code apart wp
  | sret g =>
    have key := valid _ h
    subst g
    rw [h] at span wp
    cases tail with
    | true => exact Mem.copyBlock c.ready code apart ip (window span) wp k
    | false =>
      exact Mem.leaBase c.ready code ip (b := .rsp) (r := .r10) (off := ctx.fr.result)
        (window span) (k _ _ code apart wp)

def resumeAt (c : Context) (P : Post) : Post :=
  fun a v => ∀ cursor, P {a with rip := c.pcAt cursor} v

def Captured (c : Context) (ctx : NativeLower.Ctx) (src : MSSACore) (P : Post)
    (a : IntRegs) (v : V) : MCallTarget → Prop
  | .direct _ => P a v
  | .indirect x =>
    let slot := Mem.plus a .rsp ctx.fr.target
    Mem.Legal .u64 slot ∧ ∃ w, src.word x = some w ∧
      PointsTo v.kernel.space c.fp v.mem .read slot.toNat (Bits.toBytes w.toBitVec) ∧
      P (a.set .r11 w.toBitVec) v
  | .closure x =>
    let slot := Mem.plus a .rsp ctx.fr.target
    Mem.Legal .u64 slot ∧ ∃ ptr w, src.word x = some ptr ∧ src.load .u64 ptr = some w ∧
      PointsTo v.kernel.space c.fp v.mem .read slot.toNat (Bits.toBytes ptr.toBitVec) ∧
      Mem.Legal .u64 ptr.toBitVec ∧
      PointsTo v.kernel.space c.fp v.mem .read ptr.toNat (Bits.toBytes w.toBitVec) ∧
      P ((a.set .r11 ptr.toBitVec).set .r11 w.toBitVec) v
  | .extern _ => False

theorem captured_wp (h : Captured c ctx src P a v kind) :
    Mem.copyWP c.view c.layout c.fn c.base c.fp (fun b y => Prepared src b kind ∧ P b y)
      (targetCode ctx kind) a v := by
  cases kind with
  | direct => exact ⟨trivial,h⟩
  | extern => contradiction
  | indirect x =>
    obtain ⟨slot,w,word,read,post⟩ := h
    refine ⟨slot,w.toBitVec,read,?_,post⟩
    intro w' other
    cases Option.some.inj (word.symm.trans other)
    rfl
  | closure x =>
    obtain ⟨slot,ptr,w,word,load,read,legal,code,post⟩ := h
    have eq : Mem.plus (a.set (reg .r11) ptr.toBitVec) .r11 0 = ptr.toBitVec :=
      BitVec.add_zero _
    refine ⟨slot,ptr.toBitVec,read,?_,w.toBitVec,?_,?_,post⟩
    · rw [eq]; exact legal
    · rw [eq]; exact code
    intro ptr' w' other otherLoad
    cases Option.some.inj (word.symm.trans other)
    cases Option.some.inj (load.symm.trans otherLoad)
    rfl

def SetupWP (c : Context) (ctx : NativeLower.Ctx) (kind : MCallTarget) (args : List MVReg)
    (sig : CallABI) (tail : Bool) (src : MSSACore) (P : Post) (a : IntRegs) (v : V) :=
  ∀ pre, capture ctx kind = .ok pre →
    let finish : Post := fun b y => Captured c ctx src P b y kind
    Mem.copyWP c.view c.layout c.fn c.base c.fp
      (resumeAt c fun b y => Mem.AbiWP c.view c.layout c.fn c.base c.fp
        (resumeAt c (hiddenWP c ctx tail sig (resumeAt c finish))) b y (Mem.sendPlan ctx args sig.args
          (if tail then .incoming else .sp))) pre a v

theorem setup_block (code : Code c.view c.base c.fp v) (apart : v.kernel.space.Apart)
    (ip : a.rip = c.pcAt i) (arch : ctx.arch = .x86_64) (valid : ValidResult sig)
    (lower : NativeLower.setupCall ctx kind args sig tail = .ok xs)
    (span : AtCode c i j xs) (wp : SetupWP c ctx kind args sig tail src P a v)
    (k : ∀ t y, Code c.view c.base c.fp y → y.kernel.space.Apart → Prepared src t kind →
      P t y → c.wp Q {t with rip := c.pcAt j} y) : c.wp Q a v := by
  obtain ⟨pre,moves,first,second,rfl⟩ := setup_parts arch valid lower
  obtain ⟨_,init,target⟩ := cut span
  obtain ⟨_,init,hidden⟩ := cut init
  obtain ⟨_,save,send⟩ := cut init
  refine Mem.copyBlock c.ready code apart ip (window save) (wp pre first) fun t y cy dy argsWP => ?_
  refine Mem.sendValues c.ready cy dy rfl arch (window send) ?_ second (argsWP _)
  intro u z cz dz hiddenPre
  refine hidden_block cz dz rfl valid hidden (hiddenPre _) fun b w cw dw restore => ?_
  exact Mem.copyBlock c.ready cw dw rfl (window target) (captured_wp (restore _)) fun x v' cv dv result =>
    k x v' cv dv result.1 result.2

end Ctrl
end LambekX86Proof.Flat
