import LambekX86Proof.ValFlatTemplatesMemAbi

namespace LambekX86Proof.Flat.Mem
open LambekBackend RegAlloc
open LambekSpec hiding Instr
open _root_.X86 _root_.X86.User _root_.X86.User.Linux RuntimeWP


variable {view : ElfView} {p : MSSAProg} {l : FlatLayout} {f : FlatFunc}
  {base i j n : Nat} {fp : Footprint} {a : IntRegs} {v : V}
  {ω : Type} {W : World interface ω} {e h launch} {goal : TraceSpec interface} {Q : Post}

variable {c : NativeLower.Ctx} {xs : NativeLower.Code} {P : Post} {vs : List Nat}
  {abi : CallABI} {target : MCallTarget} {tail : Bool}

def resultWP (view : ElfView) (l : FlatLayout) (f : FlatFunc) (base : Nat)
    (fp : Footprint) (P : Post) (code : NativeLower.Code) : Post :=
  fun a v => copyWP view l f base fp P code a v ∨
    ∃ r n, code = [.x (.leaDisp r .rsp n)] ∧
      P (a.set (reg r) (a.gpr.get .rsp + Bits.ofInt 64 n)) v

theorem resultBlock (ready : ReadyHost e h .any launch W) (code : Code view base fp v)
    (apart : v.kernel.space.Apart) (rip : a.rip = pc view base i)
    (win : Window view p l f i j xs)
    (wp : resultWP view l f base fp P xs a v)
    (k : ∀ t y, Code view base fp y → y.kernel.space.Apart → P t y →
      Block h.config fp W goal Q {t with rip := pc view base j} y) :
    Block h.config fp W goal Q a v := by
  rcases wp with pre|⟨r,n,rfl,post⟩
  · exact copyBlock ready code apart rip win pre k
  exact leaBase ready code rip win (k _ _ code apart post)

def resultCode (c : NativeLower.Ctx) (abi : CallABI) (tail : Bool) :
    NativeLower.Result NativeLower.Code :=
  match abi.returnABI with
  | .sret r => if tail then pure (NativeLower.slot false r c.fr.hidden)
      else NativeLower.stackAddr r c.fr.result
  | _ => pure []

def saveTarget (c : NativeLower.Ctx) (target : MCallTarget) :=
  NativeLower.concat (targetRegs target) fun x => do
    let r := NativeLower.scratch c.arch
    return (← NativeLower.reloadCode c x r) ++ NativeLower.slot true r c.fr.target

def getTarget (c : NativeLower.Ctx) (target : MCallTarget) :
    NativeLower.Result NativeLower.Code :=
  let tmp := NativeLower.scratch c.arch
  match target with
  | .closure _ => NativeLower.memory false tmp (.ptr tmp) 0 (NativeLower.wordW c.arch)
  | _ => pure []

def restoreTarget (c : NativeLower.Ctx) (target : MCallTarget) :=
  if (targetRegs target).isEmpty then []
  else NativeLower.slot false (NativeLower.scratch c.arch) c.fr.target

def SetupWP (view : ElfView) (l : FlatLayout) (f : FlatFunc) (base : Nat) (fp : Footprint)
    (P : Post) (c : NativeLower.Ctx) (target : MCallTarget) (vs : List Nat)
    (abi : CallABI) (tail : Bool) : Post :=
  fun a v => ∀ cap result deref, saveTarget c target = .ok cap →
    resultCode c abi tail = .ok result → getTarget c target = .ok deref →
    let last := copyWP view l f base fp P (restoreTarget c target ++ deref)
    let out : Post := fun b y => ∀ pc', resultWP view l f base fp
      (fun z w => ∀ addr, last {z with rip := addr} w) result {b with rip := pc'} y
    copyWP view l f base fp (fun t y => ∀ pc', AbiWP view l f base fp out {t with rip := pc'} y
      (sendPlan c vs abi.args (if tail then .incoming else .sp))) cap a v

def ReturnsWP (view : ElfView) (l : FlatLayout) (f : FlatFunc) (base : Nat) (fp : Footprint)
    (P : Post) (c : NativeLower.Ctx) (vs : List Nat) (abi : CallABI)
    (xs : NativeLower.Code) : Post :=
  fun a v => match abi.returnABI with
    | .direct => AbiWP view l f base fp P a v (sendPlan c vs abi.rets .sp)
    | .bare => AbiWP view l f base fp P a v (sendPlan c vs abi.rets .incoming)
    | .sret _ => copyWP view l f base fp P xs a v

variable (ready : ReadyHost e h .any launch W) (code : Code view base fp v)
    (apart : v.kernel.space.Apart) (rip : a.rip = pc view base i)
    (arch : c.arch = .x86_64)
    (win : Window view p l f i j xs)
    (k : ∀ t y, Code view base fp y → y.kernel.space.Apart → P t y →
      Block h.config fp W goal Q {t with rip := pc view base j} y)
include ready code apart rip arch win k

theorem setupCall (lower : NativeLower.setupCall c target vs abi tail = .ok xs)
    (pre : SetupWP view l f base fp P c target vs abi tail a v) : Block h.config fp W goal Q a v := by
  rw [NativeLower.setupCall] at lower
  obtain ⟨cap,save,more⟩ := bindOk lower
  obtain ⟨args,send,next⟩ := bindOk more
  have rest : (resultCode c abi tail >>= fun result =>
      getTarget c target >>= fun deref =>
        pure (cap ++ args ++ result ++ restoreTarget c target ++ deref)) = .ok xs := by
    unfold resultCode
    cases ret : abi.returnABI <;> rw [ret] at next <;> cases tail <;> cases target <;> exact next
  obtain ⟨result,out,last⟩ := bindOk rest
  obtain ⟨deref,get,eq⟩ := bindOk last
  have shape : xs = cap ++ args ++ result ++ (restoreTarget c target ++ deref) := by
    cases eq; rw [← List.append_assoc]
  rw [shape] at win
  obtain ⟨i₃,init,finish⟩ := win.split
  obtain ⟨i₂,start,hidden⟩ := init.split
  obtain ⟨i₁,first,values⟩ := start.split
  refine copyBlock ready code apart rip first (pre cap result deref save out get)
    fun t y ok dis wp => sendValues ready ok dis rfl arch values ?_ send (wp (pc view base i₁))
  intro u z fetch good resultPre
  refine resultBlock ready fetch good rfl hidden (resultPre (pc view base i₂)) fun b w valid space suffix => ?_
  exact copyBlock ready valid space rfl finish (suffix (pc view base i₃)) k

theorem returns (lower : NativeLower.returns c vs abi = .ok xs)
    (pre : ReturnsWP view l f base fp P c vs abi xs a v) : Block h.config fp W goal Q a v := by
  unfold ReturnsWP at pre
  rw [NativeLower.returns] at lower
  cases ret : abi.returnABI <;> rw [ret] at pre lower
  · exact sendValues ready code apart rip arch win k lower pre
  · exact copyBlock ready code apart rip win pre k
  · exact sendValues ready code apart rip arch win k lower pre

end LambekX86Proof.Flat.Mem
