import LambekX86Proof.ValFlatAnchoredSetup

namespace LambekX86Proof.Flat.Stitch.Abi
open LambekBackend RegAlloc LambekSpec
open _root_.X86 _root_.X86.User _root_.X86.User.Linux RuntimeWP

variable {view : ElfView} {m : MSSAProg} {fn : MSSAFunc} {abi : CallABI} {cc : CallConv}
  {ss : List CallSlot} {ps rs : List VClass} {gs vs : List NativeReg} {limit off : Nat}
open Ctrl
variable {l : FlatLayout} {r : Run view l m} {state : MSSAState}
  {f : FlatFunc} {mem : f ∈ l.funcs} {i j cursor lo hi base n x : Nat}
  {a b : IntRegs} {v y : V} {src : X86Reg} {word : U64} {Q : Post}
  {c : NativeLower.Ctx} {addr : NativeLower.Base} {code : NativeLower.Code}
  {fp : Footprint} {first top : Nat}
variable {h : RawHeap} {vals : List RawVal} {ws : List U64} {s : CallSlot} {w : U64}
  {core : MSSACore} {start low stop : Nat} {d : X86Reg} {z : V} {u : IntRegs}
variable {pre post mid : NativeLower.Code} {ms : Mem.Moves}
  {p q : X86Reg} {j' : Nat}

variable {xs ds : List Nat} {sp : Nat} {val : RawVal} {loc : AllocLoc}
open NativeLower
variable {before after : Array NativeLower.Code} {moves : Mem.Moves}
variable {ts : List CallSlot} {initial : RegEnv} {ptr : U64}
variable {caller entry : IntRegs} {map : HeapMap} {ret len : Nat}
  {scope : NativeLower.Scope} {pt : Point} {fr : NativeLower.Frame}
  {kind : MCallTarget} {tail : Bool} {target : U64} {key : Nat} {num : UInt64}


theorem callSetup (old : AtPoint r c pt sp entry map (targetRegs kind ++ xs) state a v)
    (arch : c.arch = .x86_64) (home : c.h = homes c.f)
    (layout : StageFor m c start low stop limit)
    (sig : Signature abi) (ok : callee state.toMSSACore kind = some key)
    (ind : targetRegs kind ≠ [] → (requirements m c.f).indirect = true)
    (out : abi.stackBytes ≤ (requirements m c.f).outgoing)
    (values : state.values xs = some vals) (len : abi.args.length = xs.length)
    (lower : setupCall c kind xs abi false = .ok code) :
    Setup r f state a v code fun b y =>
      Current r c.f c.fr sp map state y ∧ Above r.fp v y (sp+ceiling c start) ∧
      ReadyArgs r.fp y state.toMSSACore kind abi a b sp vals (Mem.plus a .rsp c.fr.result) := by
  have cur := old.current
  have front := layout.front
  have bound : abi.stackBytes ≤ ceiling c start :=
    Nat.le_trans out (Nat.le_min.mpr ⟨front.before.2.2,front.before.2.1⟩)
  have cut := (show ceiling c start ≤ start from Nat.min_le_left ..)
  have beginning := layout.spill.saves.bank.le
  have le := layout.spill.bank.le
  have last := layout.spill.hi
  have area := cur.area.hi
  have room : Region r state (sp-headroom) sp (sp+abi.stackBytes) v :=
    ⟨cur.ambient,cur.code,cur.area.lo,Nat.le_trans cur.text cur.area.lo,by omega⟩
  have targets : Destinations r .sp a v sp (sp+abi.stackBytes) sp abi.args := by
    constructor
    intro n hit
    obtain ⟨pad,hi⟩ := sig.args.stack hit
    have := cur.aligned
    exact ⟨⟨old.rsp⟩,by decide,fun h => (h rfl).elim,by omega,by omega,by omega⟩
  refine setup (tail := false) (caller := a) old arch home layout sig ok ind values len (.inr (by omega))
    (.inl (Nat.add_le_add_left (Nat.le_trans out front.outgoing) _)) room targets lower ?_
  intro y z capture put
  have writes := capture.trans (put.widen (Nat.le_refl _) (Nat.add_le_add_left bound _))
  have after := cur.privateStores layout.spill writes cur.area.lo (by omega)
  exact ⟨after.area.heap,after.code,(fun h => nomatch h),
    fun _ ready => ⟨after,writes.above,ready⟩⟩

theorem tailBudget (budget : Budget m fn scope (.tailCall kind xs abi))
    (used : targetRegs kind ≠ []) : (requirements m fn).indirect = true := by
  obtain ⟨env,a,_,fit⟩ := budget
  cases kind <;> try contradiction
  all_goals exact fit.target (by simp [needsIn,targetRegs])

theorem incomingLink (plan : frame m.arch fn (requirements m fn) = .ok fr)
    (arch : m.arch = .x86_64) (pos : 0 < fn.abi.stackBytes) : fr.link = true := by
  rw [arch] at plan
  simp [frameLink plan,pos]

theorem incomingTargets (old : AtPoint r c pt sp entry map xs state a v)
    (act : Activation r.fp r.x.rsp c.fr sp caller entry v)
    (mapped : v.kernel.stack.low * pageBytes ≤ (caller.gpr.get .rsp).toNat)
    (sig : Signature abi) (size : abi.stackBytes ≤ c.f.abi.stackBytes) :
    let base := (caller.gpr.get .rsp).toNat+8
    Destinations r .incoming a v base (base+abi.stackBytes) base abi.args := by
  constructor
  intro n hit
  obtain ⟨pad,hi⟩ := sig.args.stack hit
  have on := incomingLink old.current.area.plan (checkFlatX86_iff.mp r.valid).1 (by omega)
  have rbp := BasePointer.fixed r.valid old.current.area.member old.saved
  have := act.aligned
  exact ⟨act.incoming on rbp,by decide,fun _ => by omega,by omega,by omega,by omega⟩

end LambekX86Proof.Flat.Stitch.Abi
