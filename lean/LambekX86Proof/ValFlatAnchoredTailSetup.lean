import LambekX86Proof.ValFlatAnchoredCallSetup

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


variable {dest : Stitch.Destination}

structure TailReady (r : Run view l m) (state : MSSAState) (c : Ctx) (pt : Point)
    (sp : Nat) (map : HeapMap) (caller entry a : IntRegs) (target : U64)
    (kind : MCallTarget) (abi : CallABI) (vals : List RawVal)
    (v : V) (b : IntRegs) (y : V) : Prop where
  boundary : Boundary r state.heap state.nextAddr state.ioLog map (caller.gpr.get .rsp).toNat y
  act : Activation r.fp r.x.rsp c.fr sp caller entry y
  saved : SavedRel r.fp y c.fr sp entry a (SW.savedAt c.f.shrinkWrap pt)
  slot : ReturnSlot r.fp y (caller.gpr.get .rsp) target
  above : Above r.fp v y (afterArgs caller c.f.abi)
  args : ReadyArgs r.fp y state.toMSSACore kind abi a b
    ((caller.gpr.get .rsp).toNat+8) vals (caller.gpr.get .r10)

theorem tailSetup (old : AtPoint r c pt sp entry map (targetRegs kind ++ xs) state a v)
    (run : Running r dest c.f c.fr sp caller entry target state v)
    (empty : state.stackSlots = [])
    (arch : c.arch = .x86_64) (home : c.h = homes c.f)
    (layout : StageFor m c start low stop limit)
    (sig : Signature abi) (ok : callee state.toMSSACore kind = some key)
    (budget : Budget m c.f scope (.tailCall kind xs abi))
    (size : abi.stackBytes ≤ c.f.abi.stackBytes) (same : abi.returnABI = c.f.abi.returnABI)
    (values : state.values xs = some vals) (len : abi.args.length = xs.length)
    (lower : setupCall c kind xs abi true = .ok code) :
    Setup r f state a v code (TailReady r state c pt sp map caller entry a target kind abi vals v) := by
  let base := (caller.gpr.get .rsp).toNat+8
  have cur := old.current
  have act := run.act
  have mapped := run.mapped cur
  have cover := run.cover
  rw [empty] at cover
  have bound := act.geom.hi
  have top := cur.area.topLow
  have left := cur.area.lo
  have hi := layout.spill.hi
  have le := layout.spill.bank.le
  have bank := layout.spill.saves.bank.le
  have front : ceiling c start ≤ start := Nat.min_le_left ..
  have endp : base+abi.stackBytes ≤ afterArgs caller c.f.abi := Nat.add_le_add_left size _
  have fit := Nat.le_trans endp run.link.room
  have begin : (caller.gpr.get .rsp).toNat+8 = base := rfl
  have room : Region r state (sp-headroom) base (base+abi.stackBytes) v :=
    ⟨cur.ambient,cur.code,by omega,Nat.le_trans cur.text (by omega),fit⟩
  have targets := incomingTargets old act mapped sig size
  refine setup (caller := caller) (tail := true) old arch home layout sig ok
    (tailBudget budget) values len (.inl (by omega)) (.inr (by omega))
    room targets lower ?_
  intro y z capture put
  have mid := cur.privateStores layout.spill capture left (by omega)
  have known := Nat.le_trans (Abi.mapped capture) mapped
  have ready := mid.boundary known act.bound cover
  have done := ready.store put mid.ambient.reservation (Nat.le_trans known (Nat.le_add_right _ 8)) fit
    (run.link.free.sub (Nat.le_add_right _ 8) (Nat.le_trans endp (Nat.le_max_left ..)))
  have preserve : Interval r.fp v y (sp+ceiling c start) base :=
    fun lower upper held => put.keepBelow upper (capture.above lower held)
  have ret := run.link.slot
  refine ⟨.ofHeap done.heap,done.code,?_,?_⟩
  · intro _ kind
    have eq := same.symm.trans kind
    have positive : 0 < c.f.abi.sretBytes := by
      rcases old.abi with bad|bad|⟨_,pos⟩ <;> first | exact pos | rw [bad] at eq; contradiction
    obtain ⟨pad,limit⟩ := layout.spill.saves.hidden positive
    have := cur.aligned
    have early : ceiling c start ≤ c.fr.hidden := Nat.min_le_right ..
    refine ⟨by omega,by omega,?_⟩
    rw [← act.hidden]
    exact preserve (by omega) (by rw [toBytes8]; omega) (old.hidden eq)
  intro b args
  have moved : SavedRel r.fp z c.fr sp entry a (SW.savedAt c.f.shrinkWrap pt) := by
    intro g cs
    have orig := old.saved g cs
    split at orig
    · rename_i hit
      obtain ⟨off,get,read⟩ := orig
      have := (layout.spill.saves.bank.word _ _ get).1
      rw [ite_eq_left hit]
      exact ⟨off,get,capture.above (by omega) read⟩
    rename_i miss
    rwa [ite_eq_right miss]
  refine ⟨done,act.preserve (fun l h => preserve (by omega) (by omega)),
    savedBelow moved layout.spill.saves (fun h => put.keepBelow (by omega)),
    {ret with held := preserve (by omega) (by rw [toBytes8]; omega) ret.held},
    fun lo h => put.above (by omega) (capture.above (by omega) h),args⟩

end LambekX86Proof.Flat.Stitch.Abi
