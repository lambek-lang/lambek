import LambekX86Proof.ValFlatAnchoredAdjusted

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



theorem receipt (old : AtPoint r c pt sp entry map pt.through state a v)
    (site : pt ∈ liveness m.arch c.f) (arch : c.arch = .x86_64) (home : c.h = homes c.f)
    (bounds : Spill.Bounds c.f c.fr start low stop)
    (defs : Defs.Bound c.f pt.defs []) (len : ss.length = pt.defs.length)
    (slots : Slots limit ss) (sources : Incoming a addr (sp+low) (sp+stop) base ss)
    (packet : Packet r.fp v a base ss ws)
    (lower : receive c pt.defs ss addr = .ok code)
    (bound : RawMachine.bindVals initial pt.defs vals = some state.regs)
    (words : Words state.heap vals ws) :
    Setup r f state a v code fun b y =>
      AtPoint r c pt sp entry map pt.liveOut state b y ∧
      Above r.fp v y (sp+c.fr.spec.bytes) := by
  obtain rfl := old.rsp
  let ptr := a.gpr.get .rsp
  have cur := old.current
  have member := cur.area.member
  have ctx : Receiving r c a v ptr.toNat low stop :=
    ⟨r.valid,member,Copy.setup r.valid member home,arch,rfl,cur.aligned,bounds.bank⟩
  have outputs := Copy.outputs (c := c) r.valid member bounds.bank site defs.unique
  obtain ⟨ts,targets,plan⟩ := ctx.plan (f := f) defs len slots sources packet outputs lower
  refine ⟨plan.linear,?_⟩
  intro mem i j Q path span ip k
  have lo : ptr.toNat-headroom ≤ ptr.toNat+low := Nat.le_trans cur.area.lo (Nat.le_add_right ..)
  have last := Nat.le_trans (Nat.add_le_add_left bounds.hi ptr.toNat) cur.area.hi
  have high := Nat.le_trans last cur.area.topLow
  have room : Region r state (ptr.toNat-headroom) (ptr.toNat+low) (ptr.toNat+stop) v :=
    ⟨cur.ambient,cur.code,lo,Nat.le_trans cur.text lo,last⟩
  refine plan.execute path room span ip ?_
  intro b y rip data stable out writes keep
  have regs := targets.regs (core := state.toMSSACore) defs.unique bound words data
  have bypass := targets.bypass outputs stable out high keep
  have through := bypass.through (dst := state.toMSSACore) r.valid member site bounds.bank high
    old.regs (fun _ _ => rfl) rfl
  have hidden : Below r.fp v y (ptr.toNat+start) :=
    fun h => writes.keepBelow (Nat.le_trans h (Nat.add_le_add_left bounds.saves.bank.le _))
  refine k _ _ rip ⟨⟨cur.privateStores bounds writes lo (Nat.le_refl _),old.abi,
    by rw [stable.rsp],bypass.saved r.valid member site
      (savedBelow old.saved bounds.saves writes.keepBelow),
    hiddenBelow old.abi old.hidden bounds.saves hidden,?_⟩,
    fun h => writes.above (Nat.le_trans (Nat.add_le_add_left bounds.hi _) h)⟩
  intro x hit
  by_cases mem : x ∈ pt.defs
  · exact regs _ mem
  exact through _ (Live.memThrough.mpr ⟨hit,mem⟩)

end LambekX86Proof.Flat.Stitch.Abi
