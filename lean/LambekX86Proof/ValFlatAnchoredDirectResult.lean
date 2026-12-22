import LambekX86Proof.ValFlatAnchoredSpan
import LambekX86Proof.ValFlatAnchoredReturnPlan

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
variable {out : SretBatch} {pos endp : Nat}
variable {caller entry : IntRegs} {map : HeapMap} {ret len : Nat}
  {scope : NativeLower.Scope} {pt : Point} {fr : NativeLower.Frame}

theorem ordinaryPlan (arch : c.arch = .x86_64) (home : c.h = homes c.f)
    (cur : AtPoint r c pt sp entry map xs state a v)
    (act : Activation r.fp r.x.rsp c.fr sp caller entry v)
    (buf : Buffer r.x.rsp caller c.f.abi)
    (mapped : v.kernel.stack.low * pageBytes ≤ (caller.gpr.get .rsp).toNat)
    (slots : Slots (resultSize c.f.abi) c.f.abi.rets)
    (atAddr : ∀ n, .mem n .gpr ∈ c.f.abi.rets → addr = .incoming ∧
      AtBase addr a (startOf caller c.f.abi))
    (values : state.values xs = some vals) (len : c.f.abi.rets.length = xs.length)
    (lower : sendValues c xs c.f.abi.rets addr false = .ok code) :
    ∃ ws, Words state.heap vals ws ∧ ReturnPlan r f c sp caller a v state ws code := by
  have area := cur.current.area
  have member := area.member
  have cfg := Copy.setup r.valid member home
  have high := Nat.le_trans area.hi area.topLow
  have frame := act.geom.hi
  have above := buf.lower
  have upper := buf.upper
  obtain ⟨start,low,stop,limit,layout⟩ := Spill.stage r.valid member area.plan
  have fin := layout.spill.hi
  have ctx : Sending r f c state.toMSSACore a v (startOf caller c.f.abi)
      (endOf caller c.f.abi) sp :=
    ⟨r.valid,member,cfg,arch,Statics.symbols (r := r) cur.current.image,
      cur.rsp,cur.current.aligned,high,start,low,stop,layout.spill,.inl (by omega)⟩
  have targets : Destinations r addr a v (startOf caller c.f.abi) (endOf caller c.f.abi)
      (startOf caller c.f.abi) c.f.abi.rets := by
    constructor
    intro n hit
    obtain ⟨pad,limit⟩ := slots.stack hit
    have := buf.pad
    obtain ⟨rfl,here⟩ := atAddr n hit
    unfold endOf
    exact ⟨here,by decide,fun _ => by omega,by omega,by omega,by omega⟩
  obtain ⟨ws,words,plan⟩ := ctx.plan cur.regs values len slots targets lower
  refine ⟨ws,words,plan.linear,?_⟩
  intro mem i j Q path span ip k
  have room : Region r state (sp-headroom) (startOf caller c.f.abi) (endOf caller c.f.abi) v :=
    ⟨cur.current.ambient,cur.current.code,by omega,Nat.le_trans cur.current.text (by omega),upper⟩
  refine plan.execute path room span ip ?_
  intro b y rip packet stable keep writes _
  exact k b y rip ⟨stable.rsp,keep.callee slots,packet,fun _ => writes.keepBelow,
    start,low,stop,_,layout.spill,by omega,by omega,writes⟩

theorem returnPlan (arch : c.arch = .x86_64) (home : c.h = homes c.f)
    (cur : AtPoint r c pt sp entry map xs state a v)
    (act : Activation r.fp r.x.rsp c.fr sp caller entry v)
    (buf : Buffer r.x.rsp caller c.f.abi)
    (mapped : v.kernel.stack.low * pageBytes ≤ (caller.gpr.get .rsp).toNat)
    (budget : Budget m c.f scope (.ret xs c.f.abi))
    (values : state.values xs = some vals) (len : c.f.abi.rets.length = xs.length)
    (lower : NativeLower.returns c xs c.f.abi = .ok code) :
    ∃ ws, Words state.heap vals ws ∧ ReturnPlan r f c sp caller a v state ws code := by
  have member := cur.current.area.member
  rcases (function r.valid member).1.result with ⟨kind,regs,slots⟩|⟨kind,_,slots⟩|⟨kind,mem,slots,_,pos⟩
  · rw [NativeLower.returns,kind] at lower
    refine ordinaryPlan arch home cur act buf mapped ?_ ?_ values len lower
    · simpa only [resultSize,kind] using slots
    intro n hit
    obtain ⟨_,bad⟩ := regs _ hit
    contradiction
  · rw [NativeLower.returns,kind] at lower
    refine ordinaryPlan arch home cur act buf mapped ?_ ?_ values len lower
    · simpa only [resultSize,kind] using slots
    intro n hit
    have plan := cur.current.area.plan
    rw [(checkFlatX86_iff.mp r.valid).1] at plan
    have bound := (slots.stack hit).2
    have on : c.fr.link = true := by simp [frameLink plan,show 0 < c.f.abi.stackBytes by omega]
    simp only [startOf,kind]
    exact ⟨trivial,act.incoming on (BasePointer.fixed r.valid member cur.saved)⟩
  exact indirectPlan arch home cur act buf budget kind mem slots pos values len lower

end LambekX86Proof.Flat.Stitch.Abi
