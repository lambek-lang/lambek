import LambekX86Proof.ValFlatAnchoredTarget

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
variable {ts : List CallSlot} {initial : RegEnv} {ptr : U64}
variable {caller entry : IntRegs} {map : HeapMap} {ret len : Nat}
  {scope : NativeLower.Scope} {pt : Point} {fr : NativeLower.Frame}
  {kind : MCallTarget} {tail : Bool} {target : U64} {key : Nat} {num : UInt64}


theorem Still.regs (keep : Still a b) (ok : checkFlatX86 view m = true)
    (member : fn ∈ m.funcs)
    (regs : RegsRel fp v a core fn fr sp xs)
    (bounds : Spill.Bounds fn fr start low stop)
    (above : Above fp v y (sp+low)) :
    RegsRel fp y b core fn fr sp xs := by
  intro x hit
  obtain ⟨val,w,loc,get,rel,home,atLoc⟩ := regs x hit
  refine ⟨_,_,_,get,rel,home,?_⟩
  cases loc with
  | reg g =>
    obtain ⟨g,rfl,good,_⟩ := Hint.located (g := g) (x := x)
      ok member (by simp [regAt,home])
    exact (keep (reg g) (mt (Alu.reg_inj (y := .r11)).mp good.2.2)).trans atLoc
  | spill k cl =>
    cases cl <;> try contradiction
    obtain ⟨off,h,read⟩ := atLoc
    exact ⟨_,h,above (Nat.add_le_add_left (bounds.bank.word _ _ h).1 _) read⟩
  | remat => exact atLoc

theorem Destinations.after (targets : Destinations r addr a v lo hi base ss)
    (which : addr = .sp ∨ addr = .incoming) (same : Stable a b)
    (earlier : y.kernel.stack.low * pageBytes ≤ v.kernel.stack.low * pageBytes) :
    Destinations r addr b y lo hi base ss := by
  constructor
  intro n hit
  obtain ⟨here,safe,known,left,right,pad⟩ := targets.words n hit
  exact ⟨here.preserve (same.baseReg which),safe,
    fun h => Nat.le_trans earlier (known h),left,right,pad⟩

theorem Sending.after (ctx : Sending r f c core a v lo hi sp) (same : Stable a b) :
    Sending r f c core b y lo hi sp :=
  ⟨ctx.ok,ctx.member,ctx.cfg,ctx.arch,ctx.syms,by rw [same.rsp,ctx.rsp],ctx.pad,ctx.high,ctx.spill⟩

theorem Stashed.after (old : Stashed fp v core n kind)
    (writes : Stores fp first top cursor lo hi v y)
    (sep : (targetRegs kind).isEmpty = false → n+8 ≤ lo ∨ hi ≤ n) :
    Stashed fp y core n kind := by
  intro x hit
  obtain ⟨u,read,held⟩ := old x hit
  refine ⟨u,read,?_⟩
  rcases sep (by cases h : targetRegs kind <;> first | rfl | rw [h] at hit; contradiction) with l|u
  · exact writes.keepBelow (by rw [toBytes8]; exact l) held
  exact writes.above u held

structure Arguments (r : Run view l m) (c : Ctx) (kind : MCallTarget) (abi : CallABI)
    (state : MSSAState) (a : IntRegs) (v : V) (sp start base : Nat)
    (b : IntRegs) (y : V) (vals : List RawVal) : Prop where
  stable : Stable a b
  kept : PreservesCallee a b
  held : Stashed r.fp y state.toMSSACore (sp+c.fr.target) kind
  data : ∃ ws, Words state.heap vals ws ∧ Packet r.fp y b base abi.args ws
  writes : ∃ z, Stores r.fp r.x.frames r.x.rsp (sp-headroom) sp (sp+start) v z ∧
    Stores r.fp r.x.frames r.x.rsp (sp-headroom) base (base+abi.stackBytes) z y

theorem argumentPlan (ctx : Sending r f c state.toMSSACore a v base (base+abi.stackBytes) sp)
    (cap : CapturePlan r f c kind state a v sp n pre)
    (bounds : Spill.Bounds c.f c.fr start low stop) (front : n ≤ start)
    (sep : (targetRegs kind).isEmpty = false →
      sp+c.fr.target+8 ≤ base ∨ base+abi.stackBytes ≤ sp+c.fr.target)
    (regs : RegsRel r.fp v a state.toMSSACore c.f c.fr sp xs)
    (values : state.values xs = some vals) (len : abi.args.length = xs.length)
    (slots : Slots abi.stackBytes abi.args) (which : addr = .sp ∨ addr = .incoming)
    (targets : Destinations r addr a v base (base+abi.stackBytes) base abi.args)
    (lower : sendValues c xs abi.args addr false = .ok code) :
    Listing.Linear (pre ++ code) ∧ ∀ {mem : f ∈ l.funcs} {i j Q}, Reached view l m r.base state →
      Region r state (sp-headroom) sp (sp+n) v →
      Region r state (sp-headroom) base (base+abi.stackBytes) v →
      AtCode (r.context f mem) i j (pre ++ code) → a.rip = pc view r.base i →
      (∀ b y, b.rip = pc view r.base j → Arguments r c kind abi state a v sp n base b y vals →
        r.block Q b y) → r.block Q a v := by
  constructor
  · obtain ⟨_,_,plan⟩ := ctx.plan regs values len slots targets lower
    exact cap.1.append plan.linear
  intro mem i j Q path region args span ip k
  obtain ⟨_,left,right⟩ := cut span
  refine cap.2 path region left ip ?_
  intro b z rip same writes held
  have above : Above r.fp v z (sp+low) :=
    fun lo => writes.above (by have := bounds.saves.bank.le; omega)
  have read := same.regs r.valid ctx.member regs bounds above
  obtain ⟨ws,words,plan⟩ := (ctx.after same.stable).plan read values len slots
    (targets.after which same.stable (mapped writes)) lower
  have after := region.advance writes
  refine plan.execute path {args with ambient := after.ambient,code := after.code} right rip ?_
  intro u y ip packet stable out put _
  exact k u y ip ⟨same.stable.trans stable,same.callee.trans (out.callee slots),
    held.after put sep,⟨ws,words,packet⟩,z,writes,put⟩

end LambekX86Proof.Flat.Stitch.Abi
