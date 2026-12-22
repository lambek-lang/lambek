import LambekX86Proof.ValFlatAnchoredSubmit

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

def startOf (caller : IntRegs) (abi : CallABI) :=
  match abi.returnABI with
  | .sret _ => (caller.gpr.get .r10).toNat
  | _ => (caller.gpr.get .rsp).toNat+8

def resultSize (abi : CallABI) :=
  match abi.returnABI with
  | .sret _ => abi.sretBytes
  | .bare => abi.stackBytes
  | .direct => 0

def endOf (caller : IntRegs) (abi : CallABI) := startOf caller abi + resultSize abi

structure Buffer (top : Nat) (caller : IntRegs) (abi : CallABI) : Prop where
  lower : (caller.gpr.get .rsp).toNat+8 ≤ startOf caller abi
  pad : startOf caller abi % 8 = 0
  upper : endOf caller abi ≤ top

structure SentBack (r : Run view l m) (c : Ctx) (sp : Nat) (caller a b : IntRegs)
    (v y : V) (ws : List U64) : Prop where
  stack : b.gpr.get .rsp = a.gpr.get .rsp
  preserve : PreservesCallee a b
  packet : Packet r.fp y b (startOf caller c.f.abi) c.f.abi.rets ws
  link : Interval r.fp v y (sp+c.fr.spec.bytes) (startOf caller c.f.abi)
  writes : ∃ start low stop lo, Spill.Bounds c.f c.fr start low stop ∧ sp+stop ≤ lo ∧
    v.kernel.stack.low * pageBytes ≤ lo ∧
    Stores r.fp r.x.frames r.x.rsp (sp-headroom) lo (endOf caller c.f.abi) v y

def ReturnPlan (r : Run view l m) (f : FlatFunc) (c : Ctx) (sp : Nat) (caller a : IntRegs)
    (v : V) (state : MSSAState) (ws : List U64) (code : NativeLower.Code) : Prop :=
  Listing.Linear code ∧ ∀ {mem : f ∈ l.funcs} {i j Q}, Reached view l m r.base state →
    AtCode (r.context f mem) i j code → a.rip = pc view r.base i →
    (∀ b y, b.rip = pc view r.base j → SentBack r c sp caller a b v y ws → r.block Q b y) →
    r.block Q a v

theorem indirectPlan (arch : c.arch = .x86_64) (home : c.h = homes c.f)
    (cur : AtPoint r c pt sp entry map xs state a v)
    (act : Activation r.fp r.x.rsp c.fr sp caller entry v)
    (buf : Buffer r.x.rsp caller c.f.abi)
    (budget : Budget m c.f scope (.ret xs c.f.abi))
    (kind : c.f.abi.returnABI = .sret (.x86Gpr .r10)) (memory : Memory c.f.abi.rets)
    (slots : Slots c.f.abi.sretBytes c.f.abi.rets) (positive : 0 < c.f.abi.sretBytes)
    (values : state.values xs = some vals) (len : c.f.abi.rets.length = xs.length)
    (lower : NativeLower.returns c xs c.f.abi = .ok code) :
    ∃ ws, Words state.heap vals ws ∧ ReturnPlan r f c sp caller a v state ws code := by
  let ptr := caller.gpr.get .r10
  have above := buf.lower
  have pad := buf.pad
  have upper := buf.upper
  simp only [endOf,startOf,resultSize,kind] at above pad upper
  have area := cur.current.area
  have member := area.member
  have cfg := Copy.setup r.valid member home
  have high := Nat.le_trans area.hi area.topLow
  have spEq := cur.rsp
  have aligned := cur.current.aligned
  have frame := act.geom.hi
  obtain ⟨start,low,stop,limit,layout⟩ := Spill.stage r.valid member area.plan
  obtain ⟨align,bound⟩ := layout.spill.saves.hidden positive
  have ordered := layout.spill.saves.bank.le
  have bank := layout.spill.bank.le
  have fin := layout.spill.hi
  have saved : Word r.fp v (sp+c.fr.hidden) ptr := by
    unfold ptr
    rw [← act.hidden]
    exact cur.hidden kind
  have mapped := hiddenMapped cur.current.ambient.reservation cur.current.guard
    (by omega : sp-headroom ≤ sp+c.fr.hidden) saved
  have ctx : Sending r f c state.toMSSACore (a.set .r10 ptr) v (sp+stop)
      (ptr.toNat+c.f.abi.sretBytes) sp :=
    ⟨r.valid,member,cfg,arch,Statics.symbols (r := r) cur.current.image,spEq,aligned,high,
      start,low,stop,layout.spill,.inl (Nat.le_refl _)⟩
  obtain ⟨out,run,rfl⟩ := fields kind lower
  obtain ⟨ws,body,words,plan,eq⟩ := ctx.fields (ten ptr r.valid member cur.regs)
    values len slots memory (staging r.valid member cfg budget kind) run
  have bufArea : ResultArea r f c (a.set .r10 ptr) v (sp+stop) (sp+c.fr.spec.bytes)
      ptr.toNat (ptr.toNat+c.f.abi.sretBytes) := by
    change _ ≤ ptr.toNat at above
    refine ⟨rfl,pad,by omega,by omega,by omega,upper,?_,?_⟩
    · exact .read (addr := .sp) (base := sp) (n := c.fr.hidden)
        (.inl rfl) ⟨spEq⟩ (by omega) (by omega) (.inl (by omega)) saved
    intro eight
    change sp+stop ≤ (a.gpr.get .rsp).toNat + c.fr.stage ∧ _
    have := layout.separate
    have := layout.full.hi
    have := layout.aligned
    have := layout.room (by omega)
    dsimp only [IntRegs.set]
    rw [show (a.gpr.set .r10 ptr).get .rsp = a.gpr.get .rsp from rfl]
    omega
  rw [eq]
  change ∃ ws, _ ∧ ReturnPlan _ _ _ _ _ _ _ _ ws (indirect c ++ body)
  refine ⟨ws,words,plan.linear,?_⟩
  intro mem i j Q path span ip k
  have room : Region r state (sp-headroom) (sp+stop) (ptr.toNat+c.f.abi.sretBytes) v :=
    ⟨cur.current.ambient,cur.current.code,by omega,Nat.le_trans cur.current.text (by omega),upper⟩
  refine plan.run bufArea path room slots (Nat.le_refl _) span ip ?_
  intro b y rip keep rsp packet writes link
  refine k b y rip ⟨rsp,keep,?_,?_,start,low,stop,sp+stop,layout.spill,Nat.le_refl _,by omega,?_⟩
  · simpa only [startOf,kind] using packet
  · simp only [startOf,kind]; exact link
  simpa only [endOf,startOf,resultSize,kind] using writes

end LambekX86Proof.Flat.Stitch.Abi
