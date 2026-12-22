import LambekX86Proof.ValFlatAnchoredInstall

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


def Setup (r : Run view l m) (f : FlatFunc) (state : MSSAState) (a : IntRegs) (v : V)
    (code : NativeLower.Code) (post : Post) :=
  Listing.Linear code ∧ ∀ {mem : f ∈ l.funcs} {i j Q}, Reached view l m r.base state →
    AtCode (r.context f mem) i j code → a.rip = pc view r.base i →
    (∀ b y, b.rip = pc view r.base j → post b y → r.block Q b y) → r.block Q a v

abbrev StageFor (m : MSSAProg) (c : Ctx) :=
  Spill.Stage c.f c.fr (requirements m c.f)

def ceiling (c : Ctx) (start : Nat) := min start c.fr.hidden

theorem setup {P : Post} (old : AtPoint r c pt sp entry map (targetRegs kind ++ xs) state a v)
    (arch : c.arch = .x86_64) (home : c.h = homes c.f)
    (layout : StageFor m c start low stop limit)
    (sig : Signature abi) (ok : callee state.toMSSACore kind = some key)
    (ind : targetRegs kind ≠ [] → (requirements m c.f).indirect = true)
    (values : state.values xs = some vals) (len : abi.args.length = xs.length)
    (sep : sp+stop ≤ base ∨ base+abi.stackBytes ≤ sp+low)
    (avoid : base+abi.stackBytes ≤ sp+c.fr.target ∨ sp+start ≤ base)
    (room : Region r state (sp-headroom) base (base+abi.stackBytes) v)
    (targets : Destinations r (if tail then .incoming else .sp) a v base (base+abi.stackBytes)
      base abi.args)
    (lower : setupCall c kind xs abi tail = .ok code)
    (post : ∀ {y z}, Stores r.fp r.x.frames r.x.rsp (sp-headroom) sp (sp+ceiling c start) v z →
        Stores r.fp r.x.frames r.x.rsp (sp-headroom) base (base+abi.stackBytes) z y →
        PendingHeapRel r.fp y (sp-headroom) r.x.rsp state.heap map ∧
        RuntimeWP.Code view r.base r.fp y ∧ ReloadHidden r.fp y sp c tail caller abi ∧
        ∀ b, ReadyArgs r.fp y state.toMSSACore kind abi a b base vals (ResultAddr c tail a caller) →
          P b y) :
    Setup r f state a v code P := by
  obtain ⟨pre,mid,save,send,rfl⟩ := setup_parts arch sig.validResult lower
  rw [List.append_assoc (pre ++ mid)]
  have cur := old.current
  have area := cur.area
  have cfg := Copy.setup r.valid area.member home
  have high := Nat.le_trans area.hi area.topLow
  have ctx : Sending r f c state.toMSSACore a v base (base+abi.stackBytes) sp :=
    ⟨r.valid,area.member,cfg,arch,Statics.symbols (r := r) cur.image,old.rsp,cur.aligned,
      high,start,low,stop,layout.spill,sep⟩
  have capRoom (used : (targetRegs kind).isEmpty = false) :
      c.fr.target % 8 = 0 ∧ c.fr.target+8 ≤ ceiling c start := by
    have need := ind (by intro eq; rw [eq] at used; contradiction)
    obtain ⟨pad,_,bound⟩ := layout.front.target need
    exact ⟨pad,Nat.le_min.mpr ⟨bound,layout.front.prior need⟩⟩
  have front : ceiling c start ≤ start := Nat.min_le_left ..
  have cap := capturePlan ctx (fun _ h => old.regs _ (List.mem_append_left _ h)) capRoom save
  have bound := layout.spill.saves.bank.le
  have finish := layout.spill.saves.hi
  have targetSep (used : (targetRegs kind).isEmpty = false) :
      sp+c.fr.target+8 ≤ base ∨ base+abi.stackBytes ≤ sp+c.fr.target := by
    have := (capRoom used).2
    omega
  have which : (if tail then Base.incoming else .sp) = .sp ∨
      (if tail then Base.incoming else .sp) = .incoming := by cases tail <;> simp
  obtain ⟨linear,execute⟩ := argumentPlan ctx cap layout.spill front targetSep
    (fun _ h => old.regs _ (List.mem_append_right _ h)) values len sig.args which targets send
  refine ⟨linear.append (setupEndLinear c tail kind sig),?_⟩
  intro mem i j Q path span ip k
  obtain ⟨_,first,last⟩ := cut span
  have hi := area.hi
  have region : Region r state (sp-headroom) sp (sp+ceiling c start) v :=
    ⟨cur.ambient,cur.code,area.lo,Nat.le_trans cur.text area.lo,by omega⟩
  refine execute path region room first ip ?_
  intro b y rip args
  obtain ⟨_,capture,writes⟩ := args.writes
  obtain ⟨heap,text,hidden,done⟩ := post capture writes
  refine args.finish heap area.index sig ok old.rsp ?_ hidden text rip last
    (fun u ip ready => k u y ip (done u ready))
  intro used
  obtain ⟨pad,top⟩ := capRoom used
  have := cur.aligned
  exact ⟨by omega,by omega⟩

end LambekX86Proof.Flat.Stitch.Abi
