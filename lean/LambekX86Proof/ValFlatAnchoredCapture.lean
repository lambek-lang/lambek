import LambekX86Proof.ValFlatAnchoredRunning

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


def Fetch (r : Run view l m) (f : FlatFunc) (a : IntRegs) (v : V)
    (w : U64) (code : NativeLower.Code) :=
  Listing.Linear code ∧ ∀ {mem : f ∈ l.funcs} {i j Q}, RuntimeWP.Code view r.base r.fp v →
    AtCode (r.context f mem) i j code → a.rip = pc view r.base i →
    (∀ flags, r.block Q {a.set .r11 w with rip := pc view r.base j,flags} v) → r.block Q a v

theorem Source.fetch (source : Source r f c a v lo hi x w)
    (run : reloadCode c x (.x86Gpr .r11) = .ok code) : Fetch r f a v w code := by
  cases source with
  | reg get _ read =>
    unfold regAt at get
    split at get <;> try contradiction
    rename_i slot
    cases get
    rw [reloadCode,slot] at run
    subst w
    refine ⟨Listing.Linear.mov run,?_⟩
    intro mem i j Q text span ip k
    exact (LinuxBlock.ofBlock (Mem.mov r.ready text ip run (Ctrl.window span)
      (Q := r.block Q) (.done (k _)))).seq fun _ _ h => h
  | load _ _ reload _ =>
    have src := reload _ _ run
    exact ⟨src.linear,fun text span ip k =>
      src.load (cursor := 0) (.refl _) .refl text span ip k⟩

def Stashed (fp : Footprint) (v : V) (core : MSSACore) (pos : Nat) (kind : MCallTarget) :=
  ∀ x ∈ targetRegs kind, ∃ word, core.word x = some word ∧ Word fp v pos word.toBitVec

def CapturePlan (r : Run view l m) (f : FlatFunc) (c : Ctx) (kind : MCallTarget)
    (state : MSSAState) (a : IntRegs) (v : V) (sp start : Nat) (code : NativeLower.Code) :=
  Listing.Linear code ∧ ∀ {mem : f ∈ l.funcs} {i j Q}, Reached view l m r.base state →
    Region r state (sp-headroom) sp (sp+start) v →
    AtCode (r.context f mem) i j code → a.rip = pc view r.base i →
    (∀ b y, b.rip = pc view r.base j → Still a b →
      Stores r.fp r.x.frames r.x.rsp (sp-headroom) sp (sp+start) v y →
      Stashed r.fp y state.toMSSACore (sp+c.fr.target) kind → r.block Q b y) → r.block Q a v

theorem capturePlan (ctx : Sending r f c state.toMSSACore a v lo hi sp)
    (regs : RegsRel r.fp v a state.toMSSACore c.f c.fr sp (targetRegs kind))
    (room : (targetRegs kind).isEmpty = false → c.fr.target % 8 = 0 ∧ c.fr.target+8 ≤ start)
    (run : capture c kind = .ok code) : CapturePlan r f c kind state a v sp start code := by
  unfold capture at run
  cases eq : targetRegs kind with
  | nil =>
    rw [eq] at run
    cases run
    refine ⟨rfl,?_⟩
    intro mem i j Q _ _ span ip k
    cases span.empty
    exact k _ _ ip (fun _ _ => rfl) .refl (by simp [Stashed,eq])
  | cons x rest =>
    have nil : rest = [] := by cases kind <;> simp [targetRegs] at eq <;> exact eq.2
    subst rest
    obtain ⟨pad,limit⟩ := room (by rw [eq]; rfl)
    rw [eq] at run regs
    obtain ⟨val,w,loc,get,rel,home,atLoc⟩ := regs x (.head _)
    obtain ⟨num,word,rfl⟩ := Option.map_eq_some_iff.mp rel
    obtain ⟨left,right,save,empty,rfl⟩ := Mem.concatCons run
    cases empty
    obtain ⟨load,reload,last⟩ := Mem.bindOk save
    cases Except.ok.inj last
    rw [List.reverse_nil,List.flatten_nil,List.append_nil]
    have fetch := (ctx.source home atLoc).fetch reload
    refine ⟨fetch.1.append (by rfl),?_⟩
    intro mem i j Q path region span ip k
    obtain ⟨idx,before,after⟩ := cut span
    refine fetch.2 region.code before ip ?_
    intro flags
    have := ctx.pad
    let b := {a.set .r11 num.toBitVec with rip := pc view r.base idx,flags}
    have base : AtBase .sp b sp := ⟨ctx.rsp⟩
    refine store (src := .r11) (n := c.fr.target) path region base (fun h => (h rfl).elim)
      (by omega) (by omega) (by omega) after rfl ?_
    intro y write addr
    refine k _ _ rfl (fun g ne => (Table.get_set' ..).trans (ite_eq_right ne))
      (.cons (by omega) (by omega) write .refl) ?_
    intro u hit
    rw [eq] at hit
    cases List.mem_singleton.mp hit
    exact ⟨num,by rw [MSSACore.word,get]; exact word,by rw [← addr]; exact write.held⟩

end LambekX86Proof.Flat.Stitch.Abi
