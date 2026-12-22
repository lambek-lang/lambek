import LambekX86Proof.ValFlatAnchoredSent
import LambekX86Proof.ValFlatAnchoredAllowance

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

abbrev Sret := Base.ptr (.x86Gpr .r10)
abbrev SretBatch := Array NativeLower.Code × List CallSlot

def field (c : Ctx) (x : Nat) (batch : SretBatch) : NativeLower.Result (ForInStep SretBatch) := do
  let code := batch.1
  let rest := batch.2
  match Std.Stream.next? rest with
  | none => pure (.done (code,rest))
  | some (s,tail) => do
    let .mem n cl := s | throw "invalid sret slot"
    if let some (.remat _) := c.h[x]?.join then
      let code := code.push (← toMem c x .sp c.fr.stage cl)
      return .yield (code.push (slot false (.x86Gpr .r10) c.fr.hidden ++
        (← copyValue c .sp c.fr.stage Sret n cl)),tail)
    else return .yield (code.push (← toMem c x Sret n cl),tail)

def indirect (c : Ctx) := Mem.readSlot .r10 .sp c.fr.hidden

theorem fields (kind : abi.returnABI = .sret (.x86Gpr .r10))
    (ok : NativeLower.returns c xs abi = .ok code) :
    ∃ b : SretBatch, forIn xs (#[indirect c],abi.rets) (field c) = .ok b ∧
      code = b.1.toList.flatten := by
  rw [NativeLower.returns,kind] at ok
  obtain ⟨b,run,last⟩ := Mem.bindOk ok
  cases last
  exact ⟨_,run,rfl⟩

theorem Sending.toMemory (ctx : Sending r f c core a v lo hi sp)
    (hw : (homes c.f)[x]?.join = some loc) (read : HomeRel r.fp v a core c.fr sp w loc)
    (lower : NativeLower.toMem c x addr n .gpr = .ok code) :
    ∃ src pre, Supply r f a v lo hi w src pre ∧ code = pre ++ Mem.writeSlot src addr n := by
  cases ctx.source hw read with
  | reg get safe reg =>
    rw [NativeLower.toMem,get,ctx.arch] at lower
    cases lower
    exact ⟨_,_,.register safe reg,rfl⟩
  | load get direct reload store =>
    obtain ⟨_,ld,rfl⟩ := store _ _ _ lower
    exact ⟨_,_,.load (reload _ _ ld),rfl⟩

def Staged {m : MSSAProg} (c : Ctx) (xs : List Nat) :=
  ∀ x ∈ xs, ∀ q, c.h[x]?.join = some (.remat q) →
    8 ≤ (requirements m c.f).stage

theorem staging {scope : NativeLower.Scope} (ok : checkFlatX86 view m = true) (member : c.f ∈ m.funcs)
    (cfg : Copy.Setup c) (budget : Budget m c.f scope (.ret xs abi))
    (kind : abi.returnABI = .sret (.x86Gpr .r10)) : Staged (m := m) c xs := by
  obtain ⟨env,a,ports,fit⟩ := budget
  have room := fit.stage
  rw [needsIn,Needs.ret,kind,← cfg.home] at room
  intro x mem q atHome
  apply Nat.le_trans _ room
  generalize a.stage = size
  have grow (ys : List Nat) (size : Nat) :
      size ≤ ys.foldl (fun n (x : Nat) => match c.h[x]?.join with
        | some (.remat _) => max n ((cls c.f.classes x).abiBytes .w64)
        | _ => n) size := by
    induction ys generalizing size with
    | nil => exact Nat.le_refl _
    | cons hd tl ih =>
      rw [List.foldl_cons]
      apply Nat.le_trans _ (ih _)
      split <;> first | exact Nat.le_max_left .. | exact Nat.le_refl _
  clear fit room
  induction mem generalizing size with
  | head =>
    rw [List.foldl_cons,atHome,scalarClass ok member]
    exact Nat.le_trans (Nat.le_max_right ..) (grow ..)
  | tail _ _ ih => rw [List.foldl_cons]; exact ih _

end LambekX86Proof.Flat.Stitch.Abi
