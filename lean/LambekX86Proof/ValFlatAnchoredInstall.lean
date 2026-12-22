import LambekX86Proof.ValFlatAnchoredArguments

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


def ResultAddr (c : Ctx) (tail : Bool) (a caller : IntRegs) :=
  if tail then caller.gpr.get .r10 else Mem.plus a .rsp c.fr.result

def ReloadHidden (fp : Footprint) (v : V) (sp : Nat) (c : Ctx) (tail : Bool)
    (caller : IntRegs) (abi : CallABI) :=
  tail = true → abi.returnABI = .sret (.x86Gpr .r10) →
    (sp+c.fr.hidden)%8 = 0 ∧ sp+c.fr.hidden+8 ≤ 2^47 ∧
    Word fp v (sp+c.fr.hidden) (caller.gpr.get .r10)

theorem setupEndLinear (c : Ctx) (tail : Bool) (kind : MCallTarget) (sig : Signature abi) :
    Listing.Linear (resultCode c tail abi.returnABI ++ targetCode c kind) := by
  apply Listing.Linear.append
  · rcases sig.result with ⟨eq,_⟩|⟨eq,_⟩|⟨eq,_⟩ <;> rw [eq] <;> cases tail <;> rfl
  cases kind <;> rfl

theorem installPtr
    (text : RuntimeWP.Code view r.base r.fp v) (ip : a.rip = pc view r.base i)
    (span : AtCode (r.context f mem) i j (resultCode c tail abi.returnABI))
    (sig : Signature abi) (spEq : (a.gpr.get .rsp).toNat = sp)
    (hidden : ReloadHidden r.fp v sp c tail caller abi)
    (k : ∀ b, b.rip = pc view r.base j →
      (∀ g, g ≠ .r10 → b.gpr.get g = a.gpr.get g) →
      (abi.returnABI = .sret (.x86Gpr .r10) → b.gpr.get .r10 = ResultAddr c tail a caller) →
      r.block Q b v) : r.block Q a v := by
  cases h : abi.returnABI with
  | bare | direct =>
    rw [h] at span
    cases span.empty
    exact k _ ip (fun _ _ => rfl) (by intro eq; rw [h] at eq; contradiction)
  | sret g =>
    cases sig.validResult g h
    rw [h] at span
    cases tail with
    | false =>
      refine (LinuxBlock.ofBlock (Mem.leaBase r.ready text ip (b := .rsp) (r := .r10)
        (off := c.fr.result) (Ctrl.window span) (Q := r.block Q)
        (.done (k _ rfl ?_ (fun _ => rfl))))).seq fun _ _ h => h
      exact fun _ ne => (Table.get_set' ..).trans (ite_eq_right ne)
    | true =>
      obtain ⟨pad,high,held⟩ := hidden rfl h
      have eq := (show AtBase .sp a sp from ⟨spEq⟩).plus high
      rw [← eq] at held pad high
      refine (LinuxBlock.ofBlock (Mem.loadWord r.ready text ip (r := .r10) (b := .rsp)
        (off := c.fr.hidden) (y := caller.gpr.get .r10) (Ctrl.window span)
        ⟨by change (Mem.slotAddr a .sp c.fr.hidden).toNat < 2^47; omega,pad⟩ held
        (Q := r.block Q) (.done (k _ rfl ?_ (fun _ => rfl))))).seq fun _ _ h => h
      exact fun _ ne => (Table.get_set' ..).trans (ite_eq_right ne)

structure ReadyArgs (fp : Footprint) (v : V) (core : MSSACore) (kind : MCallTarget) (abi : CallABI)
    (a b : IntRegs) (base : Nat) (vals : List RawVal) (ptr : U64) : Prop where
  rsp : b.gpr.get .rsp = a.gpr.get .rsp
  preserve : PreservesCallee a b
  prepared : Prepared core b kind
  data : ∃ ws, Words core.heap vals ws ∧ Packet fp v b base abi.args ws
  ptrEq : abi.returnABI = .sret (.x86Gpr .r10) → b.gpr.get .r10 = ptr

theorem Arguments.finish (args : Arguments r c kind abi state a v sp n base b y vals)
    (heap : PendingHeapRel r.fp y cursor r.x.rsp state.heap map) (index : BlockIndex state.heap)
    (sig : Signature abi) (ok : callee state.toMSSACore kind = some key)
    (spEq : (a.gpr.get .rsp).toNat = sp)
    (room : (targetRegs kind).isEmpty = false →
      (sp+c.fr.target)%8 = 0 ∧ sp+c.fr.target+8 ≤ 2^47)
    (hidden : ReloadHidden r.fp y sp c tail caller abi)
    (text : RuntimeWP.Code view r.base r.fp y) (ip : b.rip = pc view r.base i)
    (span : AtCode (r.context f mem) i j (resultCode c tail abi.returnABI ++ targetCode c kind))
    (k : ∀ u, u.rip = pc view r.base j →
      ReadyArgs r.fp y state.toMSSACore kind abi a u base vals (ResultAddr c tail a caller) →
      r.block Q u y) : r.block Q b y := by
  obtain ⟨_,first,last⟩ := cut span
  have spB : (b.gpr.get .rsp).toNat = sp := by rw [args.stable.rsp,spEq]
  refine installPtr text ip first sig spB hidden ?_
  intro d rip same ptr
  refine restoreTarget heap index text rip last ok (by rw [same _ (by decide),spB]) room args.held ?_
  intro u endp changed prepared
  have stay (g) (l : g ≠ .r10) (h : g ≠ .r11) : u.gpr.get g = b.gpr.get g :=
    (changed _ h).trans (same _ l)
  refine k _ endp ⟨(stay _ (by decide) (by decide)).trans args.stable.rsp,
    args.kept.trans ?_,prepared,?_,?_⟩
  · intro g cs
    apply stay <;> intro eq <;> subst g <;> simp [CalleeSaved] at cs
  · obtain ⟨ws,words,packet⟩ := args.data
    refine ⟨ws,words,packet.preserve ?_ (fun _ _ _ h => h)⟩
    intro x hit
    have free := (sig.args.reg hit).free.1
    exact stay _ (mt (Alu.reg_inj (y := .r10)).mp free.2.1)
      (mt (Alu.reg_inj (y := .r11)).mp free.2.2)
  intro h
  rw [changed _ (by decide),ptr h]
  simp only [ResultAddr,Mem.plus,show reg .rsp = .rsp from rfl,args.stable.rsp]

end LambekX86Proof.Flat.Stitch.Abi
