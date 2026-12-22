import LambekX86Proof.ValFlatAnchoredCapture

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


theorem closureRead {ptr result : UInt64}
    (heap : PendingHeapRel r.fp v cursor r.x.rsp core.heap map) (index : BlockIndex core.heap)
    (text : RuntimeWP.Code view r.base r.fp v) (ip : a.rip = pc view r.base i)
    (span : AtCode (r.context f mem) i j [.x (.loadMem .u64 .r11 .r11 0)])
    (addr : a.gpr.get .r11 = ptr.toBitVec) (load : core.load .u64 ptr = some result)
    (k : r.block Q {a.set .r11 result.toBitVec with rip := pc view r.base j} v) :
    r.block Q a v := by
  obtain ⟨len,ins,rfl⟩ := Mem.plainOp (write := false) (r := .r11) (b := .r11)
    (off := 0) (w := .u64) (Ctrl.window span)
  obtain ⟨held,word⟩ := heap.loadBytes index.indexed load
  have eq : Mem.addr a .r11 none (Bits.ofInt 64 0) = ptr.toBitVec := by
    rw [Mem.baseEq]; exact (BitVec.add_zero _).trans addr
  exact (LinuxBlock.ofBlock (Mem.readAny r.ready text ip ins eq (index.loadLow load)
    (y := result.toBitVec) held word (Q := r.block Q) (.done k))).seq fun _ _ h => h

theorem Still.set (a : IntRegs) (w : U64) : Still a (a.set .r11 w) :=
  fun _ ne => (Table.get_set' ..).trans (ite_eq_right ne)

theorem restoreTarget
    (heap : PendingHeapRel r.fp v cursor r.x.rsp core.heap map) (index : BlockIndex core.heap)
    (text : RuntimeWP.Code view r.base r.fp v) (ip : a.rip = pc view r.base i)
    (span : AtCode (r.context f mem) i j (targetCode c kind))
    (ok : callee core kind = some key) (spEq : (a.gpr.get .rsp).toNat = sp)
    (room : (targetRegs kind).isEmpty = false →
      (sp+c.fr.target)%8 = 0 ∧ sp+c.fr.target+8 ≤ 2^47)
    (saved : Stashed r.fp v core (sp+c.fr.target) kind)
    (k : ∀ b, b.rip = pc view r.base j → Still a b → Prepared core b kind →
      r.block Q b v) : r.block Q a v := by
  have restore {x} (hit : x ∈ targetRegs kind)
      (used : (targetRegs kind).isEmpty = false) {endp}
      (front : AtCode (r.context f mem) i endp (NativeLower.slot false (.x86Gpr .r11) c.fr.target))
      (post : ∀ num, core.word x = some num →
        r.block Q {a.set .r11 num.toBitVec with rip := pc view r.base endp} v) :
      r.block Q a v := by
    obtain ⟨num,word,held⟩ := saved x hit
    obtain ⟨pad,high⟩ := room used
    have eq := (show AtBase .sp a sp from ⟨spEq⟩).plus high
    rw [← eq] at held pad high
    exact (LinuxBlock.ofBlock (Mem.loadWord r.ready text ip (r := .r11) (b := .rsp)
      (off := c.fr.target) (y := num.toBitVec) (Ctrl.window front)
      ⟨by change (Mem.slotAddr a .sp c.fr.target).toNat < 2^47; omega,pad⟩ held
      (Q := r.block Q) (.done (post _ word)))).seq fun _ _ h => h
  cases kind with
  | extern => contradiction
  | direct =>
    change AtCode _ _ _ [] at span
    cases span.empty
    exact k _ ip (fun _ _ => rfl) trivial
  | indirect x =>
    refine restore (x := x) (.head _) rfl span ?_
    intro num word
    refine k _ rfl (Still.set a _) ?_
    intro n val
    cases Option.some.inj (word.symm.trans val)
    rfl
  | closure x =>
    obtain ⟨mid,left,right⟩ := cut span
    refine restore (x := x) (.head _) rfl left ?_
    intro num word
    simp only [callee,bind,Option.bind_eq_some_iff] at ok
    obtain ⟨_,get,_,load,_⟩ := ok
    cases Option.some.inj (word.symm.trans get)
    refine closureRead heap index text rfl right rfl load ?_
    refine k _ rfl ((Still.set a _).trans (Still.set _ _)) ?_
    intro p w' get read
    cases Option.some.inj (word.symm.trans get)
    cases Option.some.inj (load.symm.trans read)
    rfl

end LambekX86Proof.Flat.Stitch.Abi
