import LambekX86Proof.ValFlatTransferLower
import LambekX86Proof.ValFlatTemplatesAluMove

/-! The zero-length branch is sound at the cursor obtained by composing
startup with the real prologue. No additional validator test is needed. -/
namespace LambekX86Proof.Flat.Stitch.EmptyEntry
open LambekBackend RegAlloc
open _root_.X86 _root_.X86.User _root_.X86.User.Linux RuntimeWP Alu Ctrl Run

variable {view : ElfView} {l : FlatLayout} {r : Run view l prog}
  {t : MSSAState} {a : IntRegs} {v : V} {f : FlatFunc} {mem : f ∈ l.funcs}
  {active : MSSAState → Post} {i j : Nat}

private theorem literalReturn {word : UInt64} {x : MVReg} {xs abi}
    (path : Reached view l prog r.base t) (live : t.status = .running)
    (expr : t.expr = .step (.movImm word x) (.ret (x :: xs) abi))
    (root : t.callStack = []) (trace : TraceRel v t.ioLog)
    (span : AtCode (r.context f mem) i j
      (NativeLower.literal (.x86Gpr .rax) word.toNat ++ NativeLower.retCode .x86_64))
    (code : Code view r.base r.fp v) (ip : a.rip = pc view r.base i)
    (up : a.gpr.get .rsp + 8#64 = stackAt r.x.rsp 0)
    (slot : ReturnSlot r.fp v (a.gpr.get .rsp) (pc view r.base 63)) :
    r.Fragment active t a v := by
  let next := after t (t.put x (.word word)) (.ret (x :: xs) abi) []
  have step : Edge prog next t := Edge.instr live expr rfl (fun h => h.elim)
  have read : next.word x = some word := by
    change ((t.regs.insert x (.word word)).find? x >>= mssaBits t.heap) = some word
    rw [LambekSpec.SortedMap.find?_insert_same]
    rfl
  obtain ⟨mid,mov,last⟩ := cut span
  obtain ⟨regs,rip,flags⟩ := a
  dsimp only at ip
  subst rip
  have work := Effect.literal regs .rax word.toNat
  rw [show BitVec.ofNat 64 word.toNat = word.toBitVec from
    (BitVec.ofNat_toNat 64 word.toBitVec).trans (BitVec.setWidth_eq _)] at work
  refine Fragment.prepend (.single step) (Fragment.seq
    (P := r.Fragment active next) (.ofBlock ?_) (fun _ _ h => h))
  refine work flags mov code (fun _ _ => .done ?_)
  exact Fragment.root (path.step step) live (x := x) (xs := xs) (ports := abi) rfl root
    (by simpa only [next,after,List.append_nil] using trace) read (Table.get_set_self ..)
    last code rfl rfl up slot


theorem fallthrough (path : Reached view l prog r.base t)
    (start : r.AnchoredFirst t a v) : r.Fragment active t a v := by
  obtain ⟨g,f,mem,b,y,main,_,entryABI,trace,entry,here,i,prologue,ip⟩ := start
  have same : fn = g := Option.some.inj (show some fn = some g from main.found)
  subst g
  have native := shape r.layout mem
  have leaf : linked f.native = false := by rw [native]; rfl
  have sp : a.gpr.get .rsp = stackAt r.x.rsp 8 := by
    rw [here.1]
    simp only [entered,show (entryFrame (r.context f mem).fn.native).link = false from leaf,
      Bool.false_eq_true,↓reduceIte]
    exact entry.2.1
  have slot := here.2.2.2.2.2.2.1
  rw [← sp] at slot
  have off : NativeLower.prologue .x86_64 (entryFrame (r.context f mem).fn.native) = [] := by
    simp only [NativeLower.prologue,entryFrame,
      show linked (r.context f mem).fn.native = false from leaf,Bool.not_false,↓reduceIte]
  rw [off] at prologue
  have origin : i = f.start := Span.empty prologue
  subst i
  obtain ⟨j,span⟩ := code r mem native
  have stack := here.2.2.2.1
  refine Fragment.branch path main.running (q := .always)
    (arms := [.step (.movImm 252 0) (.ret [0] abi)]) main.expr ?_
  intro n e eval chosen reach
  cases Option.some.inj (show some 0 = some n from eval)
  cases Option.some.inj (show some (.step (.movImm 252 0) (.ret [0] abi)) = some e from chosen)
  exact .done (literalReturn (f := f) (mem := mem) (i := f.start) (j := j) reach main.running
    (x := 0) (xs := []) (abi := abi) (word := 252) rfl main.root trace
    span stack.code ip (by rw [sp]; exact stack.up 0 (by decide)) slot)

/-- The concrete accepted program satisfies FlatSim despite the extra
states quantified over by the earlier entry rule. -/
theorem sound (ok : checkFlatX86 view prog = true) : FlatSim view prog := by
  refine checkFlatX86_sound_of_anchored ok fun _ _ _ =>
    ⟨fun _ _ _ => False,fun _ _ _ path h => fallthrough path h,fun _ _ _ _ h => h.elim⟩

end LambekX86Proof.Flat.Stitch.EmptyEntry
