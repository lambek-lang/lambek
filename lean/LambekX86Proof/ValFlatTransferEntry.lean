import LambekX86Proof.ValFlatPreserveFirst
import LambekX86Proof.ValFlatTransferExample
import LambekX86Proof.ValFlatTransferFetch

/-! Regression for the quantifier over physical states in Transfers.entry.
An empty slice gives no information about the cursor. -/
namespace LambekX86Proof.Flat.Stitch.EmptyEntry
open LambekBackend
open _root_.X86 _root_.X86.User _root_.X86.User.Linux RuntimeWP Ctrl

variable {view : ElfView} {l : FlatLayout} {m : MSSAProg} {r : Run view l m}

private theorem emptyBody {f : FlatFunc} {mem : f ∈ l.funcs} {tail : List NativeBlock}
    (empty : f.native.blocks = ⟨0,[]⟩ :: tail)
    {a : IntRegs} {v : V}
    (entry : MainEntry view l r.base r.x.frames r.x.rsp r.launch r.fp a v)
    (guarded : StackGuard v) (off : Nat) :
    Body (r.context f mem) r.x.frames r.x.rsp a v {a with rip := pc view r.base off} v := by
  have offLink : (entryFrame (r.context f mem).fn.native).link = false := by
    change linked f.native = false
    rw [linked,empty]; rfl
  refine ⟨?_,?_,fun on => (Bool.noConfusion (offLink.symm.trans on)),entry.2.2.2.1,
    guarded,entry.2.2.1,entry.2.2.2.2,⟨0,[]⟩,tail,[],off,off,empty,rfl,?_,rfl,?_⟩
  · simp only [entered,offLink,Bool.false_eq_true,↓reduceIte]
  · simp only [pushed,offLink,Bool.false_eq_true,↓reduceIte]
  · simp only [NativeLower.prologue,offLink,Bool.not_false,↓reduceIte,List.nil_append]
  · exact ⟨[],rfl,by intro pre n op post impossible; simp at impossible,rfl⟩

private theorem start (r : Run view l m)
    (room : r.s.kernel.stack.low * pageBytes + 16 ≤ r.x.rsp) :
    ∃ a v, MainEntry view l r.base r.x.frames r.x.rsp r.launch r.fp a v ∧
      StackGuard v ∧ v.kernel.Plain 0 := by
  let sp := stackAt r.x.rsp 8
  let dst := pc view r.base 63
  let a := {(intRegs r.x.regs).set .rsp sp with rip := pc view r.base l.mainOff}
  let v := storeAt r.s.machine.view sp dst
  have loaded := Start.LoadedStack.initial r.image
  obtain ⟨_,slot⟩ := loaded.slot 8 room (by decide)
  have above : r.base + view.bssVaddr ≤ sp.toNat := by
    have := loaded.before
    have := loaded.above
    unfold sp
    rw [loaded.addr]
    omega
  have valid : dst.toNat < 2^47 := by
    have ins := (stubs r.valid r.layout).2.2.number.1
    rw [List.length_take,List.length_drop] at ins
    have := loaded.code.low
    unfold dst pc Bits.ofNat Bits.toNat
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt] <;> omega
  exact ⟨a,v,⟨rfl,rfl,room,loaded.write sp dst above,slot.aligned,slot.low,
    slot.saved loaded.apart dst,valid⟩,(StackGuard.initial r.image r.ready).store sp dst,
    r.image.kernelPlain r.outputOpen⟩

private theorem instruction {v : V} {off : Nat}
    (code : Code view r.base r.fp v)
    (byte : view.textBytes[view.entryOff+off]? = some 0xfc#8) :
    (pc view r.base off).toNat < 2^47 ∧
    PointsTo v.kernel.space r.fp v.mem .execute (pc view r.base off).toNat [0xfc#8] := by
  obtain ⟨bound,_⟩ := List.getElem?_eq_some_iff.mp byte
  have limit := code.low
  have addr : (pc view r.base off).toNat =
      r.base + view.baseVaddr + (view.entryOff + off) := Nat.mod_eq_of_lt (by omega)
  rw [addr]
  refine ⟨by omega,⟨?_⟩⟩
  rintro (_|k) b h
  · cases h
    exact code.text.byte _ _ byte
  · cases h

/-- At the prologue cut the physical state is quantified independently of
the instruction that entered it. No choice of body invariant can constrain
this first obligation. The example in ValFlatTransferExample passes the
validator and the two syntactic tests used here. -/
theorem obstruction (r : Run view l m)
    (room : r.s.kernel.stack.low * pageBytes + 16 ≤ r.x.rsp)
    (shape : emptyStart m view l = true) :
    ∃ t b v, Reached view l m r.base t ∧ r.Direct t b v ∧
      ∀ active, ¬ r.Fragment active t b v := by
  simp only [emptyStart,Bool.and_eq_true,Option.any_eq_true,List.any_eq_true,
    beq_iff_eq,List.isEmpty_iff] at shape
  obtain ⟨⟨⟨g,found,zero⟩,f,mem,⟨id,whereAt⟩,⟨block,hd,uid,empty⟩⟩,byte⟩ := shape
  obtain ⟨orig,same,cc,params,abiInfo⟩ := checkFlatX86_entry r.valid
  have eg := Option.some.inj (same.symm.trans found)
  subst orig
  obtain ⟨_,abiEq,ret⟩ := abiInfo.resolve_right (fun h => by have := h.1; omega)
  obtain ⟨t,state⟩ := r.initial found params
  have main : r.Main g t := ⟨state,found,cc,params⟩
  obtain ⟨a,v,entry,guarded,idle⟩ := start r room
  have blocks : ∃ tail, f.native.blocks = ⟨0,[]⟩ :: tail := by
    cases seq : f.native.blocks with
    | nil => rw [seq] at hd; contradiction
    | cons b tail =>
      rw [seq] at hd
      have eb : b = block := Option.some.inj hd
      rw [eb]
      obtain ⟨i,xs⟩ := block
      change i = 0 at uid
      change xs = [] at empty
      exact ⟨tail,by rw [uid,empty]⟩
  obtain ⟨_,eq⟩ := blocks
  let off := l.mainOff+1
  let b := {a with rip := pc view r.base off}
  have here := emptyBody (r := r) (mem := mem) eq entry guarded off
  have trace : TraceRel v t.ioLog := by
    unfold TraceRel
    rw [state.blank,entry.2.2.2.1.silent]
    exact ⟨rfl,rfl⟩
  have direct : r.Direct t b v :=
    ⟨g,f,mem,a,v,main,id,whereAt,zero,abiEq,ret,trace,entry,here,
      here.reserve entry (checkFlatX86_page r.valid r.layout mem).2⟩
  rw [Nat.add_assoc] at byte
  obtain ⟨low,code⟩ := instruction (r := r) entry.2.2.2.1.code byte
  exact ⟨t,b,v,.initial state.init,direct,fun _ =>
    noAttempt (a := b) r.image.plain idle low code⟩

/-- This rules out the conclusion of Transfers.preserved for every
invariant, including those strengthening the ordinary body relation. -/
theorem noPreservation (r : Run view l m)
    (room : r.s.kernel.stack.low * pageBytes + 16 ≤ r.x.rsp)
    (shape : emptyStart m view l = true) : ¬ ∃ active, r.Preserved active := by
  rintro ⟨active,closed⟩
  obtain ⟨t,b,v,path,direct,never⟩ := obstruction r room shape
  obtain ⟨g,f,mem,a,y,main,id,loc,zero,reg,rets,trace,entry,here,_⟩ := direct
  have first : r.First t b v :=
    ⟨g,f,mem,a,y,main.found,main.cc,main.params,loc,.inl ⟨id,zero,reg,rets⟩,
      main.toMainState,trace,entry,here⟩
  exact never active (closed t b v path (.inl first))

end LambekX86Proof.Flat.Stitch.EmptyEntry
