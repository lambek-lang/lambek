import LambekX86Proof.ValFlatAnchoredAgreement

namespace LambekX86Proof.Flat.Stitch
open LambekBackend RegAlloc LambekSpec
open _root_.X86 _root_.X86.User _root_.X86.User.Linux RuntimeWP Ctrl

variable {view : ElfView} {l : FlatLayout} {m : MSSAProg} {r : Run view l m} {pt : Point}
  {h g : RawHeap} {map updated : HeapMap} {fp : Footprint} {v y : V}
  {ss : MSSASlots} {limit sp top low high i n k cost off addr al : Nat} {b : AllocBlock}
  {s t : MSSAState} {op : MSSAInstr} {e : MSSAExpr} {core dst : MSSACore}
  {fn : MSSAFunc} {fr : NativeLower.Frame} {machine' : MSSAMachine} {log : List UInt64}
variable {cursor first ret next : Nat} {p target : U64}
variable {f : FlatFunc} {mem : f ∈ l.funcs} {a d : IntRegs} {bp : U64}
variable {caller entry : IntRegs} {returnAddr : U64}
variable {rs : List NativeReg} {original : IntRegs} {j : Nat} {xs : NativeLower.Code}
  {Q : Post}
variable {abi other : CallABI} {cs : List MSSAFrame} {prev : MSSAFrame}
  {vals : List RawVal} {ws : List U64} {args : List Nat} {regs : MSSAEnv} {z : V}
  {active : MSSAState → Post}

/-- A suspended continuation observes its original ABI even across
a sequence of tail jumps. The interval initially reserved for arguments
can be overwritten by any of these jumps. -/
abbrev Destination := IntRegs → CallABI → U64 → RawHeap → V → Prop

def afterArgs (caller : IntRegs) (abi : CallABI) :=
  (caller.gpr.get .rsp).toNat+8+abi.stackBytes

def Watch (r : Run view l m) (dest : Destination) (caller : IntRegs) (abi : CallABI)
    (target : U64) (h : RawHeap) (v : V) :=
  ∃ original initial g z, dest original initial target g z ∧
    Agreement original initial caller abi ∧
    Retention ((original.gpr.get .rsp).toNat+8) g h ∧
    Preserved r.fp (afterArgs original initial) r.x.rsp g z h v

structure Link (r : Run view l m) (dest : Destination) (caller : IntRegs) (abi : CallABI)
    (target : U64) (h : RawHeap) (v : V) : Prop where
  saved : Watch r dest caller abi target h v
  slot : ReturnSlot r.fp v (caller.gpr.get .rsp) target
  buffer : Abi.Buffer r.x.rsp caller abi
  room : afterArgs caller abi ≤ r.x.rsp
  free : PrivateRange h (caller.gpr.get .rsp).toNat
    (max (afterArgs caller abi) (Abi.endOf caller abi))

variable {dest : Destination}

theorem Link.results (link : Link r dest caller abi target h v) :
    PrivateRange h ((caller.gpr.get .rsp).toNat+8) (Abi.endOf caller abi) :=
  link.free.sub (Nat.le_add_right ..) (Nat.le_max_right ..)

theorem Link.move (link : Link r dest caller abi target h v)
    (step : Preserved r.fp (caller.gpr.get .rsp).toNat r.x.rsp h v g y) :
    Link r dest caller abi target g y := by
  have room := link.room
  unfold afterArgs at room
  have word := link.slot
  have width : (caller.gpr.get .rsp).toNat+target.toBytes.length =
      (caller.gpr.get .rsp).toNat+8 := by rw [toBytes8]
  refine ⟨?_,{word with held := step.frame (bs := target.toBytes) (Nat.le_refl _) (by omega) (link.free.sub (Nat.le_refl _) (by unfold afterArgs; omega)) word.held},
    link.buffer,link.room,step.heap.privateRange link.free (Nat.le_refl _)⟩
  obtain ⟨old,initial,heap,base,wake,same,keep,last⟩ := link.saved
  rw [same.rsp] at step
  exact ⟨old,initial,heap,base,wake,same,keep.trans (step.heap.raise (Nat.le_add_right ..)),
    last.trans (step.raise (by unfold afterArgs; omega))⟩

theorem Link.above (link : Link r dest caller abi target h v)
    (keep : Above r.fp v y (caller.gpr.get .rsp).toNat) :
    Link r dest caller abi target h y := link.move (.above keep)

theorem Link.tail (link : Link r dest caller abi target h v)
    (same : Agreement caller abi a other)
    (ret : ReturnSlot r.fp y (caller.gpr.get .rsp) target)
    (step : Above r.fp v y (afterArgs caller abi)) :
    Link r dest a other target h y := by
  have le : afterArgs a other ≤ afterArgs caller abi := by
    unfold afterArgs
    rw [same.rsp]
    exact Nat.add_le_add_left same.args _
  refine ⟨?_,by rw [same.rsp]; exact ret,same.buffer link.buffer,Nat.le_trans le link.room,
    link.free.sub (Nat.le_of_eq (congrArg Bits.toNat same.rsp.symm)) (by have := same.stop; omega)⟩
  obtain ⟨old,initial,heap,base,wake,agree,keep,last⟩ := link.saved
  have before : afterArgs caller abi ≤ afterArgs old initial := by
    unfold afterArgs
    rw [agree.rsp]
    exact Nat.add_le_add_left agree.args _
  exact ⟨old,initial,heap,base,wake,agree.trans same,keep,
    last.trans (.above (fun lo => step (Nat.le_trans before lo)))⟩

end LambekX86Proof.Flat.Stitch
