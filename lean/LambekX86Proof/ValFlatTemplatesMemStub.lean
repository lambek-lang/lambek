import LambekX86Proof.ValFlatTemplatesMemCall
import LambekX86Proof.ValFlatTemplatesMemCmp
import LambekX86Proof.ValFlatTemplatesMemAlloc

namespace LambekX86Proof.Flat.Mem
open LambekBackend RegAlloc
open LambekSpec hiding Instr
open _root_.X86 _root_.X86.User _root_.X86.User.Linux RuntimeWP

variable {view : ElfView} {p : MSSAProg} {l : FlatLayout} {f : FlatFunc}
  {base i j n : Nat} {fp : Footprint} {a : IntRegs} {v : V}
  {ω : Type} {W : World interface ω} {e h launch} {goal : TraceSpec interface} {Q : Post}
variable {c : NativeLower.Ctx} {xs : NativeLower.Code} {src : X86Reg}
  {img : ImageOffsets} {root : U64} {fn : MSSAFunc} {pt : Point} {fr : NativeLower.Frame}
  {m : HeapMap} {s : MSSAState} {sp : U64} {top : Nat} {b : IntRegs}

variable {tmp : U64} {size al : UInt64} {x z min d limit : Nat} {old : List Byte}

/-- The allocation stream is instantiated at the attempt being matched.
A refused mapping increments the same counter as a successful mapping. -/
inductive ResultOfAlloc (s : MSSACore) (m : HeapMap) (d : Nat) (size : U64) :
    RawChoice → MSSACore → HeapMap → U64 → Prop
  | failure : ResultOfAlloc s m d size {allocSuccess := false} (refused s d) m 0#64
  | success {ptr start len g} (value : ValRel g (.ptr s.heap.nextLoc 0) ptr) :
      ResultOfAlloc s m d size {allocSuccess := true,allocAddr := some ptr.toNat}
        (allocated s d size ptr g) (m.put s.heap.nextLoc (some (start,len))) ptr

def AllocPost (view : ElfView) (base j : Nat) (p : MSSAProg) (limit x z min d : Nat)
    (fn : MSSAFunc) (pt : Point) (fr : NativeLower.Frame) (s : MSSAState)
    (fp : Footprint) (m : HeapMap) (top : Nat) (size : U64) (sp : U64) (P : Post) : Prop :=
  ∀ (t : IntRegs) (y : V) choice (u : MSSACore) m', t.rip = pc view base j →
    t.gpr.get .rsp = sp + 8#64 → Code view base fp y →
    ResultOfAlloc s.toMSSACore m d size choice u m' (t.gpr.get .rax) →
    stepMSSAInstr ⟨p,limit⟩ (choose s.toMSSACore choice) (.allocCell x z min d) = some (u,[]) →
    RegsRel fp y t s.toMSSACore fn fr top pt.through →
    HeapRel fp y u.heap m' → TraceRel y s.ioLog → P t y

theorem allocStub (ready : ReadyHost e h .any launch W)
    (entry : Entry view base p fn pt fr s fp m v b top sp j 327)
    (bytes : checkScript view 327 allocAligned = true)
    (di : b.gpr.get .rdi = size.toBitVec) (si : b.gpr.get .rsi = requested al.toBitVec min)
    (readN : s.word x = some size) (readA : s.word z = some al)
    (idx : Indexed s.heap) (fresh : s.heap.getBlock s.heap.nextLoc = none)
    (empty : ∀ i block, Live s.heap i block → block.size = 0 →
      v.kernel.pages.get (block.baseAddr / pageBytes) ≠ none)
    (scratch : Slot fp v tmp old) (room : tmp.toNat+8 = sp.toNat)
    (below : base + view.baseVaddr + view.textBytes.length ≤ tmp.toNat)
    (filter : (v.kernel.task 0).seccomp = launch.seccomp) (permit : Notices goal 0 .mmap v)
    (k : AllocPost view base j p limit x z min d fn pt fr s fp m top size.toBitVec sp
      (Block h.config fp W goal Q)) : Block h.config fp W goal Q b v := by
  have back (t : IntRegs) (here : t.rip = pc view base j) (rsp : t.gpr.get .rsp = sp + 8#64)
      (zero : t.gpr.get .rax = 0#64) (keep : PreservesCallee b t) :
      Block h.config fp W goal Q t v :=
    k t v _ _ _ here rsp entry.code (zero.symm ▸ ResultOfAlloc.failure)
      (allocFailure readN readA) (entry.live.unchanged keep) entry.heap entry.live.trace
  by_cases good : RequestOK size.toBitVec (requested al.toBitVec min)
  · have le : min ≤ al.toNat := by
      by_cases small : al.toNat < min
      · have power := good.2.1
        change al.toBitVec.toNat < min at small
        rw [requested,ite_eq_left small] at power
        exact False.elim ((Nat.ne_zero_and_sub_one_eq_zero_iff_isPowerOfTwo.mpr power).1 rfl)
      exact Nat.le_of_not_gt small
    have same : requested al.toBitVec min = al.toBitVec := ite_eq_right (Nat.not_lt.mpr le)
    rw [same] at good si
    have space : tmp.toNat+16 = top := by have := entry.caller; omega
    let pushed := storeAt v tmp al.toBitVec
    have code : Code view base fp pushed :=
      ⟨entry.code.text.store_outside entry.apart (.inl below),entry.code.low⟩
    refine .seq (P := Block h.config fp W goal Q)
      (rt_alloc_aligned ready bytes entry.code entry.rip entry.rsp di si entry.slot scratch room below
        entry.ready entry.apart entry.spare filter permit
        (fun _ _ _ _ no => False.elim (no good)) ?_ ?_) (fun _ _ h => h)
    · intro t y result here rsp zero post err keep _ _ _
      obtain ⟨regs,heap,trace⟩ := entry.live.rt_alloc_refused space entry.room entry.heap
        entry.apart post err keep
      have fetch : Code view base fp y :=
        ⟨mapFrame (len := 0#64) post (.inr err) code.text,code.low⟩
      exact k t y _ _ _ here rsp fetch (zero.symm ▸ ResultOfAlloc.failure)
        (allocFailure readN readA) regs heap trace
    · intro t y ptr start here rsp val alloc keep _ mapped
      have hp : HeapRel fp pushed s.heap m := by
        apply entry.heap.scratch entry.apart
        intro loc block live pos held
        have := entry.room.separate loc block live pos held
        rw [toBytes8]; omega
      obtain ⟨g,step⟩ := freshPayload hp idx fresh empty good alloc mapped
      obtain ⟨run,bits⟩ := allocSuccess (p := p) (limit := limit) (d := d) readN readA good.2.1 le step
      obtain ⟨regs,heap,trace⟩ := entry.live.rt_alloc_aligned space entry.room entry.heap
        entry.apart step alloc keep mapped
      have fetch : Code view base fp y := ⟨(alloc.frame code.text).2,code.low⟩
      exact k t y _ _ _ here rsp fetch (val.symm ▸ ResultOfAlloc.success bits) run regs heap trace
  have bad : checkScript view 423 (allocAligned.drop 30) = true := suffix_ok 30 bytes
  obtain ⟨zero,tail⟩ := checkScript_cons.mp bad
  refine validateRequest ready bytes entry.code entry.rip di si (At.low (n := 1) zero entry.code)
    ?_ (fun _ _ _ _ _ valid => False.elim (good valid))
  intro t here rsp _ keep
  refine .sets (zero.fetch entry.code here ready rfl) .xor32 fun _ =>
    .seq (P := Block h.config fp W goal Q)
      (doRet ready (checkScript_cons.mp tail).1 entry.code rfl (rsp.trans entry.rsp) entry.slot ?_)
      (fun _ _ h => h)
  exact back _ rfl rfl rfl (keep.trans (by rintro _ (rfl|rfl|rfl|rfl|rfl|rfl) <;> rfl))

end LambekX86Proof.Flat.Mem
