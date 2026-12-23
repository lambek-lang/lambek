import LambekX86Proof.ValFlatTemplatesMemLoadStore

namespace LambekX86Proof.Flat.Mem
open LambekBackend RegAlloc
open LambekSpec hiding Instr
open _root_.X86 _root_.X86.User _root_.X86.User.Linux RuntimeWP

open HeapMap
variable {view : ElfView} {p : MSSAProg} {l : FlatLayout} {f : FlatFunc}
  {base i j n : Nat} {fp : Footprint} {a : IntRegs} {v : V}
  {ω : Type} {W : World interface ω} {e h launch} {goal : TraceSpec interface} {Q : Post}

variable {m : HeapMap} {s : MSSACore} {g heap : RawHeap} {k d al off loc top : Nat}

theorem allocBlock (idx : Indexed heap) (fresh : heap.getBlock heap.nextLoc = none)
    (pos : 0 < top) (pow : Verify.pow2 al = true) (alignment : top % al = 0)
    (bound : top + n < WordWidth.w64.maxAddr)
    (sep : ∀ l b, Live heap l b → top+n ≤ b.baseAddr ∨ b.baseAddr + b.size ≤ top)
    (stack : Bool) : ∃ t, heap.allocBlock .w64 top n al stack = some (heap.nextLoc,t) := by
  have nz : 0 < al := Nat.pos_of_ne_zero (bne_iff_ne.mp (Bool.and_eq_true_iff.mp pow).1)
  unfold RawHeap.allocBlock
  split
  · exact ⟨_,rfl⟩
  rename_i bad
  exfalso
  refine bad ⟨fresh,pos,nz,alignment,bound,?_⟩
  apply List.all_eq_true.mpr
  intro b mem
  cases h : b.alive with
  | false => simp
  | true => simpa [h] using sep b.loc b ⟨idx b mem,h⟩

private theorem unknown (bs : List Byte) : BytesRel (List.replicate bs.length none) bs := by
  induction bs with
  | nil => exact .nil
  | cons b bs ih =>
    rw [List.length_cons,List.replicate_succ]
    exact .cons (by simp) ih

theorem stackPush (rel : HeapRel fp v heap m)
    (step : heap.allocBlock .w64 top n al true = some (loc,g))
    (space : Scratch fp v top (top+n))
    (sep : ∀ l b, Live heap l b → ∀ j, holds b (m l) j → j < top ∨ top+n ≤ j) :
    HeapRel fp v g m := by
  obtain ⟨fresh,rfl,_,new⟩ := RawHeap.alloc_fresh step
  have absent : m heap.nextLoc = none := by
    apply Classical.byContradiction
    intro ne
    obtain ⟨b,live⟩ := rel.domain _ ne
    cases fresh.symm.trans live.1
  unfold RawHeap.allocBlock at step
  split at step <;> try contradiction
  cases step
  let b : AllocBlock := ⟨heap.nextLoc,top,n,al,List.replicate n none,false,true,true⟩
  let t := {heap with blocks := b::heap.blocks, nextLoc := heap.nextLoc+1}
  have same (l) (ne : l ≠ heap.nextLoc) : t.getBlock l = heap.getBlock l := by
    change RawHeap.findBlock l (b::heap.blocks) = _
    rw [RawHeap.findBlock,ite_eq_right (show b.loc ≠ l from Ne.symm ne)]
    rfl
  have old {l c} (hc : Live t l c) (ne : l ≠ heap.nextLoc) : Live heap l c :=
    ⟨(same _ ne).symm.trans hc.1,hc.2⟩
  have here {c} (hc : Live t heap.nextLoc c) : c = b := Option.some.inj (hc.1.symm.trans new)
  have apart {l c j} (hc : Live heap l c) (hit : holds c (m l) j) :
      ¬ holds b (m heap.nextLoc) j := by
    rw [absent]
    change ¬ (top ≤ j ∧ j < top+n)
    have := sep l c hc j hit
    omega
  change HeapRel fp v t m
  constructor
  · intro l c hc
    by_cases ne : l = heap.nextLoc
    · subst l
      rw [here hc,absent]
      obtain ⟨bs,len,rd,wr⟩ := space.slotBytes n (Nat.le_refl _) (Nat.le_refl _)
      refine ⟨List.length_replicate,⟨bs,?_,rd,fun _ => wr⟩,?_,?_,rfl,by simp⟩
      · simpa only [len] using unknown bs
      · intro j hj
        exact ⟨Nat.le_add_right .., Nat.add_lt_add_left hj _⟩
      · intro j hit
        obtain ⟨_,read,_⟩ := space j hit.1 hit.2
        obtain ⟨_,get,_⟩ := read.at (k := 0) (by simp)
        intro missing
        obtain ⟨_,mapped,_⟩ := Option.map_eq_some_iff.mp get
        obtain ⟨_,hit,_⟩ := State.held (Option.filter_eq_some_iff.mp mapped).1
        rw [Nat.add_zero,missing] at hit; contradiction
    exact rel.cell l c (old hc ne)
  · intro l c hc k z hz ne j x y
    by_cases eq : l = heap.nextLoc
    · subst l; rw [here hc] at x; exact apart (old hz (Ne.symm ne)) y x
    by_cases eq' : k = heap.nextLoc
    · subst k; rw [here hz] at y; exact apart (old hc eq) x y
    exact rel.disjoint l c (old hc eq) k z (old hz eq') ne j x y
  · intro l hn
    obtain ⟨c,hc⟩ := rel.domain l hn
    exact ⟨c,(same l (fun eq => hn (eq ▸ absent))).trans hc.1,hc.2⟩

theorem stackPop (rel : HeapRel fp v heap m) (step : heap.freeBlock loc = some g)
    (none : m loc = none) : HeapRel fp v g m ∧
    ∀ l b, Live heap l b → l ≠ loc → Live g l b := by
  unfold RawHeap.freeBlock at step
  split at step <;> try contradiction
  rename_i b get
  split at step <;> try contradiction
  cases step
  let dead := {b with alive := false}
  let t := {heap with blocks := RawHeap.replace dead heap.blocks}
  have idEq := RawHeap.loc_of_find get
  have same (k) (ne : k ≠ loc) : t.getBlock k = heap.getBlock k :=
    RawHeap.find_other (b := dead) (fun eq => ne (eq.symm.trans idEq)) _
  have old {k c} (hc : Live t k c) : Live heap k c := by
    have ne : k ≠ loc := by
      intro eq
      subst k
      have eq := Option.some.inj (hc.1.symm.trans (RawHeap.find_replace get dead idEq))
      exact Bool.false_ne_true (eq ▸ hc.2 : dead.alive = true)
    exact ⟨(same _ ne).symm.trans hc.1,hc.2⟩
  refine ⟨⟨fun _ _ hc => rel.cell _ _ (old hc),
    fun _ _ hc _ _ hd => rel.disjoint _ _ (old hc) _ _ (old hd),?_⟩,
    fun k _ hc ne => ⟨(same k ne).trans hc.1,hc.2⟩⟩
  intro k hk
  obtain ⟨c,hc⟩ := rel.domain k hk
  exact ⟨c,(same k (fun eq => hk (eq ▸ none))).trans hc.1,hc.2⟩


def choose (s : MSSACore) (choice : RawChoice) : MSSACore :=
  {s with choices := fun i => if i = s.attempts then choice else s.choices i}

theorem choose_here (s : MSSACore) (choice : RawChoice) :
    (choose s choice).choice = choice := ite_eq_left rfl

theorem pow2_iff (n : Nat) : Verify.pow2 n = true ↔ n.IsPowerOfTwo := by
  simp only [Verify.pow2,Bool.and_eq_true,bne_iff_ne,beq_iff_eq,
    Nat.ne_zero_and_sub_one_eq_zero_iff_isPowerOfTwo]

theorem alignedSlot {frame : Nat} (pow : Verify.pow2 al = true)
    (power : frame.IsPowerOfTwo) (le : al ≤ frame) (sp : top % frame = 0)
    (slot : off % al = 0) : (top+off) % al = 0 := by
  obtain ⟨i,rfl⟩ := (pow2_iff al).mp pow
  obtain ⟨j,rfl⟩ := power
  exact Nat.mod_eq_zero_of_dvd (Nat.dvd_add
    (Nat.dvd_trans (Nat.pow_dvd_pow _ ((Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp le))
      (Nat.dvd_of_mod_eq_zero sp)) (Nat.dvd_of_mod_eq_zero slot))

def pushed (s : MSSACore) (k n al d top : Nat) (g : RawHeap) : MSSACore :=
  let t := choose s {allocAddr := some top}
  {t.put d (.ptr s.heap.nextLoc 0) with
    heap := g, nextAddr := max s.nextAddr (top+n),
    stackSlots := (k,s.heap.nextLoc,rawPaddedStackBytes n al)::s.stackSlots,
    stackUsed := s.stackUsed+rawPaddedStackBytes n al, attempts := s.attempts+1}

variable {state : MSSAState} {fn : MSSAFunc} {pt : Point} {fr : NativeLower.Frame}
  {img : ImageOffsets} {root : U64} {limit : Nat} {r : X86Reg}

/-- A local is reserved by the function frame. Allocating it changes
only the destination register and the abstract block list. -/
theorem stackAlloc {next} (ready : ReadyHost e h .any launch W)
    (rel : FlatStackRel view base img p fn pt fr root fp m state a v)
    (rip : a.rip = pc view base i)
    (path : Inside (.step (.stackAlloc k n al d) next) fn.body)
    (slot : fr.stack.lookup k = some off)
    (win : Window view p l f i j [.x (.leaDisp r .rsp off)])
    (link : fr.link = true) (power : fr.spec.align.IsPowerOfTwo)
    (le : al ≤ fr.spec.align) (slotAlign : off % al = 0) (size : off+n ≤ fr.spec.bytes)
    (idx : Indexed state.heap) (fresh : state.heap.getBlock state.heap.nextLoc = none)
    (unused : state.stackSlots.lookup k = none)
    (space : state.stackUsed + rawPaddedStackBytes n al ≤ limit)
    (sep : ∀ l b, Live state.heap l b → ∀ j, holds b (m l) j →
      j < (a.gpr.get .rsp).toNat+off ∨ (a.gpr.get .rsp).toNat+off+n ≤ j)
    (vacant : ∀ l b, Live state.heap l b →
      (a.gpr.get .rsp).toNat+off+n ≤ b.baseAddr ∨ b.baseAddr+b.size ≤ (a.gpr.get .rsp).toNat+off)
    (cont : let pos := (a.gpr.get .rsp).toNat+off
      ∀ g, fr.stack.lookup k = some off → let t := pushed state.toMSSACore k n al d pos g
      stepMSSAInstr ⟨p,limit⟩ (choose state.toMSSACore {allocAddr := some pos})
        (.stackAlloc k n al d) = some (t,[]) →
      HeapRel fp v g m → ValRel g (.ptr state.heap.nextLoc 0) (Bits.ofNat 64 pos) →
      (∀ i b, Live state.heap i b → Live g i b) →
      Block h.config fp W goal Q {a.set (reg r) (Bits.ofNat 64 pos) with rip := pc view base j} v) :
    Block h.config fp W goal Q a v := by
  obtain ⟨_,_,frame,_⟩ := rel.stack.frames
  have pow := scalarStackAlloc win.ok frame.member path
  obtain ⟨bp,_,sp,pad,_,endp⟩ := frame.linked link
  have pos := rel.room.headroom
  have endLow := frame.ret.low
  let ptr := (a.gpr.get .rsp).toNat+off
  have small : ptr+n < WordWidth.w64.maxAddr := by
    change _ < 2^64
    unfold ptr
    omega
  obtain ⟨g,step⟩ := allocBlock idx fresh (by omega) pow
    (alignedSlot pow power le sp slotAlign) small vacant true
  have sub : Scratch fp v ptr (ptr+n) := fun j lo hi =>
    frame.frame j (by unfold ptr at lo; omega) (by unfold ptr at hi; omega)
  have post := stackPush rel.heap step sub sep
  have run : stepMSSAInstr ⟨p,limit⟩ (choose state.toMSSACore {allocAddr := some ptr})
      (.stackAlloc k n al d) = some (pushed state.toMSSACore k n al d ptr g,[]) := by
    rw [stepMSSAInstr,MSSACore.push,choose_here]
    simp only [Option.getD_some,choose,Bool.or_eq_true,decide_eq_true_eq]
    split
    · rename_i bad
      rcases bad with bad|bad
      · exact False.elim (Nat.not_lt.mpr space (of_decide_eq_true bad))
      exact False.elim (Nat.not_le.mpr small bad)
    change state.heap.allocBlock .w64 ptr n al true = some (state.heap.nextLoc,g) at step
    simp only [unused,step]
    rfl
  have val : ValRel g (.ptr state.heap.nextLoc 0) (Bits.ofNat 64 ptr) := by
    unfold ValRel
    rw [mssaBits,(RawHeap.alloc_fresh step).2.2.2]
    rfl
  have tail := cont g slot run post val (fun _ _ h => ⟨RawHeap.alloc_preserves step h.1,h.2⟩)
  apply leaBase ready rel.code rip win
  have add : a.gpr.get (reg .rsp) + Bits.ofInt 64 (↑off) = Bits.ofNat 64 ((a.gpr.get .rsp).toNat+off) := by
    simp only [Bits.ofInt,BitVec.ofInt_natCast,Bits.ofNat,BitVec.ofNat_add,
      BitVec.ofNat_toNat,BitVec.setWidth_eq]; rfl
  rw [add]
  exact tail


theorem stackFree {h : Host} {sz rest} {b : AllocBlock}
    (win : Window view p l f i j []) (rip : a.rip = pc view base i)
    (rel : HeapRel fp v s.heap m) (slots : s.stackSlots = (k,loc,sz)::rest)
    (live : Live s.heap loc b) (stack : b.isStack = true) (dynamic : b.isStatic = false)
    (cont : ∀ t, stepMSSAInstr ⟨p,limit⟩ s (.stackFree k) = some (t,[]) →
      t.stackSlots = rest → t.stackUsed = s.stackUsed-sz → HeapRel fp v t.heap m →
      (∀ i b, Live s.heap i b → i ≠ loc → Live t.heap i b) →
      a.rip = pc view base j → Block h.config fp W goal Q a v) :
    Block h.config fp W goal Q a v := by
  have entry := (rel.cell _ _ live).dynamic
  rw [stack,Bool.not_true,Bool.and_false] at entry
  have step : s.heap.freeBlock loc =
      some {s.heap with blocks := RawHeap.replace {b with alive := false} s.heap.blocks} := by
    simp only [RawHeap.freeBlock,live.1,live.2,dynamic,and_self,↓reduceIte]
  obtain ⟨post,keeps⟩ := stackPop rel step (by cases e : m loc <;> simp_all)
  refine cont {s with heap := {s.heap with blocks := RawHeap.replace {b with alive := false} s.heap.blocks},
                      stackSlots := rest, stackUsed := s.stackUsed-sz}
    ?_ rfl rfl post keeps (win.empty ▸ rip)
  rw [stepMSSAInstr,MSSACore.pop,slots]
  simp only [live.1,step,bind,Option.bind_some,stack,beq_self_eq_true,Bool.and_self]
  rfl

end LambekX86Proof.Flat.Mem
