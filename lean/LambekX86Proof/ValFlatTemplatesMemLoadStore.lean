import LambekX86Proof.ValFlatTemplatesMemAddress

namespace LambekX86Proof.Flat.Mem
open LambekBackend RegAlloc
open LambekSpec hiding Instr
open _root_.X86 _root_.X86.User _root_.X86.User.Linux RuntimeWP

variable {view : ElfView} {p : MSSAProg} {l : FlatLayout} {f : FlatFunc}
  {base i j n : Nat} {fp : Footprint} {a : IntRegs} {v : V}
  {ω : Type} {W : World interface ω} {e h launch} {goal : TraceSpec interface} {Q : Post}

variable {c : NativeLower.Ctx} {s : MSSACore} {mode : AddrMode} {x y : UInt64}
  {xs : NativeLower.Code} {r b z : X86Reg} {w : IntWidth} {wr : Bool}
  {u : U64} {m : HeapMap}

theorem bindOk {α β} {t : Except String α} {k : α → Except String β} {y}
    (eq : (t >>= k) = .ok y) : ∃ x, t = .ok x ∧ k x = .ok y := by
  cases t with
  | error => contradiction
  | ok x => exact ⟨x,rfl,eq⟩

theorem bindPure {α β} {x : α} {k : α → Except String β} : (Except.ok x >>= k) = k x := rfl

private theorem indexHit {scale n} (valid : [1,2,4,8].contains scale = true)
    (low : LambekBackend.X86.fits32 (Int.ofNat n) = true) (ne : z ≠ .rsp)
    (wr : Bool) (r b : X86Reg) (w : IntWidth) (avx : Bool) :
    NativeLower.indexed wr (.x86Gpr r) (.x86Gpr b) (.x86Gpr z) scale n w none avx =
    some [.xv (if wr then .storeMemSib w b z (sc scale) (UInt32.ofNat n) r ne
      else .loadMemSib w r b z (sc scale) (UInt32.ofNat n) ne)] := by
  change LambekBackend.X86.fits32 (↑n) = true at low
  simp at valid
  rcases valid with rfl|rfl|rfl|rfl <;>
    (unfold NativeLower.indexed; simp [guard,low,ne,NativeLower.xv,sc])

def Finish (view : ElfView) (base j : Nat) (a : IntRegs) (wr : Bool) (w : IntWidth)
    (r : X86Reg) (u : U64) (run : IntRegs → Prop) : Prop :=
  ∀ (t : IntRegs) i n b idx d, At view i n (op wr w r b idx d) → i+n = j →
    t.rip = pc view base i → addr t b idx d = u → Kept a t → run t

theorem baseEq (a : IntRegs) (b : X86Reg) (d : U64) :
    addr a b none d = a.gpr.get (reg b) + d := WpEnv.scalarAddr_base

variable (ready : ReadyHost e h .any launch W) (code : Code view base fp v)
    (rip : a.rip = pc view base i)
include ready code rip

private theorem fallback (arch : c.arch = .x86_64)
    (oper : Operand view l f base a c mode u)
    (lower : (do
      let pre ← NativeLower.addr c mode (NativeLower.aux c.arch)
      let post ← NativeLower.memory wr (.x86Gpr r) (.ptr (NativeLower.aux c.arch)) 0 w
      pure (pre ++ post)) = .ok xs)
    (win : Window view p l f i j xs)
    (k : Finish view base j a wr w r u (fun t => Block h.config fp W goal Q t v)) :
    Block h.config fp W goal Q a v := by
  rw [arch] at lower
  obtain ⟨pre,gen,more⟩ := bindOk lower
  cases more
  obtain ⟨_,first,last⟩ := win.split
  obtain ⟨_,ins,endAt⟩ := plainOp (w := w) (r := r) (b := .r10) (off := 0)
    (write := wr) last
  refine form ready code rip arch oper gen first fun t here val keep =>
    k t _ _ _ _ _ ins endAt here ?_ keep
  rw [baseEq]
  change t.gpr.get .r10 + 0#64 = _
  rw [val,BitVec.add_zero]

theorem access (arch : c.arch = .x86_64) (oper : Operand view l f base a c mode u)
    (lower : NativeLower.access c wr mode (.x86Gpr r) w = .ok xs)
    (win : Window view p l f i j xs)
    (k : Finish view base j a wr w r u (fun t => Block h.config fp W goal Q t v)) :
    Block h.config fp W goal Q a v := by
  have fall := fun h => fallback ready code rip arch oper h win k
  have keep : Kept a a := fun _ _ _ => rfl
  cases oper with
  | rip => exact fall lower
  | @baseDisp u b src d =>
    cases d with
    | negSucc => exact fall lower
    | ofNat n =>
      rw [NativeLower.access] at lower
      split at lower
      · rw [src.1] at lower
        cases lower
        obtain ⟨_,ins,endAt⟩ := plainOp (w := w) (r := r) (b := b) (off := ↑n) (write := wr) win
        exact k a _ _ _ _ _ ins endAt rip (baseEq a _ _) keep
      exact fall lower
  | @stack id off slot d =>
    cases d with
    | negSucc => exact fall lower
    | ofNat n =>
      rw [NativeLower.access,slot] at lower
      cases lower
      obtain ⟨_,ins,endAt⟩ := plainOp (w := w) (r := r) (b := .rsp)
        (off := ↑(off+n)) (write := wr) win
      exact k a _ _ _ _ _ ins endAt rip (baseEq a _ _) keep
  | @sib u t b z scale left right valid d =>
    cases d with
    | negSucc => exact fall lower
    | ofNat n =>
      rw [NativeLower.access,left.1,right.1,bindPure,bindPure] at lower
      cases fit : LambekBackend.X86.fits32 (Int.ofNat n) with
      | false =>
        have miss : NativeLower.indexed wr (.x86Gpr r) (.x86Gpr b) (.x86Gpr z) scale n w none false =
            none := by
          change LambekBackend.X86.fits32 (↑n) = false at fit
          unfold NativeLower.indexed; simp [guard,fit]
        rw [miss] at lower
        exact fall lower
      | true =>
        have ne : z ≠ .rsp := fun eq => right.2.2 (by rw [eq]; rfl)
        rw [indexHit valid fit ne _ _ _ _ false] at lower
        cases lower
        obtain ⟨_,ins,endAt⟩ := sibOp win
        refine k a _ _ _ _ _ ins endAt rip ?_ keep
        have ext : (UInt32.ofNat n).toBitVec.signExtend 64 = Bits.ofInt 64 (Int.ofNat n) := by
          apply Eq.trans _ (tableDisplacement 0 n fit)
          rw [Int.ofNat_eq_natCast 0, Int.ofNat_zero,Int.sub_zero,UInt32.toBitVec_ofNat',Bits.ofInt,
            Int.ofNat_eq_natCast,BitVec.ofInt_natCast]
        rw [ext]
        change a.gpr.get (reg b) + (a.gpr.get (reg z) <<< (Flat.scale (sc scale)).shift) + _ = _
        rw [shift,scales valid]


variable {limit d loc off : Nat} {ro dep : Bool} {info : AccessInfo} {g : RawHeap}

theorem load (arch : c.arch = .x86_64) (src : Sources view l base s a c mode)
    (lower : NativeLower.access c false mode (.x86Gpr r) w = .ok xs)
    (win : Window view p l f i j xs)
    (heap : HeapRel fp v s.heap m) (index : Indexed s.heap)
    (address : evalAddr s mode = some x) (legal : Legal w x.toBitVec)
    (ok : s.load w x = some y)
    (k : ∀ t : IntRegs, t.rip = pc view base j → Kept a t →
      stepMSSAInstr ⟨p,limit⟩ s (.load w mode d ro dep info) = some (s.put d (.word y),[]) →
      Block h.config fp W goal Q (t.set (reg r) y.toBitVec) v) :
    Block h.config fp W goal Q a v := by
  obtain ⟨held,word⟩ := loadBytes heap index ok
  refine access ready code rip arch (src.operand address) lower win ?_
  intro t pos len b idx delta ins stop here ea keep
  subst j
  refine read ready code here ins ea legal (y := y.toBitVec) held word
    (k {t with rip := _} rfl (fun _ => keep _) ?_)
  simp only [stepMSSAInstr,address,ok,bind,Option.bind_some,pure]

theorem store (arch : c.arch = .x86_64) (src : Sources view l base s a c mode)
    (lower : NativeLower.access c true mode (.x86Gpr r) w = .ok xs)
    (win : Window view p l f i j xs)
    (heap : HeapRel fp v s.heap m) (index : Indexed s.heap) (apart : v.kernel.space.Apart)
    (address : evalAddr s mode = some x) (legal : Legal w x.toBitVec)
    (ptr : resolvePtr s.heap x = some (.ptr loc off)) (val : s.word d = some y)
    (rd : a.gpr.get (reg r) = y.toBitVec) (safe : reg r ≠ .r10 ∧ reg r ≠ .r11)
    (ok : s.heap.writeBytes loc off (encodeWidth w y) = some g)
    (k : ∀ (t : IntRegs) (z : V), t.rip = pc view base j → Kept a t →
      stepMSSAInstr ⟨p,limit⟩ s (.store w mode d info) = some ({s with heap := g},[]) →
      z = written v w x.toBitVec y.toBitVec → HeapRel fp z g m →
      Block h.config fp W goal Q t z) : Block h.config fp W goal Q a v := by
  obtain ⟨held,post⟩ := storeBytes heap index apart ptr ok
  refine access ready code rip arch (src.operand address) lower win ?_
  intro t pos len b idx delta ins stop here ea keep
  subst j
  refine writeMem ready code here ins ea legal held ((keep _ safe.1 safe.2).trans rd)
    (k _ _ rfl (fun _ => keep _) ?_ rfl post)
  simp only [stepMSSAInstr,address,ptr,val,ok,bind,Option.bind_some,pure]

theorem loadAny (arch : c.arch = .x86_64) (src : Sources view l base s a c mode)
    (lower : NativeLower.access c false mode (.x86Gpr r) w = .ok xs)
    (win : Window view p l f i j xs)
    (heap : HeapRel fp v s.heap m) (index : Indexed s.heap)
    (address : evalAddr s mode = some x) (low : x.toNat + (width w).bytes ≤ 2^47)
    (ok : s.load w x = some y)
    (k : ∀ t : IntRegs, t.rip = pc view base j → Kept a t →
      stepMSSAInstr ⟨p,limit⟩ s (.load w mode d ro dep info) = some (s.put d (.word y),[]) →
      Block h.config fp W goal Q (t.set (reg r) y.toBitVec) v) :
    Block h.config fp W goal Q a v := by
  obtain ⟨held,word⟩ := loadBytes heap index ok
  refine access ready code rip arch (src.operand address) lower win ?_
  intro t pos len b idx delta ins stop here ea keep
  subst j
  refine readAny ready code here ins ea low (y := y.toBitVec) held word
    (k {t with rip := _} rfl (fun _ => keep _) ?_)
  simp only [stepMSSAInstr,address,ok,bind,Option.bind_some,pure]

theorem storeAny (arch : c.arch = .x86_64) (src : Sources view l base s a c mode)
    (lower : NativeLower.access c true mode (.x86Gpr r) w = .ok xs)
    (win : Window view p l f i j xs)
    (heap : HeapRel fp v s.heap m) (index : Indexed s.heap) (apart : v.kernel.space.Apart)
    (address : evalAddr s mode = some x) (low : x.toNat + (width w).bytes ≤ 2^47)
    (ptr : resolvePtr s.heap x = some (.ptr loc off)) (val : s.word d = some y)
    (rd : a.gpr.get (reg r) = y.toBitVec) (safe : reg r ≠ .r10 ∧ reg r ≠ .r11)
    (ok : s.heap.writeBytes loc off (encodeWidth w y) = some g)
    (k : ∀ (t : IntRegs) (z : V), t.rip = pc view base j → Kept a t →
      stepMSSAInstr ⟨p,limit⟩ s (.store w mode d info) = some ({s with heap := g},[]) →
      z = written v w x.toBitVec y.toBitVec → HeapRel fp z g m →
      Block h.config fp W goal Q t z) : Block h.config fp W goal Q a v := by
  obtain ⟨held,post⟩ := storeBytes heap index apart ptr ok
  refine access ready code rip arch (src.operand address) lower win ?_
  intro t pos len b idx delta ins stop here ea keep
  subst j
  refine writeMemAny ready code here ins ea low apart held ((keep _ safe.1 safe.2).trans rd)
    (k _ _ rfl (fun _ => keep _) ?_ rfl post)
  simp only [stepMSSAInstr,address,ptr,val,ok,bind,Option.bind_some,pure]

omit ready code rip in
theorem Sources.ofRel {img : ImageOffsets} {root : U64} {state : MSSAState}
    {fn : MSSAFunc} {pt : Point} {fr : NativeLower.Frame}
    (rel : FlatStackRel view base img p fn pt fr root fp m state a v)
    (frame : c.fr = fr) (ro : view.roRange = l.roRange)
    (data : ∀ id n, img.data.lookup id = some n → ∃ q t, l.heap.staticLocs.lookup id = some q ∧
      l.heap.getBlock q = some t ∧ t.baseAddr = l.roAddr + n)
    (inputs : ∀ u ∈ mode.regs, ∃ b w, Input c u b ∧ state.word u = some w ∧
      a.gpr.get (reg b) = w.toBitVec) :
    Sources view l base state.toMSSACore a c mode := by
  refine ⟨inputs,?_,?_⟩
  · intro id d loc sz _ hit
    obtain ⟨_,_,framed,_⟩ := rel.stack.frames
    obtain ⟨pre,post,eq,_⟩ := List.lookup_eq_some_iff.mp hit
    obtain ⟨off,b,slot,live,_,atBase,_⟩ := framed.locals id loc sz
      (eq.symm ▸ List.mem_append_right pre (List.mem_cons_self (a := (id,loc,sz)) (l := post)))
    exact ⟨off,b,by rw [NativeLower.Ctx.stackOff,frame,slot]; rfl,live,atBase⟩
  · intro id d loc _ hit
    obtain ⟨b,n,file,addr,bs,find,range,live,_,bp,_⟩ := rel.image.statics id loc hit
    obtain ⟨q,t,lookup,get,atBase⟩ := data id n find
    rw [ro,FlatLayout.roRange] at range
    split at range <;> try contradiction
    cases range
    exact ⟨b,t,q,live,lookup,get,by rw [bp,atBase,Nat.add_assoc]⟩

end LambekX86Proof.Flat.Mem
