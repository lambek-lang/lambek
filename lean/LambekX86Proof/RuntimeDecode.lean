import LambekX86Proof.MemControlWP
import LambekX86Proof.SysWP
import LambekX86Proof.ElfLoad

/-! Portable instruction certificates for the Solo runtime. -/
namespace LambekX86Proof.RuntimeWP
open X86 X86.User X86.User.Linux X86.Insn

/-- Byte offsets are relative to the runtime entry, including in the linked main. -/
def pc (view : ElfView) (imgBase off : Nat) : U64 :=
  Bits.ofNat 64 (imgBase + view.baseVaddr + (view.entryOff + off))

def At (view : ElfView) (off n : Nat) (i : Instr) : Prop :=
  let bs := (view.textBytes.drop (view.entryOff + off)).take n
  bs.length = n ∧ portableBytes (scalarFeatures i) bs i ∧ scalarOp i = true

variable {view : ElfView} {imgBase off n : Nat} {i : Instr} {f : Footprint}
  {a : IntRegs} {v : V} {ω : Type} {W : World interface ω} {e h A launch}
  {goal : TraceSpec interface}

structure Code (view : ElfView) (imgBase : Nat) (f : Footprint) (v : V) : Prop where
  text : PointsTo v.kernel.space f v.mem .execute (imgBase + view.baseVaddr) view.textBytes
  low : imgBase + view.baseVaddr + view.textBytes.length < 2 ^ 47

theorem At.fetch (ins : At view off n i) (code : Code view imgBase f v)
    (rip : a.rip = pc view imgBase off) (ready : ReadyHost e h A launch W)
    (enabled : scalarEnabled h.osxsave i = true) :
    Fetches lambekScalarSubset h.config f a v
      ((view.textBytes.drop (view.entryOff + off)).take n) i (pc view imgBase (off + n)) := by
  obtain ⟨len, portable, scalar⟩ := ins
  have supports : h.config.Supports (scalarFeatures i) := by
    cases i <;> try exact fun _ => rfl
    · rename_i op
      cases op <;> first | exact fun _ => rfl | exact ready.cmov
    · rename_i op
      cases op <;> first | exact fun _ => rfl | exact ready.xsave enabled
  have fetch := portable.inCode scalar enabled supports code.text rip
    (by rw [len]) (Nat.le_of_lt code.low)
  rw [len] at fetch
  simpa only [pc, Nat.add_assoc] using fetch

/-- A script is a sequence of exact instruction lengths and decoded instructions.
Displacements are relative to the end of each instruction. -/
abbrev Script := List (Nat × Instr)

/-- Try the encoder's preferred bytes before enumerating other widths.
`Encode.best_mem` is the membership implication used by the round-trip proof. -/
def matchesEncoding (bs : List Byte) (i : Instr) : Bool :=
  let base := Encode.baseline .long64 (scalarFeatures i)
  encodePortably base i == some bs || decide (bs ∈ portableEncodings base i)

theorem matchesEncoding_iff {bs : List Byte} :
    matchesEncoding bs i = true ↔ portableBytes (scalarFeatures i) bs i := by
  simp only [matchesEncoding, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq]
  exact ⟨fun h => h.elim (fun eq => Encode.best_mem eq) id, Or.inr⟩

def accepts (view : ElfView) (off n : Nat) (i : Instr) : Bool :=
  let bs := (view.textBytes.drop (view.entryOff + off)).take n
  decide (bs.length = n) &&
    matchesEncoding bs i && scalarOp i

def checkScript (view : ElfView) : Nat → Script → Bool
  | _, [] => true
  | off, (n, i) :: more => accepts view off n i && checkScript view (off + n) more

theorem checkScript_cons {more : Script} :
    checkScript view off ((n, i) :: more) = true ↔
      At view off n i ∧ checkScript view (off + n) more = true := by
  simp only [checkScript, accepts, Bool.and_eq_true, decide_eq_true_eq, At, matchesEncoding_iff, and_assoc]

def movR (w : Size) (g r : Gpr) : Instr :=
  .move (.mov w (.reg (.low g) (.reg (.low r))))
def imm (g : Gpr) (x : Bits 32) : Instr := .move (.mov .b32 (.reg (.low g) (.imm x)))
def testR (w : Size) (g r : Gpr) : Instr :=
  .arithmetic (.test w (.reg (.low g)) (.reg (.low r)))
def testI (g : Gpr) (x : Bits 32) : Instr := .arithmetic (.test .b32 (.reg (.low g)) (.imm x))
def opI (op : AluOp) (w : Size) (g : Gpr) (x : Bits w.bits) : Instr :=
  .arithmetic (.alu op w (.inPlace (.reg (.low g) (.imm x))) .set)
def cmpI (w : Size) (g : Gpr) (x : Bits w.bits) : Instr :=
  .arithmetic (.cmp w (.reg (.low g) (.imm x)))
def addr (g : Gpr) (x : U64) : Address :=
  ⟨if g == .rsp then .ss else .ds, .regs (some g) none, x, .b64⟩
def put (g : Gpr) (m : Address) : Instr :=
  .move (.mov .b64 (.mem m (.reg (.low g))))
def getWord (g : Gpr) (m : Address) : Instr :=
  .move (.mov .b64 (.reg (.low g) (.mem m)))
def jcc (c : Cond) (x : U64) : Nat × Instr := (2, .branch (.jcc c .b64 x))
def ret : Nat × Instr := (1, .branch (.ret .b64 0))
def sys : Nat × Instr := (2, .far .syscall)
def clear (g : Gpr) : Instr := User.alu .xor .b32 g g

/-- BSS slot addresses are ELF virtual addresses. Bias cancels in disp32. -/
def ripSlot (view : ElfView) (slot next : Nat) : Address :=
  ⟨.ds, .rip, Bits.ofNat 64 (view.bssVaddr + slot) -
    Bits.ofNat 64 (view.baseVaddr + view.entryOff + next), .b64⟩

def startup (view : ElfView) (main : Nat) : Script :=
  [(4, getWord .rax (addr .rsp 0)), (7, put .rax (ripSlot view 8 11)),
   (5, .move (.lea .b64 .rcx (addr .rsp 8))), (7, put .rcx (ripSlot view 16 23)),
   (5, .move (.lea .b64 .rcx ⟨.ss, .regs (some .rsp) (some ⟨.rax, .x8⟩), 16, .b64⟩)),
   (7, put .rcx (ripSlot view 24 35)), (4, opI .and .b64 .rsp (-16)),
   (5, .branch (.call .b64 27)), (5, imm .rdi 16), (2, clear .rsi), (5, imm .rax 324), sys,
   (5, .branch (.call .b64 (Bits.ofNat 64 main - 63))), (3, movR .b64 .rdi .rax),
   (5, .branch (.jmp .b64 247))]

def flag (g : Gpr) (bit mask : Bits 32) (size : Nat) : Script :=
  [(if g == .r10 then 7 else 6, testI g bit), jcc .equal (Bits.ofNat 64 size),
    (size, opI .or .b32 .r8 mask)]

def initFeats (view : ElfView) : Script :=
  [(1, .stack (.push .b64 (.reg (.low .rbx)))), (3, clear .r8), (2, clear .rax),
   (2, .system .cpuid), (2, testR .b32 .rax .rax), (6, .branch (.jcc .equal .b64 198)),
   (3, movR .b32 .r9 .rax), (5, imm .rax 1), (2, .system .cpuid), (3, movR .b32 .r10 .rcx)] ++
  flag .rcx 2 64 4 ++ flag .rcx 512 32 4 ++ flag .rcx 8192 1 4 ++ flag .rcx 0x800000 512 7 ++
  [(6, opI .and .b32 .rcx 0x18000000), (6, cmpI .b32 .rcx 0x18000000), jcc .notEqual 120,
   (2, clear .rcx), (3, .state .xgetbv), (3, movR .b32 .r11 .rax),
   (3, opI .and .b32 .rax 6), (3, cmpI .b32 .rax 6), jcc .notEqual 104] ++
  flag .r10 4096 4 4 ++
  [(4, cmpI .b32 .r9 7), jcc .below 85, (5, imm .rax 7), (2, clear .rcx), (2, .system .cpuid),
   (6, testI .rbx 32), jcc .equal 19, (4, opI .or .b32 .r8 2)] ++
  flag .rcx 1024 128 7 ++
  [(7, opI .and .b32 .r11 230), (7, cmpI .b32 .r11 230), jcc .notEqual 33,
   (6, opI .and .b32 .rbx 0xc0010000), (6, cmpI .b32 .rbx 0xc0010000), jcc .notEqual 19,
   (4, opI .or .b32 .r8 8)] ++ flag .rcx 2048 256 7 ++
  [(7, put .r8 (ripSlot view 0 292)), (1, .stack (.pop .b64 (.reg (.low .rbx)))), ret]

def allocAligned : Script :=
  [(3, testR .b64 .rdi .rdi), jcc .equal 91, (3, testR .b64 .rsi .rsi), jcc .equal 86,
   (4, .move (.lea .b64 .rax (addr .rsi (-1)))), (3, testR .b64 .rax .rsi), jcc .notEqual 77,
   (4, opI .add .b64 .rdi 16), jcc .below 71, (3, User.alu .add .b64 .rdi .rsi), jcc .below 66,
   (1, .stack (.push .b64 (.reg (.low .rsi)))), (3, movR .b64 .rsi .rdi), (2, clear .rdi),
   (5, imm .rdx 3), (6, imm .r10 34), (7, .move (.mov .b64 (.reg (.low .r8) (.imm (-1))))),
   (3, clear .r9), (5, imm .rax 9), sys, (1, .stack (.pop .b64 (.reg (.low .rdx)))),
   (6, cmpI .b64 .rax (-4095)), jcc .aboveOrEqual 23,
   (5, .move (.lea .b64 .rcx ⟨.ds, .regs (some .rax) (some ⟨.rdx, .x1⟩), 15, .b64⟩)),
   (3, .arithmetic (.unary .neg .b64 (.inPlace (.reg (.low .rdx))) .set)),
   (3, User.alu .and .b64 .rcx .rdx), (4, put .rax (addr .rcx (-16))),
   (4, put .rsi (addr .rcx (-8))), (3, movR .b64 .rax .rcx), ret, (2, clear .rax), ret]

def freeCell : Script :=
  [(3, testR .b64 .rdi .rdi), jcc .equal 15, (4, getWord .rsi (addr .rdi (-8))),
   (4, getWord .rdi (addr .rdi (-16))), (5, imm .rax 11), sys, ret]

def ioEmit : Script :=
  [(4, opI .sub .b64 .rsp 32), (5, .move (.lea .b64 .rsi (addr .rsp 31))),
   (3, .move (.mov .b8 (.mem (addr .rsi 0) (.imm 10)))), (3, movR .b64 .rax .rdi),
   (5, imm .rcx 10), (2, clear .rdx), (3, .arithmetic (.div .unsigned .b64 (.reg (.low .rcx)) .set)),
   (3, opI .add .b8 .rdx 48), (3, .arithmetic (.unary .dec .b64 (.inPlace (.reg (.low .rsi))) .set)),
   (2, .move (.mov .b8 (.mem (addr .rsi 0) (.reg (.low .rdx))))),
   (3, testR .b64 .rax .rax), jcc .notEqual (-18), (5, .move (.lea .b64 .rdx (addr .rsp 32))),
   (3, User.alu .sub .b64 .rdx .rsi), (5, imm .rdi 1), (5, imm .rax 1), sys,
   (4, cmpI .b64 .rax (-4)), jcc .equal (-13), (3, testR .b64 .rax .rax), jcc .lessOrEqual 8,
   (3, User.alu .add .b64 .rsi .rax), (3, User.alu .sub .b64 .rdx .rax), jcc .notEqual (-26),
   (4, opI .add .b64 .rsp 32), ret]

def checkStubs (view : ElfView) (main : Nat) : Bool :=
  checkScript view 0 (startup view main) && checkScript view 71 (initFeats view) &&
  checkScript view 318 [(5, imm .rax 231), sys, (2, .move .ud2)] &&
  checkScript view 327 allocAligned && checkScript view 426 freeCell && checkScript view 447 ioEmit

theorem checkScript_append {xs ys : Script} :
    checkScript view off (xs ++ ys) = true ↔
      checkScript view off xs = true ∧ checkScript view (off + (xs.map Prod.fst).sum) ys = true := by
  induction xs generalizing off with
  | nil => simp [checkScript]
  | cons pair xs ih =>
    obtain ⟨n, i⟩ := pair
    simp only [List.cons_append, checkScript_cons, ih, List.map_cons, List.sum_cons,
      Nat.add_assoc, and_assoc]

end LambekX86Proof.RuntimeWP
