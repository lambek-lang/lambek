import LambekX86Proof.ValFlatLayout

/-! Validator B. Portable decoding is functional, so membership for the
resolved instruction identifies the decoder result without comparing two
dependent instruction trees. The checked bytes always come from ElfView. -/
namespace LambekX86Proof
open LambekBackend
open _root_.X86 (Instr Byte)

namespace Flat

def dialect := _root_.X86.Encode.baseline .long64 [.cmov]

def decode (bs : List Byte) : Option Instr :=
  (_root_.X86.decodeBytes dialect bs).filter fun i =>
    RuntimeWP.matchesEncoding bs i && scalarOp i

def checkBytes (bs : List Byte) (i : Instr) : Bool :=
  (decode bs).isSome && (scalarFeatures i).all dialect.cpu.has &&
    RuntimeWP.matchesEncoding bs i && scalarOp i

def checkSites (v : ElfView) (l : FlatLayout) (f : FlatFunc) :
    Nat → List Byte → List FlatSite → Bool
  | pos, _, [] => pos == f.stop
  | pos, rest, s :: ss =>
    let bs := rest.take s.len
    pos == s.off && bs.length == s.len &&
      (resolve v l f s).any (checkBytes bs) &&
      checkSites v l f (pos + s.len) (rest.drop s.len) ss

def linked (f : NativeFunc) : Bool :=
  match f.blocks.head?.map NativeBlock.code with
  | some (.x (.enterFrame n k) :: _) => k > 16 && k == f.frame.align && n == f.frame.bytes
  | some (.x (.pushReg .rbp) :: .x (.movReg .rbp .rsp) :: rest) =>
    f.frame.align == 16 && (f.frame.bytes == 0 ||
      match rest with | .x (.subRsp n) :: _ => n == f.frame.bytes | _ => false)
  | _ => false

def calls : NativeInstr → Bool
  | .x (.callDirect ..) | .x (.callIndirect ..) | .x (.callExtern ..) | .x (.ioEmit _) => true
  | _ => false

/-- Count from the caller's aligned SP, including the return address,
saved RBP, rounded frame, maximum alignment slack and temporary saves. -/
def stackNeed (f : NativeFunc) : Nat :=
  8 + (if linked f then 8 + f.frame.bytes + (f.frame.align - 16) else 0) + headroom

def frameOK (f : NativeFunc) : Bool :=
  V5.frameOK .x86_64 f.frame && stackNeed f ≤ _root_.X86.pageBytes && !f.frame.usesAvx2 &&
    (linked f || (f.frame.bytes == 0 && !f.blocks.any (fun b => b.code.any calls)))

def checkFunc (v : ElfView) (l : FlatLayout) (f : FlatFunc) : Bool :=
  frameOK f.native && checkSites v l f f.start (v.textBytes.drop (v.entryOff + f.start)) f.sites

/-- The runtime supplies no arguments and consumes the low byte of RAX.
For an indirect return, NativeLower.startup supplies R10 and loads word zero. -/
def entryABI (f : MSSAFunc) : Bool :=
  f.cc != .bare && f.params.isEmpty &&
    match f.abi.sretBytes, f.abi.returnABI, f.abi.rets with
    | 0, .direct, .reg (.x86Gpr .rax) _ :: _ => true
    | n+1, .sret (.x86Gpr .r10), .mem 0 .gpr :: _ => 8 ≤ n+1
    | _, _, _ => false

def checkEntry (m : MSSAProg) : Bool :=
  (m.funcs.find? (·.id == m.main)).any entryABI

def divConstValid (d magic shift : UInt64) (signed : Bool) : Bool :=
  let n := ISel.magnitude .w64 signed d
  d != 0 && shift.toNat ≤ 64 && decide (
    let t := 2 ^ shift.toNat
    let prod := (2^64 + magic.toNat) * n
    0 < n ∧ (shift.toNat = 0 → n = 1) ∧
    2^64 * t ≤ prod ∧ prod ≤ 2^64 * t + t ∧ prod < 2^64 * t + n)

def immutableRemat : RematRecipe → Bool
  | .imm _ | .fnAddr _ | .staticAddr _ _ => true
  | _ => false

def indirectTargetOK (m : MSSAProg) (xs : List MVReg) (a : CallABI) : Bool :=
  m.funcs.all fun g => g.params.length != xs.length || g.abi == a

def directTargetOK (m : MSSAProg) (id : LambekSpec.FuncId) (xs : List MVReg) (a : CallABI) : Bool :=
  (m.funcs.find? (·.id == id)).any fun g => g.params.length == xs.length && g.abi == a

def checkScalarInstr : MSSAInstr → Bool
  | .divConst d magic shift _ signed _ _ => divConstValid d magic shift signed
  | .stackAlloc _ _ a _ => LambekSpec.Verify.pow2 a
  | .simdOp .. | .loadVec .. | .storeVec ..
  | .atomicLoad .. | .atomicStore .. | .atomicRmw .. | .atomicCas ..
  | .atomicLoad128 .. | .atomicStore128 .. | .atomicCas128 .. | .atomicWaitEq ..
  | .fence .. | .mmioLoad .. | .mmioStore .. | .cpuRelax => false
  | _ => true

mutual
def checkScalarExpr (m : MSSAProg) : MSSAExpr → Bool
  | .step i n => checkScalarInstr i && checkScalarExpr m n
  | .call (.direct id) xs _ a n => directTargetOK m id xs a && checkScalarExpr m n
  | .call (.indirect _) xs _ a n | .call (.closure _) xs _ a n =>
    indirectTargetOK m xs a && checkScalarExpr m n
  | .call (.extern _) .. => false
  | .loop _ _ n => checkScalarExpr m n
  | .jp _ _ b n => checkScalarExpr m b && checkScalarExpr m n
  | .branch _ es => checkScalarArms m es
  | .tailCall (.direct id) xs a => directTargetOK m id xs a
  | .tailCall (.indirect _) xs a | .tailCall (.closure _) xs a =>
    indirectTargetOK m xs a
  | .tailCall (.extern _) .. | .spawn .. | .join .. => false
  | _ => true

def checkScalarArms (m : MSSAProg) : List MSSAExpr → Bool
  | [] => true
  | e :: es => checkScalarExpr m e && checkScalarArms m es
end

mutual
def joinIds : MSSAExpr → List LambekSpec.JoinId
  | .step _ n | .call _ _ _ _ n | .join _ _ n | .loop _ _ n => joinIds n
  | .jp j _ b n => j :: (joinIds b ++ joinIds n)
  | .spawn _ _ _ b n => joinIds b ++ joinIds n
  | .branch _ es => joinIdsArms es
  | _ => []

def joinIdsArms : List MSSAExpr → List LambekSpec.JoinId
  | [] => []
  | e :: es => joinIds e ++ joinIdsArms es
end

def checkScalarFunc (m : MSSAProg) (f : MSSAFunc) : Bool :=
  f.classes.all (fun c => c.all (· == .gpr)) &&
  f.alloc.all (fun (_, loc) => match loc with | .remat q => immutableRemat q | _ => true) &&
  LambekSpec.Verify.unique (joinIds f.body) &&
  f.feats.isEmpty &&
  f.abi.args.all (·.cls == .gpr) && f.abi.rets.all (·.cls == .gpr) &&
  checkScalarExpr m f.body

def checkScalarMSSA (m : MSSAProg) : Bool :=
  m.funcs.all (checkScalarFunc m)

def checkLayout (v : ElfView) (l : FlatLayout) : Bool :=
  RuntimeWP.checkStubs v l.mainOff && decide (v.roRange = l.roRange) &&
    l.funcs.all (checkFunc v l)

end Flat

def checkFlatX86 (view : ElfView) (m : MSSAProg) : Bool :=
  m.arch == .x86_64 && m.externs.isEmpty && checkAlloc m && verifySW m &&
    Flat.checkEntry m && Flat.checkScalarMSSA m && (flatLayout view m).any (Flat.checkLayout view)

namespace Flat

variable {v : ElfView} {l : FlatLayout} {f : FlatFunc} {s : FlatSite} {i : Instr}

/-- Portability supplies equality with the actual decoder result. -/
theorem checkBytes_sound {bs : List Byte} (ok : checkBytes bs i = true) :
    _root_.X86.decodeBytes dialect bs = some i ∧
    portableBytes (scalarFeatures i) bs i ∧ scalarOp i = true := by
  simp only [checkBytes, Bool.and_eq_true, RuntimeWP.matchesEncoding_iff] at ok
  obtain ⟨⟨⟨_, supports⟩, portable⟩, scalar⟩ := ok
  exact ⟨_root_.X86.portableEncodingsDecode _ _ _ _
    (_root_.X86.Encode.extends_baseline supports) portable, portable, scalar⟩

/-- Retain lengths, with every symbolic target resolved, for the WP rules. -/
def script (v : ElfView) (l : FlatLayout) (f : FlatFunc) : List FlatSite → Option RuntimeWP.Script
  | [] => some []
  | t :: ts => (resolve v l f t).bind fun i => (script v l f ts).map ((t.len,i) :: ·)

theorem checkSites_script {pos : Nat} {ss : List FlatSite}
    (ok : checkSites v l f pos (v.textBytes.drop (v.entryOff + pos)) ss = true) :
    ∃ xs, script v l f ss = some xs ∧ RuntimeWP.checkScript v pos xs = true := by
  induction ss generalizing pos with
  | nil => exact ⟨[],rfl,rfl⟩
  | cons t ts ih =>
    simp only [checkSites, Bool.and_eq_true, beq_iff_eq, Option.any_eq_true] at ok
    obtain ⟨⟨⟨rfl, size⟩, i, resolved, checked⟩, tail⟩ := ok
    rw [List.drop_drop, Nat.add_assoc] at tail
    obtain ⟨xs, eq, rest⟩ := ih tail
    obtain ⟨_, portable, scalar⟩ := checkBytes_sound checked
    refine ⟨(t.len,i) :: xs, ?_, RuntimeWP.checkScript_cons.mpr ⟨⟨size,portable,scalar⟩,rest⟩⟩
    simp only [script, resolved, Option.bind_some, eq, Option.map_some]

def Certified (v : ElfView) (l : FlatLayout) (f : FlatFunc) (s : FlatSite) : Prop :=
  ∃ i, resolve v l f s = some i ∧ RuntimeWP.At v s.off s.len i ∧
    _root_.X86.decodeBytes dialect ((v.textBytes.drop (v.entryOff + s.off)).take s.len) = some i

theorem checkSites_sound {pos : Nat} {ss : List FlatSite}
    (ok : checkSites v l f pos (v.textBytes.drop (v.entryOff + pos)) ss = true)
    (mem : s ∈ ss) : Certified v l f s := by
  induction ss generalizing pos with
  | nil => cases mem
  | cons t ts ih =>
    simp only [checkSites, Bool.and_eq_true, beq_iff_eq, Option.any_eq_true] at ok
    obtain ⟨⟨⟨rfl, size⟩, i, resolved, checked⟩, tail⟩ := ok
    rcases List.mem_cons.mp mem with rfl | later
    · obtain ⟨dec, portable, scalar⟩ := checkBytes_sound checked
      exact ⟨i,resolved,⟨size,portable,scalar⟩,dec⟩
    · rw [List.drop_drop, Nat.add_assoc] at tail
      exact ih tail later

end Flat

variable {v : ElfView} {m : MSSAProg} {l : FlatLayout} {f : FlatFunc} {s : FlatSite} {i : Instr}

theorem checkFlatX86_iff : checkFlatX86 v m = true ↔
    m.arch = .x86_64 ∧ m.externs = [] ∧ checkAlloc m = true ∧ verifySW m = true ∧
    Flat.checkEntry m = true ∧ Flat.checkScalarMSSA m = true ∧
    ∃ l, flatLayout v m = some l ∧ Flat.checkLayout v l = true := by
  simp only [checkFlatX86, Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff, Option.any_eq_true,
    and_assoc]

theorem checkFlatX86_alloc (ok : checkFlatX86 v m = true) : checkAlloc m = true :=
  (checkFlatX86_iff.mp ok).2.2.1

theorem checkFlatX86_sw (ok : checkFlatX86 v m = true) : verifySW m = true :=
  (checkFlatX86_iff.mp ok).2.2.2.1

theorem checkFlatX86_scalar (ok : checkFlatX86 v m = true) : Flat.checkScalarMSSA m = true :=
  (checkFlatX86_iff.mp ok).2.2.2.2.2.1

theorem checkFlatX86_layout (ok : checkFlatX86 v m = true) :
    ∃ l, flatLayout v m = some l ∧ Flat.checkLayout v l = true :=
  (checkFlatX86_iff.mp ok).2.2.2.2.2.2

theorem checkFlatX86_entry (ok : checkFlatX86 v m = true) :
    ∃ f, m.funcs.find? (·.id == m.main) = some f ∧ f.cc ≠ .bare ∧ f.params = [] ∧
      ((f.abi.sretBytes = 0 ∧ f.abi.returnABI = .direct ∧
        ∃ c rest, f.abi.rets = .reg (.x86Gpr .rax) c :: rest) ∨
       (8 ≤ f.abi.sretBytes ∧ f.abi.returnABI = .sret (.x86Gpr .r10) ∧
        ∃ rest, f.abi.rets = .mem 0 .gpr :: rest)) := by
  have h := (checkFlatX86_iff.mp ok).2.2.2.2.1
  simp only [Flat.checkEntry, Option.any_eq_true] at h
  obtain ⟨f, found, valid⟩ := h
  simp only [Flat.entryABI, Bool.and_eq_true, bne_iff_ne, List.isEmpty_iff] at valid
  refine ⟨f,found,valid.1.1,valid.1.2,?_⟩
  have result := valid.2
  split at result
  · exact .inl ⟨by assumption, by assumption, _, _, by assumption⟩
  · exact .inr ⟨by simp only [decide_eq_true_eq] at result; omega, by assumption, _, by assumption⟩
  · contradiction

theorem flatLayout_lower (eq : flatLayout v m = some l) :
    ∃ p fs, lowerProg m = .ok p ∧ Flat.layoutFuncs v p = some fs ∧ Flat.link v m p fs = some l := by
  unfold flatLayout at eq
  cases h : lowerProg m with
  | error e => rw [h] at eq; contradiction
  | ok p =>
    rw [h] at eq
    change (Flat.layoutFuncs v p).bind (Flat.link v m p) = some l at eq
    obtain ⟨fs, a, b⟩ := Option.bind_eq_some_iff.mp eq
    exact ⟨p, fs, rfl, a, b⟩

theorem checkFlatX86_checked (ok : checkFlatX86 v m = true) (eq : flatLayout v m = some l) :
    RuntimeWP.checkStubs v l.mainOff = true ∧ v.roRange = l.roRange ∧
    ∀ f ∈ l.funcs, Flat.checkFunc v l f = true := by
  obtain ⟨g, eg, valid⟩ := checkFlatX86_layout ok
  rw [eq] at eg
  cases eg
  simpa only [Flat.checkLayout, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    and_assoc] using valid

theorem checkFlatX86_stubs (ok : checkFlatX86 v m = true) (eq : flatLayout v m = some l) :
    RuntimeWP.checkStubs v l.mainOff = true :=
  (checkFlatX86_checked ok eq).1

theorem checkFlatX86_rodata (ok : checkFlatX86 v m = true) (eq : flatLayout v m = some l) :
    v.roRange = l.roRange :=
  (checkFlatX86_checked ok eq).2.1

theorem flatLayout_placed (eq : flatLayout v m = some l) :
    ∃ p, lowerProg m = .ok p ∧
      Flat.Placed v (v.textBytes.drop v.entryOff).toArray Flat.userStart p.funcs l.funcs ∧
      ∃ entry ∈ l.funcs, entry.native.id = p.startup.getD m.main ∧ l.mainOff = entry.start := by
  obtain ⟨p, fs, lower, laid, bound⟩ := flatLayout_lower eq
  obtain ⟨same, _, _, entry⟩ := Flat.link_sound bound
  subst fs
  exact ⟨p,lower,Flat.layoutFrom_placed laid,entry⟩

theorem checkFlatX86_data (ok : checkFlatX86 v m = true) (eq : flatLayout v m = some l) :
    Flat.staticHeap v m l.funcs l.roAddr = some l.heap ∧
    Flat.linkData v m l.funcs l.roAddr l.heap = some (l.tables,l.roBytes) ∧ v.roRange = l.roRange := by
  obtain ⟨_, _, _, _, bound⟩ := flatLayout_lower eq
  obtain ⟨_, heap, data, _⟩ := Flat.link_sound bound
  exact ⟨heap,data,checkFlatX86_rodata ok eq⟩

theorem checkFlatX86_script (ok : checkFlatX86 v m = true) (eq : flatLayout v m = some l)
    (hf : f ∈ l.funcs) :
    ∃ xs, Flat.script v l f f.sites = some xs ∧ RuntimeWP.checkScript v f.start xs = true :=
  Flat.checkSites_script (Bool.and_eq_true_iff.mp ((checkFlatX86_checked ok eq).2.2 f hf)).2

theorem checkFlatX86_page (ok : checkFlatX86 v m = true) (eq : flatLayout v m = some l)
    (hf : f ∈ l.funcs) :
    V5.frameOK .x86_64 f.native.frame = true ∧ Flat.stackNeed f.native ≤ _root_.X86.pageBytes := by
  have valid := (checkFlatX86_checked ok eq).2.2 f hf
  simp only [Flat.checkFunc, Flat.frameOK, Bool.and_eq_true, decide_eq_true_eq] at valid
  exact valid.1.1.1

theorem checkFlatX86_noAvx2 (ok : checkFlatX86 v m = true) (eq : flatLayout v m = some l)
    (hf : f ∈ l.funcs) : f.native.frame.usesAvx2 = false := by
  have valid := (checkFlatX86_checked ok eq).2.2 f hf
  simp only [Flat.checkFunc, Flat.frameOK, Bool.and_eq_true, Bool.not_eq_true'] at valid
  exact valid.1.1.2

theorem checkFlatX86_frame (ok : checkFlatX86 v m = true) (eq : flatLayout v m = some l)
    (hf : f ∈ l.funcs) :
    V5.frameOK .x86_64 f.native.frame = true ∧ Flat.stackNeed f.native < 2^31 := by
  obtain ⟨frame, size⟩ := checkFlatX86_page ok eq hf
  exact ⟨frame, Nat.lt_of_le_of_lt size (by decide)⟩

theorem checkFlatX86_site (ok : checkFlatX86 v m = true) (eq : flatLayout v m = some l)
    (hf : f ∈ l.funcs) (hs : s ∈ f.sites) : Flat.Certified v l f s :=
  Flat.checkSites_sound (Bool.and_eq_true_iff.mp ((checkFlatX86_checked ok eq).2.2 f hf)).2 hs

theorem checkFlatX86_at (ok : checkFlatX86 v m = true) (eq : flatLayout v m = some l)
    (hf : f ∈ l.funcs) (hs : s ∈ f.sites) (hi : Flat.resolve v l f s = some i) :
    RuntimeWP.At v s.off s.len i := by
  obtain ⟨j, e, ins, _⟩ := checkFlatX86_site ok eq hf hs
  rw [hi] at e
  cases e
  exact ins

end LambekX86Proof

namespace LambekX86Proof.Flat.Tests
open LambekBackend LambekSpec

def image (prog : Prog) (opt : Bool) : Option (ElfView × MSSAProg) := do
  let art ← (compileNative .x86_64 prog [] opt).toOption
  let p := art.phys
  let fs ← (p.funcs.mapM Phys.xfunc).toOption
  let ss := p.statics.map fun s => PhysStatic.mk s.id s.align s.bytes s.relocs
  let elf ← (LambekOracles.emitNativeProg (p.startup.getD p.main) ss fs).toOption
  return (← checkElfLayout (elf.data.toList.map UInt8.toBitVec), art.allocated)

/-- Require mutation of an actual file byte and a successful reparse. -/
private def rejects (v : ElfView) (m : MSSAProg) (atByte : Nat) (mask := 1#8) : Bool :=
  v.elfBytes[atByte]?.any fun b =>
    (checkElfLayout (v.elfBytes.set atByte (b ^^^ mask))).any fun bad => !checkFlatX86 bad m

-- Exercise a real sret entry caller and signed table-relative entries together.
private def tableProg : Prog :=
  let arms := (List.range 4).map fun i =>
    Expr.step (.pure (.const .u64 (UInt64.ofNat (31+i))) [] (i+1))
      (.ret (List.replicate 9 (i+1)) [] {})
  let f : Func := { id := 0, paramVals := [], paramCaps := [], retCaps := []
                    retVals := List.replicate 9 (.bits (.int .u64))
                    numVals := 5, numCaps := 1, numPacks := 0
                    body := .step (.pure (.const .u64 2) [] 0) (.branch (.brSwitch 0 3) arms) }
  { funcs := [f], main := 0, schema := [], packs := [], sigs := [], externs := [], statics := [] }

#guard (image tableProg false).any fun (v,m) =>
  checkFlatX86 v m && (flatLayout v m).any fun l =>
    l.funcs.length == 2 && l.tables.length == 1 && l.roBytes.length == 12 &&
    rejects v m l.roOff && rejects v m (v.entryOff + l.mainOff)

-- Decrease PT_LOAD.p_align from 8192 to 4096 without changing the text
-- or static data. The load bias may then invalidate the declared alignment.
#guard (image {tableProg with statics := [⟨0,8192,.bits (.int .u8),[1],[]⟩]} false).any
  fun (v,m) => checkFlatX86 v m && v.elfBytes[113]? == some 0x20 &&
    (checkElfLayout (v.elfBytes.set 113 0x10)).any fun bad => !biasOK bad m && !checkFlatX86 bad m

-- A bare caller expects the two results in memory. The old validator
-- accepted this ELF even though RAX contained 31 and the first result was 42.
private def bareMain : Prog :=
  let f : Func := { id := 0, cc := .bare, paramVals := [], paramCaps := [], retCaps := []
                    retVals := List.replicate 2 (.bits (.int .u64))
                    numVals := 2, numCaps := 1, numPacks := 0
                    body := .step (.pure (.const .u64 31) [] 0)
                      (.step (.pure (.const .u64 42) [] 1) (.ret [1,0] [] {})) }
  { tableProg with funcs := [f] }

#guard (image bareMain false).any fun (v,m) =>
  m.arch == .x86_64 && m.externs.isEmpty && checkAlloc m && verifySW m &&
    (flatLayout v m).any (checkLayout v) && !checkFlatX86 v m

-- RawStart fixes all feature bits to false. A real CPUID probe can
-- observe AVX2 and thus select the opposite observable return value.
private def featureMain : Prog :=
  let f : Func := { id := 0, paramVals := [], paramCaps := [], retCaps := []
                    retVals := [.bits (.int .u64)]
                    numVals := 2, numCaps := 2, numPacks := 0
                    body := .branch (.brHasFeat .avx2 1) [
                      .step (.ghost (.dropImm 1)) <|
                        .step (.pure (.const .u64 7) [] 0) (.ret [0] [] {}),
                      .step (.pure (.const .u64 9) [] 1) (.ret [1] [] {})] }
  { tableProg with funcs := [f] }

#guard (image featureMain false).any fun (v,m) =>
  checkEntry m && checkAlloc m && verifySW m && !checkFlatX86 v m

-- Reject bogus divConst multipliers, dynamic roLoad remats, and indirect tailCall ABI mismatches.
#guard !divConstValid 2 0 0 false
#guard !immutableRemat (.roLoad .u64 (.stackSlot 0 0))
#guard !immutableRemat (.roLoad .u64 (.ripStatic 0 0))
#guard
  let abi8 := callABI .x86_64 .fast [] (List.replicate 8 .gpr)
  let abi1 := callABI .x86_64 .fast [] [.gpr]
  let f0 : MSSAFunc := { id := 0, cc := .fast, abi := abi8, params := [], classes := #[some .gpr]
                         numVals := 1, depRegs := [], body := .step (.fnAddr 1 0) (.tailCall (.indirect 0) [] abi8)
                         spilledExpr := .trap, roRemat := [], alloc := [(0, .reg (.x86Gpr .rax))] }
  let f1 : MSSAFunc := { id := 1, cc := .fast, abi := abi1, params := [], classes := #[some .gpr]
                         numVals := 1, depRegs := [], body := .step (.movImm 42 0) (.ret [0] abi1)
                         spilledExpr := .trap, roRemat := [], alloc := [(0, .reg (.x86Gpr .rax))] }
  !checkScalarMSSA ⟨.x86_64, [f0, f1], [], [], 0, []⟩

-- Reject shadowed join IDs (Lower resolves lexically; MSSASem updates joins dynamically).
#guard
  let abi := callABI .x86_64 .fast [] [.gpr]
  let body := MSSAExpr.jp 0 [] (.step (.movImm 11 0) (.ret [0] abi))
    (.jp 1 [] (.jmp 0 []) (.jp 0 [] (.step (.movImm 22 1) (.ret [1] abi)) (.jmp 1 [])))
  let f : MSSAFunc := { id := 0, cc := .fast, abi, params := [], classes := #[some .gpr, some .gpr]
                        numVals := 2, depRegs := [], body, spilledExpr := body, roRemat := []
                        alloc := [(0, .reg (.x86Gpr .rax)), (1, .reg (.x86Gpr .rax))] }
  !checkScalarMSSA ⟨.x86_64, [f], [], [], 0, []⟩

-- Reject non-power-of-two stackAlloc alignment (would be masked by max-merging with align 4).
#guard
  let abi := callABI .x86_64 .fast [] [.gpr]
  let body := MSSAExpr.step (.stackAlloc 0 4 4 0) <| .step (.stackFree 0) <|
    .step (.stackAlloc 0 4 3 1) <| .step (.stackFree 0) <| .step (.movImm 0 2) (.ret [2] abi)
  let f : MSSAFunc := { id := 0, cc := .fast, abi, params := [], classes := Array.replicate 3 (some .gpr)
                        numVals := 3, depRegs := [], body, spilledExpr := body, roRemat := []
                        alloc := [(0, .reg (.x86Gpr .rax)), (1, .reg (.x86Gpr .rax)), (2, .reg (.x86Gpr .rax))] }
  !checkScalarMSSA ⟨.x86_64, [f], [], [], 0, []⟩

-- Reject wide vector instructions in unreachable arms (would set usesAvx2 and run foldSlotCopies).
#guard
  let abi := callABI .x86_64 .fast [] [.gpr]
  let body := MSSAExpr.branch .always [
    .step (.movImm 42 0) (.ret [0] abi),
    .step (.movImm 1 1) (.step (.storeVec .v256 (.baseDisp 1 0) 1 ⟨1,1,.system,false⟩) .trap)]
  let f : MSSAFunc := { id := 0, cc := .fast, abi, params := [], classes := #[some .gpr, some .gpr]
                        numVals := 2, depRegs := [], body, spilledExpr := body, roRemat := []
                        alloc := [(0, .reg (.x86Gpr .rax)), (1, .reg (.x86Gpr .rax))] }
  !checkScalarMSSA ⟨.x86_64, [f], [], [], 0, []⟩

end LambekX86Proof.Flat.Tests
