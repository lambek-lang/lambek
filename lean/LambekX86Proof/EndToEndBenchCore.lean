import LambekX86Proof.EndToEnd

namespace LambekX86Proof.EndToEndBench
open LambekSpec LambekBackend LambekProof
open _root_.X86 _root_.X86.User _root_.X86.User.Linux

-- Chunks are hexadecimal naturals in file order. An explicit width preserves
-- leading zeroes, including alignment padding between ELF segments.
def bytes (width word : Nat) (tail : List Byte) : List Byte :=
  Nat.rec (motive := fun _ => List Byte) tail
    (fun i xs => BitVec.ofNat 8 (Nat.shiftRight word (Nat.mul 8 i)) :: xs) width

-- Explicit snapshots of the two Linux layouts. The equality checked below
-- includes every byte and the PT_LOAD ranges.
deriving instance DecidableEq for ElfView

def expected (elf : List Byte) (stop : Nat) : ElfView :=
  if elf[16]? == some 2 then
    ⟨false,0x400000,288,elf.take stop,some (4096,0x401000,(elf.drop 4096).take 8),0x402000,stop,elf⟩
  else ⟨true,0,288,elf.take stop,none,4096,stop,elf⟩

private def machine (q : Prog) : Except String MSSAProg := do
  let s ← selectProg .x86_64 q
  let r := eraseProg (scheduleProg s false)
  return {r with funcs := ← r.funcs.mapM (allocateFunc r.arch)}

def machineOK (q : Prog) := (machine q).toOption.any fun m =>
  checkMach q m && mssaNoTrap m && (m.arch == .x86_64 && m.externs.isEmpty &&
      checkAlloc m && verifySW m && Flat.checkEntry m && Flat.checkScalarMSSA m)

-- Portability already determines the decoder result at the baseline dialect.
-- Reuse that round trip instead of reducing the x86 decoder at every site.
private def portable (bs : List Byte) (i : _root_.X86.Instr) :=
  (scalarFeatures i).all Flat.dialect.cpu.has && RuntimeWP.matchesEncoding bs i && scalarOp i

private theorem portable_eq (bs : List Byte) : portable bs = Flat.checkBytes bs := by
  funext i
  apply Bool.eq_iff_iff.mpr
  constructor
  · intro ok
    simp only [portable, Bool.and_eq_true] at ok
    obtain ⟨⟨supports, enc⟩, op⟩ := ok
    have dec := _root_.X86.portableEncodingsDecode _ _ _ _
      (_root_.X86.Encode.extends_baseline supports) (RuntimeWP.matchesEncoding_iff.mp enc)
    simp [Flat.checkBytes, Flat.decode, dec, supports, enc, op]
  · simp only [Flat.checkBytes, portable, Bool.and_eq_true]
    exact fun ⟨⟨⟨_, a⟩, b⟩, c⟩ => ⟨⟨a, b⟩, c⟩

-- Expose each check separately so that the kernel can replay bounded
-- slices without retaining the decoder reductions for an entire function.
open Flat in
private def sites (v : ElfView) (l : FlatLayout) (f : FlatFunc) :
    Nat → List Byte → List FlatSite → List Bool
  | pos, _, [] => [pos == f.stop]
  | pos, rest, s :: ss =>
    let bs := rest.take s.len
    (pos == s.off && bs.length == s.len && (resolve v l f s).any (portable bs)) ::
      sites v l f (pos + s.len) (rest.drop s.len) ss

private theorem allSites (v l f pos bs ss) :
    (sites v l f pos bs ss).all id = Flat.checkSites v l f pos bs ss := by
  induction ss generalizing pos bs <;> simp [sites,Flat.checkSites, portable_eq, *]

def tests (q : Prog) (v : ElfView) : List Bool :=
  match (machine q).toOption.bind (flatLayout v) with
  | none => [false]
  | some l => (l.mainOff == 1417 && decide (v.roRange = l.roRange)) ::
    l.funcs.flatMap fun f => Flat.frameOK f.native ::
      sites v l f f.start (v.textBytes.drop (v.entryOff + f.start)) f.sites

theorem cut (xs : List Bool) (n : Nat) (a : (xs.take n).all id = true)
    (b : (xs.drop n).all id = true) : xs.all id = true := by
  simpa only [List.take_append_drop] using
    (show (xs.take n ++ xs.drop n).all id = true by rw [List.all_append,a,b]; rfl)

def Validated (q : Prog) (elf : List Byte) :=
  entryOK q = true ∧ ∃ m v, checkMach q m [] = true ∧
    mssaNoTrap m = true ∧ checkElfLayout elf = some v ∧ checkFlatX86 v m = true

theorem checked {q elf stop}
    (port : entryOK q = true) (mach : machineOK q = true)
    (layout : checkElfLayout elf = some (expected elf stop)) (user : (tests q (expected elf stop)).all id = true)
    (rt : RuntimeWP.checkStubs (expected elf stop) 1417 = true) : Validated q elf := by
  unfold machineOK at mach
  obtain ⟨m,hm,ok⟩ := (Option.any_eq_true _ _).mp mach
  unfold tests at user
  rw [hm,Option.bind_some] at user
  cases hl : flatLayout (expected elf stop) m with
  | none => rw [hl] at user; contradiction
  | some l =>
    rw [hl] at user
    simp only [List.all_cons,id_eq,List.all_flatMap,allSites,Bool.and_eq_true,beq_iff_eq,
      decide_eq_true_eq] at user
    obtain ⟨⟨main,ro⟩,fs⟩ := user
    obtain ⟨ab,rest⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp ab
    refine ⟨port,m,_,a,b,layout,Bool.and_eq_true_iff.mpr ⟨rest,?_⟩⟩
    simp only [hl,Option.any_some,Flat.checkLayout,main,ro,rt,decide_true,Bool.true_and]
    exact fs

open RuntimeWP in
theorem splitCode (v : ElfView) (off : Nat) (s : Script) (n : Nat)
    (first : checkScript v off (s.take n) = true)
    (rest : checkScript v (off + ((s.take n).map Prod.fst).sum) (s.drop n) = true) :
    checkScript v off s = true := by
  have both := checkScript_append.mpr ⟨first,rest⟩
  rwa [List.take_append_drop] at both

-- Each cut is checked independently. Zero cuts replays all sites together
-- when the portable-encoding lemma already makes that affordable.
scoped macro "slices " size:num count:num : tactic => do
  let mut t ← `(tactic| decide +kernel)
  for _ in [:count.getNat] do
    t ← `(tactic| (apply cut _ $size; · decide +kernel
                   $t:tactic))
  return t

scoped macro "replaySmall " stop:num size:num count:num " using " rt:term : tactic =>
  `(tactic| (
    refine checked (stop := $stop) ?_ ?_ ?_ ?_ $rt
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · slices $size $count))

-- Raw selection verifies the source before producing a candidate.
theorem inputOK {p : Prog} {elf} (ok : compileNativeElfRaw p [] = .ok elf) :
    verifyProg p = .ok () := by
  unfold compileNativeElfRaw at ok
  iterate 2 split at ok <;> try contradiction
  rename_i m bs hc
  unfold certifiedCandidate selectProg at hc
  cases hw : (p.wordWidth == ArchId.x86_64.wordWidth) <;> rw [hw] at hc
  · contradiction
  cases hv : verifyProg p <;> first | rfl | rw [hv] at hc; contradiction

variable {ω : Type} {W : World interface ω} {e h launch}
  (ready : ReadyHost e h .any launch W) (stdout : 1 ∈ launch.descriptors)

def Parity (p : Prog) (elf : List Byte) (h : Host) (launch : Launch) (W : World interface ω) :=
  (∃ s, Start h W (.ofList elf) launch s) ∧
  ∀ s, Start h W (.ofList elf) launch s → Partial x86Isa h.config (kernel .any .alone) W s
    (fun _ => MatchesOrResourceAbort p)

def Source (p : Prog) := verifyProg p = .ok () ∧ Solo.Program p ∧ p.hasExtern = false

theorem verified {p : Prog} (ok : (verifyProg p).isOk = true) : verifyProg p = .ok () := by
  cases h : verifyProg p <;> rw [h] at ok <;> first | contradiction | rfl

scoped macro "sourceOK" : tactic => `(tactic| (
  refine ⟨verified ?_,⟨?_,?_⟩,?_⟩ <;> decide +kernel))

include ready stdout
variable {p q : Prog} {elf : List Byte}

theorem raw (src : Source p) (ok : Validated p elf) : Parity p elf h launch W := by
  obtain ⟨entry,_,_,mach,traps,layout,flat⟩ := ok
  exact verify_concrete_elf_raw_plain_partial ready stdout src.1 src.2.1 src.2.2 entry mach traps layout flat

theorem opt (src : Source p) (ov : RawNoOverflow p) (eq : Passes.fullOptProg p = q)
    (ok : Validated q elf) : Parity p elf h launch W := by
  subst q
  obtain ⟨entry,_,_,mach,traps,layout,flat⟩ := ok
  exact verify_concrete_elf_plain_partial ready stdout src.1 src.2.1 src.2.2 ov
    (entryOK_fullOptProg.mpr entry) mach traps layout flat

theorem rawOutput (src : Source p) (ok : compileNativeElfRaw p [] = .ok elf) :
    Parity p elf h launch W := by
  obtain ⟨entry,_,_,mach,traps,layout,flat⟩ := compileNativeElfRaw_checks ok
  exact verify_concrete_elf_raw_plain_partial ready stdout src.1 src.2.1 src.2.2 entry mach traps layout flat

theorem optOutput (src : Source p) (ov : RawNoOverflow p)
    (ok : compileNativeElfCertified p [] = .ok elf) : Parity p elf h launch W :=
  lambek_native_elf_plain_partial ready stdout src.1 src.2.1 src.2.2 ov ok

end LambekX86Proof.EndToEndBench
