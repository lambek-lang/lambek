import LambekBackend.ArchSpec
import LambekBackend.AArch64Spec
import LambekBackend.Thumb2Spec
import LambekBackend.RV32Spec
import LambekBackend.Arm32Spec

/-! Bank-local allocation identities and the native, flattened call boundary. -/
namespace LambekBackend
open LambekSpec

inductive A64Vec where
  | v0 | v1 | v2 | v3 | v4 | v5 | v6 | v7
  | v8 | v9 | v10 | v11 | v12 | v13 | v14 | v15
  | v16 | v17 | v18 | v19 | v20 | v21 | v22 | v23
  | v24 | v25 | v26 | v27 | v28 | v29 | v30 | v31
deriving DecidableEq, Repr

namespace A64Vec

def encoding : A64Vec → Nat
  | .v0 => 0 | .v1 => 1 | .v2 => 2 | .v3 => 3
  | .v4 => 4 | .v5 => 5 | .v6 => 6 | .v7 => 7
  | .v8 => 8 | .v9 => 9 | .v10 => 10 | .v11 => 11
  | .v12 => 12 | .v13 => 13 | .v14 => 14 | .v15 => 15
  | .v16 => 16 | .v17 => 17 | .v18 => 18 | .v19 => 19
  | .v20 => 20 | .v21 => 21 | .v22 => 22 | .v23 => 23
  | .v24 => 24 | .v25 => 25 | .v26 => 26 | .v27 => 27
  | .v28 => 28 | .v29 => 29 | .v30 => 30 | .v31 => 31

def ofEncoding : Nat → Option A64Vec
  | 0 => some .v0 | 1 => some .v1 | 2 => some .v2 | 3 => some .v3
  | 4 => some .v4 | 5 => some .v5 | 6 => some .v6 | 7 => some .v7
  | 8 => some .v8 | 9 => some .v9 | 10 => some .v10 | 11 => some .v11
  | 12 => some .v12 | 13 => some .v13 | 14 => some .v14 | 15 => some .v15
  | 16 => some .v16 | 17 => some .v17 | 18 => some .v18 | 19 => some .v19
  | 20 => some .v20 | 21 => some .v21 | 22 => some .v22 | 23 => some .v23
  | 24 => some .v24 | 25 => some .v25 | 26 => some .v26 | 27 => some .v27
  | 28 => some .v28 | 29 => some .v29 | 30 => some .v30 | 31 => some .v31
  | _ => none

theorem encoding_lt (r : A64Vec) : r.encoding < 32 := by cases r <;> decide

theorem ofEncoding_encoding (r : A64Vec) : ofEncoding r.encoding = some r := by
  cases r <;> rfl

theorem encoding_injective {a b : A64Vec} (h : a.encoding = b.encoding) : a = b := by
  have eq := congrArg ofEncoding h
  rw [ofEncoding_encoding, ofEncoding_encoding] at eq
  exact Option.some.inj eq

end A64Vec

inductive NativeReg where
  | x86Gpr (r : X86Reg)
  | x86Vec (r : X86Xmm)
  | a64Gpr (r : A64Reg)
  | a64Vec (r : A64Vec)
  | t2Gpr (r : T2ValReg)
  | rv32Gpr (r : RV32Reg)
  | a32Gpr (r : Arm32ValReg)
deriving DecidableEq, Repr

def NativeReg.arch : NativeReg → ArchId
  | .x86Gpr _ | .x86Vec _ => .x86_64
  | .a64Gpr _ | .a64Vec _ => .aarch64
  | .t2Gpr _ => .thumbv8m
  | .rv32Gpr _ => .riscv32
  | .a32Gpr _ => .armv6

def NativeReg.bank : NativeReg → RegBank
  | .x86Gpr _ | .a64Gpr _ | .t2Gpr _ | .rv32Gpr _ | .a32Gpr _ => .gpr
  | .x86Vec _ | .a64Vec _ => .vec

def NativeReg.encoding : NativeReg → Nat
  | .x86Gpr r => r.encoding
  | .x86Vec r => r.encoding
  | .a64Gpr r => r.encoding
  | .a64Vec r => r.encoding
  | .t2Gpr r => r.encoding
  | .rv32Gpr r => r.encoding
  | .a32Gpr r => r.encoding

def ArchId.decodeNativeReg (arch : ArchId) (bank : RegBank) (n : Nat) : Option NativeReg :=
  match arch, bank with
  | .x86_64, .gpr => (X86Reg.ofEncoding n).map .x86Gpr
  | .x86_64, .vec => (X86Xmm.ofEncoding n).map .x86Vec
  | .aarch64, .gpr => (A64Reg.ofEncoding n).map .a64Gpr
  | .aarch64, .vec => (A64Vec.ofEncoding n).map .a64Vec
  | .thumbv8m, .gpr => (T2ValReg.ofEncoding n).map .t2Gpr
  | .riscv32, .gpr => (RV32Reg.ofEncoding n).map .rv32Gpr
  | .armv6, .gpr => (Arm32ValReg.ofEncoding n).map .a32Gpr
  | .armv6, .vec | .thumbv8m, .vec | .riscv32, .vec => none

theorem decodeNativeReg_encoding (r : NativeReg) :
    r.arch.decodeNativeReg r.bank r.encoding = some r := by
  cases r <;> simp only [NativeReg.arch, NativeReg.bank, NativeReg.encoding,
    ArchId.decodeNativeReg, X86Reg.ofEncoding_encoding, X86Xmm.ofEncoding_encoding,
    A64Reg.ofEncoding_encoding, A64Vec.ofEncoding_encoding, T2ValReg.ofEncoding_encoding,
    RV32Reg.ofEncoding_encoding, Arm32ValReg.ofEncoding_encoding, Option.map_some]

def isaFeatBit : IsaFeat → Nat
  | .cx16 => 0 | .avx2 => 1 | .fma3 => 2 | .avx512 => 3 | .neon => 4
  | .ssse3 => 5 | .pclmul => 6 | .vpclmul => 7 | .vnni => 8 | .popcnt => 9

/-- AArch64, A32 and Thumb SP have no allocation identity. -/
inductive StackReg where
  | reg (r : NativeReg)
  | sp
deriving DecidableEq, Repr

structure TargetABI where
  stackReg : StackReg
  frameReg : NativeReg
  linkReg : Option NativeReg
  scratchGprs : List NativeReg
  sretReg : NativeReg
  allocGprs : List NativeReg
  allocVecs : List NativeReg
  argGprs : List NativeReg
  argVecs : List NativeReg
  retGprs : List NativeReg
  retVecs : List NativeReg
  calleeSavedGprs : List NativeReg
  callerSavedGprs : List NativeReg
  calleeSavedVecs : List NativeReg
  callerSavedVecs : List NativeReg
  /-- AAPCS64 preserves only D8–D15. Save the low halves when writing
  these registers. All full Q registers are volatile across C calls. -/
  preserveLow64 : List NativeReg
  stackAlign : Nat
deriving Repr

def TargetABI.calleeSaved (a : TargetABI) := a.calleeSavedGprs ++ a.calleeSavedVecs
def TargetABI.callerSaved (a : TargetABI) := a.callerSavedGprs ++ a.callerSavedVecs

private def a64Vectors : List A64Vec :=
  [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8, .v9, .v10, .v11, .v12, .v13, .v14, .v15,
   .v16, .v17, .v18, .v19, .v20, .v21, .v22, .v23, .v24, .v25, .v26, .v27, .v28, .v29, .v30, .v31]

/-- Reserve RBP and R10 (indirect result pointer) even in leaf frames (12 GPRs),
keeping all 6 SysV argument GPRs free even under sret so tail-call stack budgets
match Verify.stackArgs identically across targets of the same width. Reserve IP0/IP1
for veneers, X8 for indirect results and X18 for the platform on AArch64 (25 GPRs).
X30 must be saved by a non-leaf callee before BL overwrites the incoming link. -/
def targetABI (arch : ArchId) (cc : CallConv) : TargetABI :=
  match arch with
  | .x86_64 =>
    { stackReg := .reg (.x86Gpr x86StackPointer)
      frameReg := .x86Gpr x86FramePointer
      linkReg := none
      scratchGprs := [.x86Gpr x86ScratchGpr]
      sretReg := .x86Gpr .r10
      allocGprs := ([.rax, .rcx, .rdx, .rsi, .rdi, .r8, .r9, .rbx,
                     .r12, .r13, .r14, .r15] : List X86Reg).map .x86Gpr
      allocVecs := (x86CallerSavedXmms cc).map .x86Vec
      argGprs := (x86ArgGprs cc).map .x86Gpr
      argVecs := (x86ArgXmms cc).map .x86Vec
      retGprs := (if cc == .fast then [.rax, .rdx, .rcx, .rsi, .rdi, .r8, .r9]
                  else x86RetGprs cc).map .x86Gpr
      retVecs := (if cc == .fast then [.xmm0, .xmm1, .xmm2, .xmm3]
                  else x86RetXmms cc).map .x86Vec
      calleeSavedGprs := (x86CalleeSavedGprs cc).map .x86Gpr
      callerSavedGprs := (x86CallerSavedGprs cc).map .x86Gpr
      calleeSavedVecs := []
      callerSavedVecs := (x86CallerSavedXmms cc).map .x86Vec
      preserveLow64 := []
      stackAlign := arch.stackAlign }
  | .aarch64 =>
    let args := if cc = .bare then [] else a64ArgRegs.map NativeReg.a64Gpr
    let vecs := a64Vectors.map NativeReg.a64Vec
    { stackReg := .sp
      frameReg := .a64Gpr a64FramePointer
      linkReg := some (.a64Gpr a64LinkReg)
      scratchGprs := [.a64Gpr .x16, .a64Gpr .x17]
      sretReg := .a64Gpr .x8
      allocGprs := (a64ArgRegs ++ [A64Reg.x9, .x10, .x11, .x12, .x13, .x14, .x15] ++
        a64CalleeSaved).map .a64Gpr
      allocVecs := vecs
      argGprs := args
      argVecs := if cc = .bare then [] else vecs.take 8
      retGprs := args
      retVecs := if cc = .bare then [] else vecs.take 4
      calleeSavedGprs := (a64CalleeSaved ++ [A64Reg.x29, .x30]).map .a64Gpr
      callerSavedGprs := (a64ArgRegs ++ [A64Reg.x8, .x9, .x10, .x11, .x12, .x13, .x14,
        .x15, .x16, .x17]).map .a64Gpr
      calleeSavedVecs := []
      callerSavedVecs := vecs
      preserveLow64 := (vecs.drop 8).take 8
      stackAlign := arch.stackAlign }
  | .thumbv8m =>
    let args : List T2ValReg := [.r0,.r1,.r2,.r3]
    let saved : List T2ValReg := [.r4,.r5,.r6,.r7,.r8,.r9,.r10]
    let ports := if cc == .bare then [] else args.map NativeReg.t2Gpr
    { stackReg := .sp
      frameReg := .t2Gpr .r7
      linkReg := none
      scratchGprs := [.t2Gpr .r12]
      sretReg := .t2Gpr .r11
      allocGprs := (args ++ [T2ValReg.r4,.r5,.r6,.r8,.r9,.r10]).map .t2Gpr
      allocVecs := []
      argGprs := ports
      argVecs := []
      retGprs := if cc == CallConv.sysv then ports.take 2 else ports
      retVecs := []
      calleeSavedGprs := (saved ++ (if cc == CallConv.sysv then [T2ValReg.r11] else [])).map .t2Gpr
      callerSavedGprs := (args ++ [T2ValReg.r12] ++ (if cc == CallConv.sysv then [] else [T2ValReg.r11])).map .t2Gpr
      calleeSavedVecs := []
      callerSavedVecs := []
      preserveLow64 := []
      stackAlign := arch.stackAlign }
  | .armv6 =>
    let args : List Arm32ValReg := [.r0,.r1,.r2,.r3]
    let saved : List Arm32ValReg := [.r4,.r5,.r6,.r7,.r8,.r9,.r11]
    let ports := if cc == .bare then [] else args.map NativeReg.a32Gpr
    { stackReg := .sp
      frameReg := .a32Gpr .r11
      linkReg := none
      scratchGprs := [.a32Gpr .r12]
      sretReg := .a32Gpr .r10
      allocGprs := (args ++ [Arm32ValReg.r4,.r5,.r6,.r7,.r8,.r9]).map .a32Gpr
      allocVecs := []
      argGprs := ports
      argVecs := []
      retGprs := if cc == CallConv.sysv then ports.take 2 else ports
      retVecs := []
      calleeSavedGprs := (saved ++ (if cc == CallConv.sysv then [Arm32ValReg.r10] else [])).map .a32Gpr
      callerSavedGprs := (args ++ [Arm32ValReg.r12] ++ (if cc == CallConv.sysv then [] else [Arm32ValReg.r10])).map .a32Gpr
      calleeSavedVecs := []
      callerSavedVecs := []
      preserveLow64 := []
      stackAlign := arch.stackAlign }
  | .riscv32 =>
    let args : List RV32Reg := [.a0,.a1,.a2,.a3,.a4,.a5,.a6,.a7]
    let temps : List RV32Reg := [.t3,.t4,.t5,.t6]
    let saved : List RV32Reg := [.s1,.s2,.s3,.s4,.s5,.s6,.s7,.s8,.s9,.s10,.s11]
    let ports := if cc == .bare then [] else args.map NativeReg.rv32Gpr
    { stackReg := .reg (.rv32Gpr .sp)
      frameReg := .rv32Gpr .s0
      linkReg := some (.rv32Gpr .ra)
      scratchGprs := [.rv32Gpr .t0,.rv32Gpr .t1]
      sretReg := .rv32Gpr .t2
      allocGprs := (args ++ temps ++ saved).map .rv32Gpr
      allocVecs := []
      argGprs := ports
      argVecs := []
      retGprs := if cc == CallConv.sysv then ports.take 2 else ports
      retVecs := []
      calleeSavedGprs := ([RV32Reg.s0] ++ saved ++ [RV32Reg.ra]).map .rv32Gpr
      callerSavedGprs := (args ++ [RV32Reg.t0,.t1,.t2] ++ temps).map .rv32Gpr
      calleeSavedVecs := []
      callerSavedVecs := []
      preserveLow64 := []
      stackAlign := arch.stackAlign }

theorem savesAux_eq_calleeSaved (arch : ArchId) (cc : CallConv) :
    arch.savesAux cc = (targetABI arch cc).calleeSavedGprs.contains (targetABI arch .fast).sretReg := by
  cases arch <;> cases cc <;> decide

theorem allocGprs_reserved (arch : ArchId) (cc : CallConv) :
    ∀ r ∈ (targetABI arch cc).allocGprs, StackReg.reg r ≠ (targetABI arch cc).stackReg ∧
      r ≠ (targetABI arch cc).frameReg ∧ r ≠ (targetABI arch cc).sretReg ∧
      r ∉ (targetABI arch cc).scratchGprs := by
  cases arch <;> cases cc <;> decide

theorem saved_disjoint (arch : ArchId) (cc : CallConv) :
    ∀ r ∈ (targetABI arch cc).calleeSaved, r ∉ (targetABI arch cc).callerSaved := by
  cases arch <;> cases cc <;> decide

/-- Physical storage and calling-convention class of a live machine value.
Every value occupies exactly one ABI slot (no splitting of wide vectors). -/
inductive VClass where
  | gpr
  | float
  | vec (w : SimdWidth)
deriving DecidableEq, Repr

def VClass.bank : VClass → RegBank
  | .gpr => .gpr
  | .float | .vec _ => .vec

def VClass.width : VClass → SimdWidth
  | .gpr | .float => .v128
  | .vec w => w

/-- Spill-slot storage size (always full vector register width for float/vec). -/
def VClass.bytes (ww : WordWidth) : VClass → Nat
  | .gpr => ww.byteWidth
  | .float => 16
  | .vec w => w.byteSize

/-- Outgoing stack-argument size and alignment, matching Verify.stackArgs. -/
def VClass.abiBytes (ww : WordWidth) : VClass → Nat
  | .gpr | .float => ww.byteWidth
  | .vec w => w.byteSize

inductive CallSlot where
  | reg (r : NativeReg) (cls : VClass := .gpr)
  | mem (offset : Nat) (cls : VClass)
deriving DecidableEq, Repr

def CallSlot.cls : CallSlot → VClass
  | .reg _ c | .mem _ c => c

def CallSlot.bank (s : CallSlot) : RegBank := s.cls.bank

/-- Memory is allocated monotonically, so the stronger ordered interval
relation suffices for disjointness. -/
def CallSlot.Separate (ww : WordWidth) : CallSlot → CallSlot → Prop
  | .reg x _, .reg y _ => x ≠ y
  | .mem i c, .mem j _ => i + c.abiBytes ww ≤ j
  | _, _ => True

inductive ReturnABI where
  | direct
  | sret (ptr : NativeReg)
  | bare
deriving DecidableEq, Repr

structure CallABI where
  args : List CallSlot
  rets : List CallSlot
  returnABI : ReturnABI
  stackBytes : Nat
  sretBytes : Nat
deriving DecidableEq, Repr

private def aligned (off a : Nat) := off + (a - off % a) % a

private def place (ww : WordWidth) (gs vs : List NativeReg) (off : Nat) :
    List VClass → List CallSlot × Nat
  | [] => ([], off)
  | c :: cs =>
    match c.bank, gs, vs with
    | .gpr, r :: rs, _ =>
      let tail := place ww rs vs off cs
      (.reg r c :: tail.1, tail.2)
    | .vec, _, r :: rs =>
      let tail := place ww gs rs off cs
      (.reg r c :: tail.1, tail.2)
    | _, _, _ =>
      let pos := aligned off (c.abiBytes ww)
      let tail := place ww gs vs (pos + c.abiBytes ww) cs
      (.mem pos c :: tail.1, tail.2)

private def indirect (arch : ArchId) (cc : CallConv) (rets : List VClass) : Bool :=
  match arch, cc with
  | .x86_64, .fast =>
    rets.countP (fun c => c.bank == .gpr) > 7 || rets.countP (fun c => c.bank == .vec) > 4
  | .x86_64, _ => rets.length > 2
  | .aarch64, _ =>
    rets.countP (fun c => c.bank == .gpr) > 8 || rets.countP (fun c => c.bank == .vec) > 4
  | .thumbv8m, _ | .riscv32, _ | .armv6, _ => rets.length > (targetABI arch cc).retGprs.length

/-- Raw outgoing budget before ABI stack alignment. Use the same argument
register floors as Verify.stackArgs, even when the target has more ports. -/
def TargetABI.stackArgBytes (a : TargetABI) (ww : WordWidth) (params : List VClass) : Nat :=
  (place ww (a.argGprs.take ww.argGprFloor) (a.argVecs.take ww.argVecFloor) 0 params).2

/-- Dedicated indirect result pointers leave ordinary argument registers free.
Reserve at least the common Verify.stackArgs budget for this word width,
then round the outgoing area to the target's stack alignment. -/
def callABI (arch : ArchId) (cc : CallConv) (params rets : List VClass) : CallABI :=
  let a := targetABI arch cc
  let ww := arch.wordWidth
  let hidden := cc != .bare && indirect arch cc rets
  let args := place ww a.argGprs a.argVecs 0 params
  let floor := a.stackArgBytes ww params
  let results := place ww (if hidden then [] else a.retGprs) (if hidden then [] else a.retVecs) 0 rets
  { args := args.1
    rets := results.1
    returnABI := if hidden then .sret a.sretReg else if cc = .bare then .bare else .direct
    stackBytes := aligned (if cc = .bare then max args.2 results.2 else max args.2 floor) a.stackAlign
    sretBytes := if hidden then results.2 else 0 }

theorem callABI_deterministic {arch : ArchId} {cc : CallConv} {ps rs : List VClass}
    {x y : CallABI} (hx : callABI arch cc ps rs = x) (hy : callABI arch cc ps rs = y) :
    x = y := hx.symm.trans hy

private def Available (pool : List NativeReg) (off : Nat) : CallSlot → Prop
  | .reg r _ => r ∈ pool
  | .mem i _ => off ≤ i

private structure Placed (ww : WordWidth) (pool : List NativeReg) (off : Nat) (slots : List CallSlot) : Prop where
  separate : slots.Pairwise (CallSlot.Separate ww)
  within : ∀ s ∈ slots, Available pool off s

private theorem Placed.reg {ww : WordWidth} {pool : List NativeReg} {off : Nat} {slots : List CallSlot}
    (h : Placed ww pool off slots) (r : NativeReg) (c : VClass) (fresh : r ∉ pool)
    {full : List NativeReg} (restore : ∀ x, x ∈ full ↔ x = r ∨ x ∈ pool) :
    Placed ww full off (.reg r c :: slots) := by
  constructor
  · refine .cons ?_ h.separate
    intro s hs
    cases s with
    | reg x _ => exact fun eq => fresh (eq.symm ▸ (h.within (.reg x _) hs : x ∈ pool))
    | mem _ _ => exact True.intro
  · intro s hs
    rcases List.mem_cons.mp hs with eq | tail
    · subst s
      exact (restore r).mpr (.inl rfl)
    · cases s with
      | reg x _ => exact (restore x).mpr (.inr (h.within _ tail))
      | mem _ _ => exact h.within _ tail

private theorem Placed.mem {ww : WordWidth} {pool : List NativeReg} {off : Nat} {slots : List CallSlot}
    (c : VClass) (h : Placed ww pool (aligned off (c.abiBytes ww) + c.abiBytes ww) slots) :
    Placed ww pool off (.mem (aligned off (c.abiBytes ww)) c :: slots) := by
  have le : off ≤ aligned off (c.abiBytes ww) := Nat.le_add_right _ _
  constructor
  · refine .cons ?_ h.separate
    intro s hs
    cases s with
    | reg _ _ => exact True.intro
    | mem _ _ => exact h.within _ hs
  · intro s hs
    rcases List.mem_cons.mp hs with eq | tail
    · subst s
      exact le
    · cases s with
      | reg _ _ => exact h.within _ tail
      | mem _ _ => exact Nat.le_trans (Nat.le_trans le (Nat.le_add_right _ _)) (h.within _ tail)

private theorem takeVec (gs vs : List NativeReg) (r : NativeReg)
    (nd : (gs ++ r :: vs).Nodup) : r ∉ gs ++ vs ∧ (gs ++ vs).Nodup := by
  induction gs with
  | nil => exact List.nodup_cons.mp nd
  | cons g gs ih =>
    obtain ⟨fresh, tail⟩ := List.nodup_cons.mp nd
    obtain ⟨nr, rest⟩ := ih tail
    have insert : ∀ x ∈ gs ++ vs, x ∈ gs ++ r :: vs := by
      intro x hx
      exact List.mem_append.mpr ((List.mem_append.mp hx).imp_right (List.Mem.tail _))
    refine ⟨?_, List.nodup_cons.mpr ⟨fun h => fresh (insert g h), rest⟩⟩
    intro hit
    rcases List.mem_cons.mp hit with eq | h
    · subst g
      exact fresh (List.mem_append.mpr (.inr (.head _)))
    · exact nr h

private theorem place_valid (ww : WordWidth) (cs : List VClass) (gs vs : List NativeReg) (off : Nat)
    (nd : (gs ++ vs).Nodup) : Placed ww (gs ++ vs) off (place ww gs vs off cs).1 := by
  induction cs generalizing gs vs off with
  | nil => exact ⟨.nil, fun s h => nomatch h⟩
  | cons c cs ih =>
    cases hb : c.bank with
    | gpr =>
      simp only [place, hb]
      cases gs with
      | nil => exact Placed.mem c (ih [] vs _ nd)
      | cons r rs =>
        have h := List.nodup_cons.mp (show (r :: (rs ++ vs)).Nodup from nd)
        exact (ih rs vs off h.2).reg r c h.1 (fun _ => List.mem_cons)
    | vec =>
      simp only [place, hb]
      cases vs with
      | nil => exact Placed.mem c (ih gs [] _ nd)
      | cons r rs =>
        obtain ⟨fresh, rest⟩ := takeVec gs rs r nd
        refine (ih gs rs off rest).reg r c fresh ?_
        intro x
        rw [List.mem_append, List.mem_cons, List.mem_append, ← or_assoc,
          or_comm (b := x = r), or_assoc]

private theorem pools (arch : ArchId) (cc : CallConv) (hidden : Bool) :
    let a := targetABI arch cc
    (a.argGprs ++ a.argVecs).Nodup ∧
    ((if hidden then [] else a.retGprs) ++ (if hidden then [] else a.retVecs)).Nodup ∧
    (hidden = true → a.sretReg ∉ a.argGprs ++ a.argVecs) := by
  cases arch <;> cases cc <;> cases hidden <;> decide

theorem callABI_nonoverlap (arch : ArchId) (cc : CallConv) (ps rs : List VClass) :
    let c := callABI arch cc ps rs
    c.args.Pairwise (CallSlot.Separate arch.wordWidth) ∧ c.rets.Pairwise (CallSlot.Separate arch.wordWidth) ∧
    ∀ ptr cls, c.returnABI = .sret ptr → CallSlot.reg ptr cls ∉ c.args := by
  let hidden := cc != .bare && indirect arch cc rs
  obtain ⟨ha, hr, hp⟩ := pools arch cc hidden
  have args := place_valid arch.wordWidth ps _ _ 0 ha
  refine ⟨args.separate, (place_valid arch.wordWidth rs _ _ 0 hr).separate, ?_⟩
  intro ptr cls eq mem
  change (if hidden then ReturnABI.sret (targetABI arch cc).sretReg
          else if cc = .bare then .bare else .direct) = .sret ptr at eq
  split at eq
  · next h =>
      cases eq
      exact hp h (args.within _ mem)
  · split at eq <;> contradiction

end LambekBackend
