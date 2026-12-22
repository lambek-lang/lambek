import LambekX86Proof.Base
import LambekOracles.Elf64
import X86Demo.ProofInfra.Proofs.Program

/-! The native image as seen by Linux. All addresses in the view are ELF
virtual addresses. Only the loader supplies the additive load bias. -/
namespace LambekX86Proof
open X86 X86.User X86.User.Linux

structure ElfView where
  isDyn : Bool
  baseVaddr : Nat
  entryOff : Nat
  textBytes : List Byte
  roRange : Option (Nat × Nat × List Byte)
  bssVaddr : Nat
  textEnd : Nat
  elfBytes : List Byte

namespace ElfView

def text (v : ElfView) : Elf.Segment :=
  ⟨v.baseVaddr, v.textEnd, 0, v.textEnd, true, false, true⟩

def ro (off addr size : Nat) : Elf.Segment :=
  ⟨addr, size, off, size, true, false, false⟩

/-- Four words for rt_feat_mask, rt_argc, rt_argv and rt_envp. -/
def bss (v : ElfView) : Elf.Segment :=
  ⟨v.bssVaddr, 32, 0, 0, true, true, false⟩

def segments (v : ElfView) : List Elf.Segment :=
  v.text :: (v.roRange.map fun (off, addr, bs) => ro off addr bs.length).toList ++ [v.bss]

/-- Facts about the actual file and the final mappings after Linux has
applied all program headers, including its page overlap rules. -/
structure Parsed (v : ElfView) (elf : List Byte) (e : Elf) : Prop where
  file : v.elfBytes = elf
  kind : e.kind = if v.isDyn then .dyn else .exec
  base : v.baseVaddr = if v.isDyn then 0 else 0x400000
  offset : v.entryOff = 288
  entry : e.entry = v.baseVaddr + v.entryOff
  inside : v.entryOff < v.textEnd
  static : e.interpreter = none
  nx : e.executableStack = false
  loads : e.segments = v.segments
  bytes : v.textBytes = elf.take v.textEnd
  size : v.textBytes.length = v.textEnd
  aligned : v.bssVaddr % pageBytes = 0
  afterText : v.baseVaddr + v.textEnd ≤ v.bssVaddr
  data : ∀ off addr bs, v.roRange = some (off, addr, bs) →
    bs = (elf.drop off).take bs.length ∧ 0 < bs.length ∧
    off % pageBytes = 0 ∧ addr % pageBytes = 0 ∧
    v.textEnd ≤ off ∧ v.baseVaddr + v.textEnd ≤ addr ∧ addr + bs.length ≤ v.bssVaddr

end ElfView

private structure Headers where
  rx : Elf.ProgramHeader
  ro : Option Elf.ProgramHeader
  rw : Elf.ProgramHeader
  stack : Elf.ProgramHeader

private def headers (f : File) : Option Headers :=
  (Elf.programHeaders f).bind fun
    | [t, b, s] => some ⟨t, none, b, s⟩
    | [t, r, b, s] => some ⟨t, some r, b, s⟩
    | _ => none

private def Headers.view (p : Headers) (elf : List Byte) (e : Elf) : ElfView :=
  let dyn := e.kind == .dyn
  let n := p.rx.segment.fileSize
  { isDyn := dyn, baseVaddr := if dyn then 0 else 0x400000
    entryOff := LambekOracles.NativeELF.codeOff
    textBytes := elf.take n, textEnd := n, elfBytes := elf
    roRange := p.ro.map fun h =>
      let r := h.segment
      (r.offset, r.addr, (elf.drop r.offset).take r.fileSize)
    bssVaddr := p.rw.segment.addr }

/-- Linux treats W as readable and ignores p_paddr. Check the original
flag word and physical field too, before accepting the normalized layout. -/
private def headerIs (f : File) (i : Nat) (h : Elf.ProgramHeader)
    (ty flags align : Nat) (g : Elf.Segment) : Bool :=
  let off := 64 + i * Elf.phentsize
  h.type == ty && h.alignment == align && h.segment == g &&
    f.uint (off + 4) 4 == flags && f.uint (off + 24) 8 == g.addr

private def Headers.native (p : Headers) (f : File) (v : ElfView) : Bool :=
  let a := p.rx.alignment
  let i := if p.ro.isSome then 2 else 1
  Elf.phoff f == 64 && f.uint 6 1 == 1 && f.uint 20 4 == 1 && f.uint 52 2 == 64 &&
  (if v.isDyn then decide (pageBytes ≤ a) && 2 ^ 63 % a == 0 else a == pageBytes) &&
  headerIs f 0 p.rx PT_LOAD 5 a v.text &&
  (p.ro.all fun h =>
    let r := h.segment
    headerIs f 1 h PT_LOAD 4 pageBytes (ElfView.ro r.offset r.addr r.fileSize) &&
      r.inFile f) &&
  headerIs f i p.rw PT_LOAD 6 pageBytes v.bss &&
  headerIs f (i + 1) p.stack PT_GNU_STACK 6 16 ⟨0, 0, 0, 0, true, true, false⟩

private def layoutOk (v : ElfView) (e : Elf) : Bool :=
  decide (e.entry = v.baseVaddr + v.entryOff ∧ v.entryOff < v.textEnd ∧
    e.interpreter = none ∧ e.executableStack = false ∧ e.segments = v.segments ∧
    v.textBytes.length = v.textEnd ∧ v.bssVaddr % pageBytes = 0 ∧
    v.baseVaddr + v.textEnd ≤ v.bssVaddr) &&
  v.roRange.all fun (off, addr, bs) =>
    decide (0 < bs.length ∧ off % pageBytes = 0 ∧ addr % pageBytes = 0 ∧
      v.textEnd ≤ off ∧ v.baseVaddr + v.textEnd ≤ addr ∧ addr + bs.length ≤ v.bssVaddr)

/-- The Linux parser checks the file bounds, mapping rules and address-space
budget. Also require precisely the native headers and unchanged load segments. -/
def checkElfLayout (elf : List Byte) : Option ElfView :=
  let f := File.ofList elf
  (Elf.parse f).bind fun e => (headers f).bind fun p =>
    let v := p.view elf e
    if p.native f v && layoutOk v e then some v else none

variable {elf : List Byte} {view : ElfView} {launch : Launch}

theorem checkElfLayout_parsed (ok : checkElfLayout elf = some view) :
    ∃ e, Elf.parse (.ofList elf) = some e ∧ view.Parsed elf e := by
  simp only [checkElfLayout, Option.bind_eq_some_iff, Option.ite_none_right_eq_some,
    Bool.and_eq_true, Option.some.injEq] at ok
  obtain ⟨e, parsed, p, _, ⟨_, layout⟩, rfl⟩ := ok
  obtain ⟨fields, data⟩ := Bool.and_eq_true_iff.mp layout
  obtain ⟨entry, inside, static, nx, loads, size, aligned, afterText⟩ := of_decide_eq_true fields
  refine ⟨e, parsed, rfl, ?_, rfl, rfl, entry, inside, static, nx, loads, rfl, size,
    aligned, afterText, ?_⟩
  · cases e with
    | mk k => cases k <;> rfl
  · intro off addr bs eq
    rw [eq] at data
    refine ⟨?_, of_decide_eq_true data⟩
    obtain ⟨h, _, eq'⟩ := Option.map_eq_some_iff.mp eq
    cases eq'
    simp

theorem checkElfLayout_loadable (ok : checkElfLayout elf = some view)
    (valid : launch.valid = true) : loadable (.ofList elf) launch = true := by
  obtain ⟨_, parsed, layout⟩ := checkElfLayout_parsed ok
  rw [loadable, parsed, valid]
  simp [layout.static]

/-! Live checks use a returning main, with and without static relocations. -/
private def smoke (ss : List LambekBackend.PhysStatic) (dyn hasRo : Bool) : Bool :=
  match LambekOracles.emitNativeProg 0 ss
      [(0, [((0, 0), 0)], [], { bytes := [0x31, 0xc0, 0xc3] })] with
  | .error _ => false
  | .ok buf => (checkElfLayout (buf.data.toList.map UInt8.toBitVec)).any fun v =>
      v.isDyn == dyn && v.roRange.isSome == hasRo && v.entryOff == 288 &&
      LinuxSyscalls.nativeBssSites.all fun (pos, slot) =>
        let field := v.entryOff + pos
        let disp := (File.ofList v.textBytes).uint field 4
        field + 4 ≤ v.textEnd && slot + 8 ≤ 32 &&
          v.baseVaddr + field + 4 + disp == v.bssVaddr + slot

#guard smoke [] true false
#guard smoke [⟨0, 8192, [1, 2, 3], []⟩] true true
#guard smoke [⟨0, 8, List.replicate 8 0, [.fnPtr 0 0]⟩] false true

/-! ## From mapped pages to bytes at the chosen load bias -/

variable {x : ProcessImage} {boot : Boot} {kind : AccessKind}

/-- Like ProcessImage.Valid.holds, retaining the bias on both lookups. -/
private theorem segmentPoints (l : x.Valid boot (.ofList elf) launch)
    (apart : x.pages.space.Apart) {g : Elf.Segment} {bs : List Byte}
    (member : g ∈ x.program.elf.segments) (readable : g.readable = true)
    (use : usable g.writable g.executable kind = true)
    (part : ∀ k b, bs[k]? = some b →
      k < g.memSize ∧ g.byte (.ofList elf) (g.addr + k) = b) :
    PointsTo x.pages.space x.pages.space.footprint x.contents kind
      (x.program.base + g.addr) bs := by
  refine ⟨fun k b atK => ?_⟩
  obtain ⟨within, value⟩ := part k b atK
  obtain ⟨_, mapped, held, _⟩ := l.segments g _ member (covers_offset within)
  rw [readable] at mapped
  rw [l.parsed.1] at held
  obtain ⟨a, found, allowed⟩ := ProcessImage.MappedAs.address (x := x)
    (la := x.program.base + (g.addr + k)) ⟨_, mapped⟩ apart use
  have promised : x.pages.space.get _ = _ := congrArg (Option.map _) mapped
  have read := AddressSpace.address_allowed (kind := .read) promised rfl
  cases AddressSpace.address_unique found read
  rw [Nat.add_assoc]
  exact ⟨_, found, held.trans value, allowed⟩

private theorem filePoints (l : x.Valid boot (.ofList elf) launch)
    (apart : x.pages.space.Apart) {addr off n : Nat} {exec : Bool} {bs : List Byte}
    (member : (⟨addr, n, off, n, true, false, exec⟩ : Elf.Segment) ∈ x.program.elf.segments)
    (use : usable false exec kind = true)
    (slice : bs = (elf.drop off).take n) :
    PointsTo x.pages.space x.pages.space.footprint x.contents kind
      (x.program.base + addr) bs := by
  refine segmentPoints l apart member rfl use fun k b atK => ?_
  rw [slice, List.getElem?_take, List.getElem?_drop] at atK
  split at atK <;> try contradiction
  rename_i within
  have ⟨bound, byte⟩ := List.getElem?_eq_some_iff.mp atK
  refine ⟨within, ?_⟩
  have pos : n ≠ 0 := by omega
  have shift : off + (addr + k) - addr = off + k := by omega
  simp [Elf.Segment.byte, pos, shift, File.get, File.ofList, bound,
    List.getD_eq_getElem?_getD, byte]

private theorem bssPoints (l : x.Valid boot (.ofList elf) launch)
    (apart : x.pages.space.Apart) (member : view.bss ∈ x.program.elf.segments)
    (use : usable true false kind = true) :
    PointsTo x.pages.space x.pages.space.footprint x.contents kind
      (x.program.base + view.bssVaddr) (List.replicate 32 0#8) := by
  refine segmentPoints l apart member rfl use fun k b atK => ?_
  obtain ⟨within, value⟩ := List.getElem?_eq_some_iff.mp atK
  simp only [List.length_replicate, List.getElem_replicate] at within value
  exact ⟨within, value⟩

/-- The final BSS byte is below the stack and belongs to a user page.
This also gives the strict canonical bound used by Fetches.inCode. -/
private theorem bssBounds (l : x.Valid boot (.ofList elf) launch)
    (member : view.bss ∈ x.program.elf.segments) :
    x.program.base + view.bssVaddr + 32 ≤ x.stackLow * pageBytes ∧
    x.program.base + view.bssVaddr + 32 < 2 ^ 47 := by
  obtain ⟨_, mapped, _, below⟩ := l.segments view.bss _ member
    (covers_offset (k := 31) (show 31 < 32 by decide))
  have low := l.low _ (Option.isSome_iff_exists.mpr ⟨_, mapped⟩)
  simp only [ElfView.bss, pageBytes, userPages] at low below ⊢
  omega

/-! ## The initial thread -/

/-- Mark the physical locations of text bytes once, in the initial space.
The resulting predicate stays fixed across later changes of address space. -/
def textFrames (space : AddressSpace) (start size : Nat) (a : U64) : Bool :=
  (space.loc .execute start size).contains a.toNat

theorem textFrames_iff {space : AddressSpace} {start size : Nat} {a : U64} :
    textFrames space start size a = true ↔
      ∃ k, k < size ∧ space.lookup .execute (start + k) = some a.toNat := by
  rw [textFrames, List.contains_iff_mem, AddressSpace.loc, List.mem_filterMap]
  constructor
  · rintro ⟨la, mem, found⟩
    obtain ⟨k, within, rfl⟩ := List.mem_range'.mp mem
    exact ⟨k, within, by simpa using found⟩
  · rintro ⟨k, within, found⟩
    exact ⟨_, List.mem_range'.mpr ⟨k, within, by simp⟩, found⟩

variable {ω : Type} {h : Host} {s : Closed interface State ω} {imgBase : Nat}

/-- Keep the actual process image available to subsequent proofs, including
the full stack guarantee and all Linux placement and allocation facts. -/
structure InitialImage (view : ElfView) (imgBase : Nat) (h : Host) (launch : Launch)
    (s : Closed interface State ω) (x : ProcessImage) : Prop where
  valid : x.Valid h.boot (.ofList view.elfBytes) launch
  parsed : view.Parsed view.elfBytes x.program.elf
  machine : s.machine = x.machine h.boot launch
  wellFormed : WellFormed s.machine
  bias : imgBase = x.program.base
  aligned : imgBase % pageBytes = 0
  fixed : view.isDyn = false → imgBase = 0
  noInterp : x.interpreter = none
  ready : s.threads.get 0 = .ready x.regs
  plain : Plain x.regs
  kernelPlain : 1 ∈ launch.descriptors → s.kernel.Plain 0
  rip : x.regs.rip = Bits.ofNat 64 (imgBase + view.baseVaddr + view.entryOff)
  rsp : x.rsp % 16 = 0
  stack : Stack.Initial (fun a => if a.toNat <ᵇ x.stackTop then x.byteAt a.toNat else none)
    (x.regs.gpr.get .rsp) launch.path launch.args launch.env x.auxv
  apart : s.kernel.space.Apart
  low : imgBase + view.baseVaddr + view.textBytes.length < 2 ^ 47
  belowStack : imgBase + view.bssVaddr + 32 ≤ x.stackLow * pageBytes
  bssLow : imgBase + view.bssVaddr + 32 < 2 ^ 47
  text : PointsTo s.kernel.space s.kernel.space.footprint s.mem.contents .execute
    (imgBase + view.baseVaddr) view.textBytes
  readText : PointsTo s.kernel.space s.kernel.space.footprint s.mem.contents .read
    (imgBase + view.baseVaddr) view.textBytes
  ro : ∀ off addr bs, view.roRange = some (off, addr, bs) →
    PointsTo s.kernel.space s.kernel.space.footprint s.mem.contents .read (imgBase + addr) bs
  readBss : PointsTo s.kernel.space s.kernel.space.footprint s.mem.contents .read
    (imgBase + view.bssVaddr) (List.replicate 32 0#8)
  writeBss : PointsTo s.kernel.space s.kernel.space.footprint s.mem.contents .write
    (imgBase + view.bssVaddr) (List.replicate 32 0#8)
  alone : ∀ f, Alone f s 0 s.machine.view

def InitialLayout (view : ElfView) (imgBase : Nat) (h : Host) (launch : Launch)
    (s : Closed interface State ω) : Prop :=
  ∃ x, InitialImage view imgBase h launch s x

theorem checkElfLayout_start {e : Evidence} {A : Allocator} {W : World interface ω}
    (host : ReadyHost e h A launch W) (ok : checkElfLayout elf = some view)
    (start : Start h W (.ofList elf) launch s) :
    ∃ imgBase, InitialLayout view imgBase h launch s := by
  obtain ⟨_, parsed, layout⟩ := checkElfLayout_parsed ok
  obtain ⟨m, w, tr⟩ := s
  obtain ⟨⟨x, l, rfl, wellFormed⟩, _, rfl⟩ := start
  cases Option.some.inj (parsed.symm.trans l.parsed.2)
  have noInterp := l.interpreter.static layout.static
  have apart : x.pages.space.Apart := wellFormed.spaceApart rfl
  have rx : view.text ∈ x.program.elf.segments := by
    simp [layout.loads, ElfView.segments]
  have rw : view.bss ∈ x.program.elf.segments := by
    simp [layout.loads, ElfView.segments]
  obtain ⟨below, low⟩ := bssBounds l rw
  obtain ⟨_, stack⟩ := l.argBlock
  refine ⟨x.program.base, x, ?_, ?_, rfl, wellFormed, rfl, l.placed.1, ?_, noInterp,
    ProcessImage.ready, l.regs.plain, fun openFd => host.plain openFd x, ?_, stack.aligned,
    l.argBlock, apart, ?_, below, low, ?_, ?_, ?_, bssPoints l apart rw rfl,
    bssPoints l apart rw rfl, fun f => ProcessImage.alone f w⟩
  · rw [layout.file]
    exact l
  · rw [layout.file]
    exact layout
  · intro fixed
    exact l.placed.2 (by simp [layout.kind, fixed])
  · have entry := l.regs.rip
    rw [noInterp] at entry
    change x.regs.rip = Bits.ofNat 64 (x.program.base + x.program.elf.entry) at entry
    rw [layout.entry, ← Nat.add_assoc] at entry
    exact entry
  · have := layout.afterText
    rw [layout.size]
    omega
  · exact filePoints l apart rx rfl layout.bytes
  · exact filePoints l apart rx rfl layout.bytes
  · intro off addr bs found
    have mem : ElfView.ro off addr bs.length ∈ x.program.elf.segments := by
      simp [layout.loads, ElfView.segments, found]
    exact filePoints l apart mem rfl (layout.data _ _ _ found).1

/-- Materialize the argument vectors in the same PointsTo form as the
image bytes. The stack specification bounds the word conversion below. -/
theorem InitialImage.argBlock (i : InitialImage view imgBase h launch s x) :
    ∃ strings, PointsTo s.kernel.space s.kernel.space.footprint s.mem.contents .read
      x.rsp (Stack.argBlock strings launch.args launch.env x.auxv) := by
  obtain ⟨layout, laid⟩ := i.stack
  obtain ⟨bound, read⟩ := laid.holdsArgBlock
  refine ⟨layout.stringsAddr, ⟨fun k b atK => ?_⟩⟩
  obtain ⟨within, _⟩ := List.getElem?_eq_some_iff.mp atK
  have found := (read k within).trans atK
  have exactAddr : (Bits.ofNat 64 (x.rsp + k)).toNat = x.rsp + k :=
    Nat.mod_eq_of_lt (by unfold ProcessImage.rsp; omega)
  change (if (Bits.ofNat 64 (x.rsp + k)).toNat <ᵇ x.stackTop then
    x.byteAt (Bits.ofNat 64 (x.rsp + k)).toNat else none) = some b at found
  rw [exactAddr] at found
  obtain ⟨_, value⟩ := Option.ite_none_right_eq_some.mp found
  obtain ⟨a, mapped, byte⟩ := Option.map_eq_some_iff.mp value
  rw [i.machine]
  exact ⟨a, mapped, byte, trivial⟩

theorem InitialImage.argc (i : InitialImage view imgBase h launch s x) :
    PointsTo s.kernel.space s.kernel.space.footprint s.mem.contents .read
      x.rsp (Bits.ofNat 64 launch.args.length).toBytes := by
  obtain ⟨_, block⟩ := i.argBlock
  simp only [Stack.argBlock, List.flatMap_cons] at block
  exact block.left

/-- Separation includes the padding of the last file-backed pages. -/
theorem InitialImage.disjoint (i : InitialImage view imgBase h launch s x) :
    view.text.pageEnd ≤ view.bss.pageStart ∧
    imgBase + view.bss.pageEnd ≤ x.stackLow * pageBytes ∧
    ∀ off addr bs, view.roRange = some (off, addr, bs) →
      view.text.pageEnd ≤ (ElfView.ro off addr bs.length).pageStart ∧
      (ElfView.ro off addr bs.length).pageEnd ≤ view.bss.pageStart := by
  have aligned := i.parsed.aligned
  have bias := i.aligned
  have below := i.belowStack
  have afterText := i.parsed.afterText
  simp only [Elf.Segment.pageStart, Elf.Segment.pageEnd, ElfView.text, ElfView.ro,
    ElfView.bss, pageBytes] at aligned bias below ⊢
  refine ⟨by omega, by omega, ?_⟩
  intro off addr bs found
  obtain ⟨_, _, _, page, _, low, high⟩ := i.parsed.data _ _ _ found
  unfold pageBytes at page
  omega

/-! ## Solo ownership

Physical addresses are natural numbers in X86User. A U64 marking describes
exactly the representable locations in the text mapping. The initial space's
own footprint, fixed once at entry, supports fetching even above that range.
Neither loading nor the Alone witness requires a physical address bound. -/

def ElfView.frames (view : ElfView) (imgBase : Nat) (space : AddressSpace) : U64 → Bool :=
  textFrames space (imgBase + view.baseVaddr) view.textBytes.length

theorem InitialImage.soloAlone (i : InitialImage view imgBase h launch s x) :
    Alone (soloFootprint (view.frames imgBase s.kernel.space)) s 0 s.machine.view :=
  i.alone _

/-- This condition is necessary and sufficient for fetching with the
U64-indexed footprint. It concerns physical locations, independently of RIP. -/
def ElfView.textFits (view : ElfView) (imgBase : Nat) (space : AddressSpace) : Prop :=
  ∀ k, k < view.textBytes.length → ∀ a,
    space.lookup .execute (imgBase + view.baseVaddr + k) = some a → a < 2 ^ 64

theorem InitialImage.soloText (i : InitialImage view imgBase h launch s x) :
    PointsTo s.kernel.space (soloFootprint (view.frames imgBase s.kernel.space))
      s.mem.contents .execute (imgBase + view.baseVaddr) view.textBytes ↔
    view.textFits imgBase s.kernel.space := by
  constructor
  · intro code k within a mapped
    obtain ⟨_, found, _, b, eq, _⟩ := code.byte k _ (List.getElem?_eq_getElem within)
    cases AddressSpace.address_unique found mapped
    exact eq ▸ b.isLt
  · intro fits
    refine ⟨fun k b atK => ?_⟩
    obtain ⟨a, found, value, _⟩ := i.text.byte k b atK
    obtain ⟨within, _⟩ := List.getElem?_eq_some_iff.mp atK
    have exactAddr : (BitVec.ofNat 64 a).toNat = a :=
      Nat.mod_eq_of_lt (fits k within a found)
    refine ⟨a, found, value, BitVec.ofNat 64 a, exactAddr, textFrames_iff.mpr ⟨k, within, ?_⟩⟩
    exact found.trans (congrArg some exactAddr.symm)

/-- The selected text locations have no writable alias. This transfers
every initial read or write, including BSS and stack, without a size bound. -/
theorem InitialImage.soloAccess (i : InitialImage view imgBase h launch s x)
    {la : Nat} {bs : List Byte} (data : kind = .read ∨ kind = .write)
    (held : PointsTo s.kernel.space s.kernel.space.footprint s.mem.contents kind la bs) :
    PointsTo s.kernel.space (soloFootprint (view.frames imgBase s.kernel.space))
      s.mem.contents kind la bs := by
  refine ⟨fun k b atK => ?_⟩
  obtain ⟨a, found, value, _⟩ := held.byte k b atK
  refine ⟨a, found, value, ?_⟩
  rcases data with rfl | rfl
  · trivial
  · refine ⟨trivial, ?_⟩
    rintro ⟨addr, rfl, marked⟩
    obtain ⟨j, within, mapped⟩ := textFrames_iff.mp marked
    obtain ⟨_, exec, _, code⟩ := i.text.byte j _ (List.getElem?_eq_getElem within)
    cases AddressSpace.address_unique exec mapped
    exact code.2 _ found

end LambekX86Proof
