import LambekX86Proof.ValFlatTemplatesCtrlFinish
import LambekX86Proof.ValFlatTemplatesCtrlLabels

/-! Control templates consume checked instruction slices. The register file
at dispatch is the output of the reloads, with the original stack pointer.
All target offsets below refer to the layout after jump forwarding. -/

namespace LambekX86Proof.Flat
open LambekBackend hiding Flags
open LambekSpec hiding Instr
open _root_.X86 _root_.X86.User _root_.X86.User.Linux RuntimeWP
open Alu

namespace Ctrl
variable {c : Context} {t u : FileRegs} {f : Flags} {v : V} {Q : Post}
  {i j n dest : Nat} {a : IntRegs} {r : X86Reg}

open LambekBackend.RegAlloc
variable {p : Plan} {ls : List Nat} {arm : Nat} {ctx : NativeLower.Ctx}
  {q : MachCond} {xs : NativeLower.Code} {s : MSSAState}
  {pt : Point} {img : ImageOffsets} {root : U64} {map : HeapMap}

theorem dispatch_block
    (rel : FlatStackRel c.view c.base img c.prog ctx.f pt ctx.fr root c.fp map s a v)
    (image : Mapped c (a.gpr.get .rsp) v)
    (arch : ctx.arch = .x86_64) (owner : ctx.f.id = p.fn)
    (sp : t.get .rsp = a.gpr.get .rsp) (reads : Reads ctx s.toMSSACore t q)
    (labels : AllLabels c p ls)
    (eval : evalMachCond s.toMSSACore q = some arm)
    (lower : NativeLower.dispatch ctx q ls = .ok xs)
    (layout : Layout c p j) (span : AtCode c i j (p.finish xs))
    (k : ∀ id off u flags y, ls[arm]? = some id → Target c (p.dest id) off →
      Keeps t u → Changes (a.gpr.get .rsp) v y → c.wp Q ⟨u,c.pcAt off,flags⟩ y) :
    c.wp Q ⟨t,c.pcAt i,f⟩ v := by
  obtain ⟨id,sel,run⟩ := dispatch_selected arch owner reads labels eval lower
  apply run f layout span
  · rw [sp]; exact fun _ => dispatch_room rel image
  intro off u flags y target keep mem
  rw [sp] at mem
  exact k id off u flags y sel target keep mem

theorem dispatch_branch {bs tail : List NativeBlock} {arms body limit}
    (rel : FlatStackRel c.view c.base img c.prog ctx.f pt ctx.fr root c.fp map s a v)
    (image : Mapped c (a.gpr.get .rsp) v)
    (arch : ctx.arch = .x86_64) (owner : ctx.f.id = c.fn.native.id)
    (sp : t.get .rsp = a.gpr.get .rsp) (reads : Reads ctx s.toMSSACore t q)
    (closed : ∀ i j x, NativeBlock.mk i [x] ∈ bs → Flow.localJump c.fn.native.id x = some j →
      j ∈ bs.map NativeBlock.id)
    (targets : ls ⊆ bs.map NativeBlock.id)
    (out : c.fn.native.blocks = NativeLower.forwardJumps c.fn.native.id bs)
    (run : s.status = .running) (expr : s.expr = .branch q arms)
    (eval : evalMachCond s.toMSSACore q = some arm) (chosen : listGet arms arm = some body)
    (lower : NativeLower.dispatch ctx q ls = .ok xs)
    (layout : Layout c (planFor c.fn.native.id bs tail) j)
    (span : AtCode c i j ((planFor c.fn.native.id bs tail).finish xs))
    (k : ∀ id off u flags y, MSSAStep ⟨c.prog,limit⟩ s {s with expr := body} →
      ls[arm]? = some id → Target c (Flow.follow (Flow.links c.fn.native.id bs) bs.length id) off →
      Keeps t u → Changes (a.gpr.get .rsp) v y → c.wp Q ⟨u,c.pcAt off,flags⟩ y) :
    c.wp Q ⟨t,c.pcAt i,f⟩ v :=
  dispatch_block rel image arch owner sp reads (forwarded_labels rel.code closed targets out)
    eval lower layout span fun id off u flags y =>
      k id off u flags y (branchStep run expr eval chosen)

theorem dispatch_reloaded {loads}
    (rel : FlatStackRel c.view c.base img c.prog ctx.f pt ctx.fr root c.fp map s a v)
    (image : Mapped c (a.gpr.get .rsp) v)
    (arch : ctx.arch = .x86_64) (owner : ctx.f.id = p.fn)
    (assign : Assignments ctx pt q)
    (syms : Mem.Symbols c.view c.layout c.fn c.base s.toMSSACore)
    (labels : AllLabels c p ls)
    (eval : evalMachCond s.toMSSACore q = some arm)
    (reloads : NativeLower.reloads ctx = .ok loads)
    (lower : NativeLower.dispatch ctx q ls = .ok xs)
    (layout : Layout c p j) (span : AtCode c i j (loads ++ p.finish xs))
    (ip : a.rip = c.pcAt i)
    (k : ∀ t id off u flags y, Reads ctx s.toMSSACore t q → ls[arm]? = some id →
      Target c (p.dest id) off → Keeps t u → Changes (a.gpr.get .rsp) v y →
      c.wp Q ⟨u,c.pcAt off,flags⟩ y) : c.wp Q a v := by
  obtain ⟨mid,load,branch⟩ := cut span
  refine reload_block rel image.aligned assign syms reloads load ip fun b pos sp reads => ?_
  have step := dispatch_block (f := b.flags) rel image arch owner sp reads labels eval lower
    layout branch fun id off u flags y => k b.gpr id off u flags y reads
  rw [← pos] at step
  exact step

end Ctrl

export Ctrl (dispatch_block dispatch_branch dispatch_reloaded forward_layout conditional_block
  prologue_block epilogue_block protect_save protect_restore startup_slice startup_wrapper_block
  reload_block setup_block returns_block transfer_block resume_block direct_main sret_head startup_post
  call_block tailCall_block invoke_block tail_invoke_block ret_block return_block
  caller_resume main_post exit_block trap_block jp_step jmp_step loop_step contLoop_step
  resume_step transfer_suffix edge_block)

end LambekX86Proof.Flat

/-! ### Public signatures

These checks record the full types, including implicit arguments, at the
control-template boundary. -/
namespace LambekX86Proof.Flat
open LambekBackend RegAlloc NativeLower
open LambekSpec hiding Instr
open _root_.X86 _root_.X86.User _root_.X86.User.Linux RuntimeWP Alu Ctrl Flow

/-- info: @forwardJumps_target : ∀ {fn : FuncId} {bs : List NativeBlock} {k : BlockId} {f : FlatFunc} {text : Array
  Byte}, (∀ (i j : BlockId) (x : NativeInstr), { id := i, code := [x] } ∈ bs → localJump fn x = some j → j ∈ List.map
  NativeBlock.id bs) → k ∈ List.map NativeBlock.id bs → f.native.blocks = forwardJumps fn bs → layoutFunc text
  f.start f.native = some f → have t := links fn bs; have dest := follow t bs.length k; Chain fn bs k dest ∧
  Verify.Table.get t dest = none ∧ ∃ off, List.lookup dest f.labels = some off ∧ ∀ (other : Nat), List.lookup dest
  f.labels = some other → other = off -/
#guard_msgs (whitespace := lax) in #check @LambekX86Proof.Flat.forwardJumps_target

/-- info: @dispatch_block : ∀ {c : Context} {t : FileRegs} {f : X86.Flags} {v : V} {Q : Post} {i j : Nat} {a :
  IntRegs} {p : Plan} {ls : List Nat} {arm : Nat} {ctx : Ctx} {q : MachCond} {xs : NativeLower.Code} {s : MSSAState}
  {pt : Point} {img : ImageOffsets} {root : U64} {map : HeapMap}, FlatStackRel c.view c.base img c.prog ctx.f pt
  ctx.fr root c.fp map s a v → Ctrl.Mapped c (a.gpr.get Gpr.rsp) v → ctx.arch = ArchId.x86_64 → ctx.f.id = p.fn →
  Table.get t Gpr.rsp = a.gpr.get Gpr.rsp → Reads ctx s.toMSSACore t q → AllLabels c p ls → evalMachCond s.toMSSACore
  q = some arm → NativeLower.dispatch ctx q ls = Except.ok xs → Ctrl.Layout c p j → AtCode c i j (p.finish xs) → (∀
  (id off : Nat) (u : FileRegs) (flags : X86.Flags) (y : V), ls[arm]? = some id → Ctrl.Target c (p.dest id) off →
  Keeps t u → Changes (a.gpr.get Gpr.rsp) v y → c.wp Q { gpr := u, rip := c.pcAt off, flags := flags } y) → c.wp Q {
  gpr := t, rip := c.pcAt i, flags := f } v -/
#guard_msgs (whitespace := lax) in #check @LambekX86Proof.Flat.dispatch_block

/-- info: @dispatch_branch : ∀ {c : Context} {t : FileRegs} {f : X86.Flags} {v : V} {Q : Post} {i j : Nat} {a :
  IntRegs} {ls : List Nat} {arm : Nat} {ctx : Ctx} {q : MachCond} {xs : NativeLower.Code} {s : MSSAState} {pt :
  Point} {img : ImageOffsets} {root : U64} {map : HeapMap} {bs tail : List NativeBlock} {arms : List MSSAExpr} {body
  : MSSAExpr} {limit : Nat}, FlatStackRel c.view c.base img c.prog ctx.f pt ctx.fr root c.fp map s a v → Ctrl.Mapped
  c (a.gpr.get Gpr.rsp) v → ctx.arch = ArchId.x86_64 → ctx.f.id = c.fn.native.id → Table.get t Gpr.rsp = a.gpr.get
  Gpr.rsp → Reads ctx s.toMSSACore t q → (∀ (i j : BlockId) (x : NativeInstr), { id := i, code := [x] } ∈ bs →
  localJump c.fn.native.id x = some j → j ∈ List.map NativeBlock.id bs) → ls ⊆ List.map NativeBlock.id bs →
  c.fn.native.blocks = forwardJumps c.fn.native.id bs → s.status = RawStatus.running → s.expr = MSSAExpr.branch q
  arms → evalMachCond s.toMSSACore q = some arm → listGet arms arm = some body → NativeLower.dispatch ctx q ls =
  Except.ok xs → Ctrl.Layout c (planFor c.fn.native.id bs tail) j → AtCode c i j ((planFor c.fn.native.id bs
  tail).finish xs) → (∀ (id off : Nat) (u : FileRegs) (flags : X86.Flags) (y : V), MSSAStep { prog := c.prog,
  stackLimit := limit } s { heap := s.heap, funcId := s.funcId, expr := body, regs := s.regs, joins := s.joins,
  loopTarget := s.loopTarget, stackSlots := s.stackSlots, callStack := s.callStack, stackUsed := s.stackUsed,
  nextAddr := s.nextAddr, status := s.status, caps := s.caps, choices := s.choices, attempts := s.attempts, ioLog :=
  s.ioLog, mmioLog := s.mmioLog } → ls[arm]? = some id → Ctrl.Target c (follow (links c.fn.native.id bs) bs.length
  id) off → Keeps t u → Changes (a.gpr.get Gpr.rsp) v y → c.wp Q { gpr := u, rip := c.pcAt off, flags := flags } y) →
  c.wp Q { gpr := t, rip := c.pcAt i, flags := f } v -/
#guard_msgs (whitespace := lax) in #check @LambekX86Proof.Flat.dispatch_branch

/-- info: @dispatch_reloaded : ∀ {c : Context} {v : V} {Q : Post} {i j : Nat} {a : IntRegs} {p : Plan} {ls : List
  Nat} {arm : Nat} {ctx : Ctx} {q : MachCond} {xs : NativeLower.Code} {s : MSSAState} {pt : Point} {img :
  ImageOffsets} {root : U64} {map : HeapMap} {loads : NativeLower.Code}, FlatStackRel c.view c.base img c.prog ctx.f
  pt ctx.fr root c.fp map s a v → Ctrl.Mapped c (a.gpr.get Gpr.rsp) v → ctx.arch = ArchId.x86_64 → ctx.f.id = p.fn →
  Assignments ctx pt q → Mem.Symbols c.view c.layout c.fn c.base s.toMSSACore → AllLabels c p ls → evalMachCond
  s.toMSSACore q = some arm → reloads ctx = Except.ok loads → NativeLower.dispatch ctx q ls = Except.ok xs →
  Ctrl.Layout c p j → AtCode c i j (loads ++ p.finish xs) → a.rip = c.pcAt i → (∀ (t : FileRegs) (id off : Nat) (u :
  FileRegs) (flags : X86.Flags) (y : V), Reads ctx s.toMSSACore t q → ls[arm]? = some id → Ctrl.Target c (p.dest id)
  off → Keeps t u → Changes (a.gpr.get Gpr.rsp) v y → c.wp Q { gpr := u, rip := c.pcAt off, flags := flags } y) →
  c.wp Q a v -/
#guard_msgs (whitespace := lax) in #check @LambekX86Proof.Flat.dispatch_reloaded

/-- info: @forward_layout : ∀ {c : Context} {b : NativeBlock} {bs pre tail : List NativeBlock}, bs = pre ++ b :: tail
  → c.fn.native.blocks = forwardJumps c.fn.native.id bs → Verify.Table.get (links c.fn.native.id bs) b.id = none →
  have p := planFor c.fn.native.id bs tail; ∃ i j, List.lookup b.id c.fn.labels = some i ∧ AtCode c i j (p.finish
  b.code) ∧ Ctrl.Layout c p j -/
#guard_msgs (whitespace := lax) in #check @LambekX86Proof.Flat.forward_layout

/-- info: @conditional_block : ∀ {c : Context} {v : V} {Q : Post} {i j dest : Nat} {a : IntRegs} {s : MSSAState}
  {limit : Nat} {q : MachCond} {yes no : MSSAExpr} {test inv : Bool} {cc : CondCode} {id : Nat}, s.status =
  RawStatus.running → s.expr = MSSAExpr.branch q [yes, no] → evalMachCond s.toMSSACore q = some (MachCond.arm test) →
  AtCode c i j [NativeInstr.x (PhysInstr.jcc (if inv = true then inverse cc else cc) (c.fn.native.id, id))] →
  RuntimeWP.Code c.view c.base c.fp v → a.rip = c.pcAt i → Ctrl.Target c id dest → Insn.Cond.holds a.flags (cond cc)
  = test → (MSSAStep { prog := c.prog, stackLimit := limit } s { heap := s.heap, funcId := s.funcId, expr := if test
  = true then yes else no, regs := s.regs, joins := s.joins, loopTarget := s.loopTarget, stackSlots := s.stackSlots,
  callStack := s.callStack, stackUsed := s.stackUsed, nextAddr := s.nextAddr, status := s.status, caps := s.caps,
  choices := s.choices, attempts := s.attempts, ioLog := s.ioLog, mmioLog := s.mmioLog } → c.wp Q { gpr := a.gpr, rip
  := if test = inv then c.pcAt j else c.pcAt dest, flags := a.flags } v) → c.wp Q a v -/
#guard_msgs (whitespace := lax) in #check @LambekX86Proof.Flat.conditional_block

/-- info: @prologue_block : ∀ {c : Context} {v : V} {Q : Post} {i j : Nat} {a : IntRegs} {g : Frame} {bp : U64},
  AtCode c i j (prologue ArchId.x86_64 g) → RuntimeWP.Code c.view c.base c.fp v → a.rip = c.pcAt i → FrameSpace c g a
  v bp → (have y := pushed g bp a.gpr v; RuntimeWP.Code c.view c.base c.fp y → (g.link = true → PointsTo
  y.kernel.space c.fp y.mem AccessKind.read (Bits.toNat bp) (Bits.toBytes (a.gpr.get Gpr.rbp))) → ∀ (flags :
  X86.Flags), c.wp Q { gpr := entered g bp a.gpr, rip := c.pcAt j, flags := flags } y) → c.wp Q a v -/
#guard_msgs (whitespace := lax) in #check @LambekX86Proof.Flat.prologue_block

/-- info: @epilogue_block : ∀ {c : Context} {v : V} {Q : Post} {i j : Nat} {a : IntRegs} {g : Frame} {bp saved :
  U64}, AtCode c i j (NativeLower.epilogue ArchId.x86_64 g) → RuntimeWP.Code c.view c.base c.fp v → a.rip = c.pcAt i
  → (g.link = true → a.gpr.get Gpr.rbp = bp ∧ Bits.toNat bp % 8 = 0 ∧ Bits.toNat bp < 2 ^ 47 ∧ PointsTo
  v.kernel.space c.fp v.mem AccessKind.read (Bits.toNat bp) (Bits.toBytes saved)) → (have b := if g.link = true then
  ((a.set Gpr.rsp bp).set Gpr.rsp (bp + 8#64)).set Gpr.rbp saved else a; c.wp Q { gpr := b.gpr, rip := c.pcAt j,
  flags := b.flags } v) → c.wp Q a v -/
#guard_msgs (whitespace := lax) in #check @LambekX86Proof.Flat.epilogue_block

/-- info: @protect_save : ∀ {c : Context} {v : V} {Q : Post} {i j : Nat} {a : IntRegs} {ctx : Ctx} {prev : List
  NativeReg} {xs : NativeLower.Code} {entry : IntRegs} {top : U64} {pt : Point} {prevSites : List Nat}, SaveArea c
  ctx.fr top v → Distinct ctx.fr → pt.regions = pt.site :: prevSites → prev = List.flatMap (fun i => (List.lookup i
  ctx.f.shrinkWrap.saves).getD []) prevSites.reverse → Callees ((List.lookup pt.site ctx.f.shrinkWrap.saves).getD [])
  → (SW.savedAt ctx.f.shrinkWrap pt).Nodup → SavedRel c.fp v ctx.fr (Bits.toNat top) entry a prev → protect ctx
  pt.site true = Except.ok xs → AtCode c i j xs → a.rip = c.pcAt i → a.gpr.get Gpr.rsp = top → (∀ (y : V), SaveArea c
  ctx.fr top y → SavedRel c.fp y ctx.fr (Bits.toNat top) entry a (SW.savedAt ctx.f.shrinkWrap pt) → c.wp Q { gpr :=
  a.gpr, rip := c.pcAt j, flags := a.flags } y) → c.wp Q a v -/
#guard_msgs (whitespace := lax) in #check @LambekX86Proof.Flat.protect_save

/-- info: @protect_restore : ∀ {c : Context} {v : V} {Q : Post} {i j : Nat} {a : IntRegs} {ctx : Ctx} {xs :
  NativeLower.Code} {entry : IntRegs} {pt : Point} {h : RawHeap} {slots : MSSASlots} {target : U64}, FrameRel c.prog
  c.fp v h ctx.f pt ctx.fr slots entry a target → SaveArea c ctx.fr (a.gpr.get Gpr.rsp) v → pt.terminal = true →
  Callees (SW.restoredAt ctx.f.shrinkWrap pt) → protect ctx pt.site false = Except.ok xs → AtCode c i j xs → a.rip =
  c.pcAt i → (∀ (b : IntRegs), b.rip = c.pcAt j → b.gpr.get Gpr.rsp = a.gpr.get Gpr.rsp → RestoreSlots c.fp v ctx.fr
  (Bits.toNat (a.gpr.get Gpr.rsp)) a b (SW.restoredAt ctx.f.shrinkWrap pt) → PreservesCallee (entry.set Gpr.rbp
  (a.gpr.get Gpr.rbp)) b → c.wp Q b v) → c.wp Q a v -/
#guard_msgs (whitespace := lax) in #check @LambekX86Proof.Flat.protect_restore

/-- info: @startup_slice : ∀ {c : Context} {main : MSSAFunc}, NativeLower.startup ArchId.x86_64 main c.fn.native.id =
  Except.ok c.fn.native → layoutFunc c.text c.fn.start c.fn.native = some c.fn → ∃ g j, g.link = true ∧
  c.fn.native.frame = g.spec ∧ AtCode c c.fn.start j (wrapper g main.id) -/
#guard_msgs (whitespace := lax) in #check @LambekX86Proof.Flat.startup_slice

/-- info: @startup_wrapper_block : ∀ {c : Context} {v : V} {Q : Post} {i j dest : Nat} {a : IntRegs} {g : Frame} {bp
  sp : U64} {id : FuncId} {top : Nat} {old : List Byte}, AtCode c i j (wrapper g id) → g.link = true → RuntimeWP.Code
  c.view c.base c.fp v → a.rip = c.pcAt i → FrameSpace c g a v bp → List.lookup id c.layout.heap.codeAddrs = some
  (origin c.view + dest) → Bits.toNat (c.pcAt dest) < 2 ^ 47 → Slot c.fp (pushed g bp a.gpr v) sp old → reserved g bp
  = sp + 8#64 → bp + 8#64 + 8#64 = stackAt top 0 → (∀ (b : IntRegs) (y : V) (off : Nat), b.rip = c.pcAt dest →
  b.gpr.get Gpr.rsp = sp → b.gpr.get Gpr.r10 = resultPtr g bp → ReturnSlot c.fp y sp (c.pcAt off) → (∀ (a' : IntRegs)
  (v' : V) (w : UInt64), WrapperReturn c g bp (a.gpr.get Gpr.rbp) off a' v' w → (∀ (z : IntRegs), z.rip = c.pcAt 63 →
  z.gpr.get Gpr.rsp = stackAt top 0 → z.gpr.get Gpr.rax = w.toBitVec → Q z v') → c.wp Q a' v') → c.wp Q b y) → c.wp Q
  a v -/
#guard_msgs (whitespace := lax) in #check @LambekX86Proof.Flat.startup_wrapper_block

/-- info: @reload_block : ∀ {c : Context} {v : V} {Q : Post} {i j : Nat} {a : IntRegs} {pt : Point} {ctx : Ctx} {q :
  MachCond} {s : MSSAState} {img : ImageOffsets} {root : U64} {map : HeapMap} {xs : NativeLower.Code}, FlatStackRel
  c.view c.base img c.prog ctx.f pt ctx.fr root c.fp map s a v → Bits.toNat (a.gpr.get Gpr.rsp) % 8 = 0 → Assignments
  ctx pt q → Mem.Symbols c.view c.layout c.fn c.base s.toMSSACore → reloads ctx = Except.ok xs → AtCode c i j xs →
  a.rip = c.pcAt i → (∀ (b : IntRegs), b.rip = c.pcAt j → b.gpr.get Gpr.rsp = a.gpr.get Gpr.rsp → Reads ctx
  s.toMSSACore b.gpr q → c.wp Q b v) → c.wp Q a v -/
#guard_msgs (whitespace := lax) in #check @LambekX86Proof.Flat.reload_block

/-- info: @setup_block : ∀ {c : Context} {v : V} {Q : Post} {i j : Nat} {a : IntRegs} {ctx : Ctx} {args : List MVReg}
  {kind : MCallTarget} {sig : CallABI} {xs : NativeLower.Code} {tail : Bool} {P : Post} {src : MSSACore},
  RuntimeWP.Code c.view c.base c.fp v → v.kernel.space.Apart → a.rip = c.pcAt i → ctx.arch = ArchId.x86_64 →
  ValidResult sig → setupCall ctx kind args sig tail = Except.ok xs → AtCode c i j xs → SetupWP c ctx kind args sig
  tail src P a v → (∀ (t : IntRegs) (y : V), RuntimeWP.Code c.view c.base c.fp y → y.kernel.space.Apart → Prepared
  src t kind → P t y → c.wp Q { gpr := t.gpr, rip := c.pcAt j, flags := t.flags } y) → c.wp Q a v -/
#guard_msgs (whitespace := lax) in #check @LambekX86Proof.Flat.setup_block

/-- info: @returns_block : ∀ {c : Context} {v : V} {Q : Post} {i j : Nat} {a : IntRegs} {ctx : Ctx} {args : List
  MVReg} {sig : CallABI} {xs : NativeLower.Code} {P : Post}, RuntimeWP.Code c.view c.base c.fp v →
  v.kernel.space.Apart → a.rip = c.pcAt i → ctx.arch = ArchId.x86_64 → returns ctx args sig = Except.ok xs → AtCode c
  i j xs → ResultWP c ctx args sig xs P a v → (∀ (t : IntRegs) (y : V), RuntimeWP.Code c.view c.base c.fp y →
  y.kernel.space.Apart → P t y → c.wp Q { gpr := t.gpr, rip := c.pcAt j, flags := t.flags } y) → c.wp Q a v -/
#guard_msgs (whitespace := lax) in #check @LambekX86Proof.Flat.returns_block

/-- info: @transfer_block : ∀ {c : Context} {v : V} {Q : Post} {i j : Nat} {a : IntRegs} {s : MSSAState} {limit :
  Nat} {ctx : Ctx} {p : Plan} {args : List MVReg} {ps : MPorts} {id : Nat} {xs : NativeLower.Code} {P : Post} {sp :
  U64} {size : Nat} {nextState : MSSAState}, RuntimeWP.Code c.view c.base c.fp v → v.kernel.space.Apart → a.rip =
  c.pcAt i → ctx.arch = ArchId.x86_64 → MSSAStep { prog := c.prog, stackLimit := limit } s nextState → edgeMoves ctx
  args ps = Except.ok xs → Ctrl.Label c p id → Ctrl.Layout c p j → AtCode c i j (xs ++ p.finish [NativeInstr.x
  (PhysInstr.jmp (p.fn, id))]) → (∀ (slots : List CallSlot), Mem.destinations ctx ps = Except.ok slots → Mem.EdgeWP
  c.view c.layout c.fn c.base c.fp P ctx sp size a v args slots) → (∀ (t : IntRegs) (y : V), RuntimeWP.Code c.view
  c.base c.fp y → y.kernel.space.Apart → P t y → ∀ (z : V), Changes (t.gpr.get Gpr.rsp) y z → Room c (t.gpr.get
  Gpr.rsp) z) → (∀ (t : IntRegs) (y : User.View interface State) (off : Nat) (u : FileRegs) (flags : X86.Flags) (z :
  V), P t y → MSSAStep { prog := c.prog, stackLimit := limit } s nextState → Ctrl.Target c (p.dest id) off → Keeps
  t.gpr u → Changes (t.gpr.get Gpr.rsp) y z → c.wp Q { gpr := u, rip := c.pcAt off, flags := flags } z) → c.wp Q a v -/
#guard_msgs (whitespace := lax) in #check @LambekX86Proof.Flat.transfer_block

/-- info: @resume_block : ∀ {c : Context} {v : V} {Q : Post} {i j : Nat} {a : IntRegs} {s : MSSAState} {dst :
  MSSACore} {limit : Nat} {ctx : Ctx} {args : List MVReg} {sig : CallABI} {xs restore : NativeLower.Code} {pt :
  Point} {root ptr target : U64} {entry : IntRegs}, RuntimeWP.Code c.view c.base c.fp v → v.kernel.space.Apart →
  a.rip = c.pcAt i → ctx.arch = ArchId.x86_64 → s.status = RawStatus.running → s.expr = MSSAExpr.ret args sig →
  s.resume args = some dst → returns ctx args sig = Except.ok xs → pt.terminal = true → Callees (SW.restoredAt
  ctx.f.shrinkWrap pt) → protect ctx pt.site false = Except.ok restore → AtCode c i j (xs ++ (restore ++
  NativeLower.epilogue ArchId.x86_64 ctx.fr ++ retCode ArchId.x86_64)) → ResultWP c ctx args sig xs (resumeAt c
  (Results c ctx pt s args sig entry target root ptr)) a v → (∀ (b : IntRegs) (y : V), MSSAStep { prog := c.prog,
  stackLimit := limit } s { toMSSACore := dst, ioLog := s.ioLog, mmioLog := s.mmioLog } → RuntimeWP.Code c.view
  c.base c.fp y → CallersRel c.prog c.fp y s.heap root s.callStack entry target → Bits.toNat (entry.gpr.get Gpr.rsp)
  < 2 ^ 47 → b.rip = target → b.gpr.get Gpr.rsp = entry.gpr.get Gpr.rsp + 8#64 → PreservesCallee entry b → Delivered
  c s args sig ptr b y → c.wp Q b y) → c.wp Q a v -/
#guard_msgs (whitespace := lax) in #check @LambekX86Proof.Flat.resume_block

/-- info: @direct_main : ∀ {c : Context} {v : V} {a : IntRegs} {s : MSSAState} {sig : CallABI} {ptr : U64} {src :
  MSSAState} {x : MVReg} {xs : List MVReg} {more : List CallSlot} {w : UInt64} {words : List UInt64} {top : Nat},
  Initial c.view c.layout c.prog c.base src → MSSAStar { prog := c.prog } src s → TraceRel v s.ioLog → s.status =
  RawStatus.running → s.expr = MSSAExpr.ret (x :: xs) sig → s.stackSlots = [] → s.callStack = [] → s.word x = some w
  → List.mapM s.word xs = some words → sig.rets = CallSlot.reg (NativeReg.x86Gpr X86Reg.rax) :: more → Delivered c s
  (x :: xs) sig ptr a v → RuntimeWP.Code c.view c.base c.fp v → a.rip = c.pcAt 63 → a.gpr.get Gpr.rsp = stackAt top 0
  → MainPost c.view c.base c.fp top (goal c.view c.layout c.prog c.base) a v -/
#guard_msgs (whitespace := lax) in #check @LambekX86Proof.Flat.direct_main

/-- info: @sret_head : ∀ {c : Context} {v : V} {a : IntRegs} {s : MSSAState} {sig : CallABI} {ptr : U64} {x : MVReg}
  {xs : List MVReg} {more : List CallSlot} {w : UInt64}, sig.rets = CallSlot.mem 0 VClass.gpr :: more → s.word x =
  some w → Delivered c s (x :: xs) sig ptr a v → PointsTo v.kernel.space c.fp v.mem AccessKind.read (Bits.toNat ptr)
  (Bits.toBytes w.toBitVec) -/
#guard_msgs (whitespace := lax) in #check @LambekX86Proof.Flat.sret_head

/-- info: @startup_post : ∀ {c : Context} {v : V} {a : IntRegs} {s src : MSSAState} {g : Frame} {bp saved : U64} {off
  : Nat} {w : UInt64} {rest : List RawVal} {top : Nat}, Initial c.view c.layout c.prog c.base src → MSSAStar { prog
  := c.prog } src s → TraceRel v s.ioLog → s.status = RawStatus.halted (RawVal.word w :: rest) → WrapperReturn c g bp
  saved off a v w → (WrapperReturn c g bp saved off a v w → (∀ (z : IntRegs), z.rip = c.pcAt 63 → z.gpr.get Gpr.rsp =
  stackAt top 0 → z.gpr.get Gpr.rax = w.toBitVec → MainPost c.view c.base c.fp top (goal c.view c.layout c.prog
  c.base) z v) → c.wp (MainPost c.view c.base c.fp top (goal c.view c.layout c.prog c.base)) a v) → c.wp (MainPost
  c.view c.base c.fp top (goal c.view c.layout c.prog c.base)) a v -/
#guard_msgs (whitespace := lax) in #check @LambekX86Proof.Flat.startup_post

/-- info: @call_block : ∀ {c : Context} {v : V} {Q : Post} {i j dest : Nat} {a : IntRegs} {sp : U64} {old : List
  Byte} {ctx : Ctx} {kind : MCallTarget} {xs : NativeLower.Code}, ctx.arch = ArchId.x86_64 → callCode ctx kind false
  = Except.ok xs → AtCode c i j xs → RuntimeWP.Code c.view c.base c.fp v → a.rip = c.pcAt i → Internal c a dest kind
  → Bits.toNat (c.pcAt dest) < 2 ^ 47 → Slot c.fp v sp old → v.kernel.space.Apart → a.gpr.get Gpr.rsp = sp + 8#64 →
  (have y := storeAt v sp (c.pcAt j); ReturnSlot c.fp y sp (c.pcAt j) → c.wp Q (have __src := a.set Gpr.rsp sp; { gpr
  := __src.gpr, rip := c.pcAt dest, flags := __src.flags }) y) → c.wp Q a v -/
#guard_msgs (whitespace := lax) in #check @LambekX86Proof.Flat.call_block

/-- info: @tailCall_block : ∀ {c : Context} {v : V} {Q : Post} {i j dest : Nat} {a : IntRegs} {ctx : Ctx} {kind :
  MCallTarget} {xs : NativeLower.Code}, ctx.arch = ArchId.x86_64 → callCode ctx kind true = Except.ok xs → AtCode c i
  j xs → RuntimeWP.Code c.view c.base c.fp v → a.rip = c.pcAt i → Internal c a dest kind → Bits.toNat (c.pcAt dest) <
  2 ^ 47 → c.wp Q { gpr := a.gpr, rip := c.pcAt dest, flags := a.flags } v → c.wp Q a v -/
#guard_msgs (whitespace := lax) in #check @LambekX86Proof.Flat.tailCall_block

/-- info: @invoke_block : ∀ {c : Context} {v : V} {Q : Post} {i j : Nat} {a : IntRegs} {s : MSSAState} {dst :
  MSSACore} {limit : Nat} {ctx : Ctx} {args : List MVReg} {next : MSSAExpr} {fn : MSSAFunc} {kind : MCallTarget} {sig
  : CallABI} {ds : List MVReg} {img : ImageOffsets} {xs : NativeLower.Code} {sp : U64} {old : List Byte}, fn ∈
  c.prog.funcs → Inside (MSSAExpr.call kind args ds sig next) fn.body → s.status = RawStatus.running → s.expr =
  MSSAExpr.call kind args ds sig next → s.stackUsed + rawCallFrameOverhead WordWidth.w64 ≤ limit → (pushedCaller s ds
  next).enter c.prog kind args = some dst → AddressRel c.view c.base img s.heap → Linked c img dst.funcId → Prepared
  (pushedCaller s ds next) a kind → ctx.arch = ArchId.x86_64 → callCode ctx kind false = Except.ok xs → AtCode c i j
  xs → RuntimeWP.Code c.view c.base c.fp v → a.rip = c.pcAt i → Slot c.fp v sp old → v.kernel.space.Apart → a.gpr.get
  Gpr.rsp = sp + 8#64 → (∀ (off : Nat), Entered c img s dst kind args sig limit off → have y := storeAt v sp (c.pcAt
  j); ReturnSlot c.fp y sp (c.pcAt j) → c.wp Q (have __src := a.set Gpr.rsp sp; { gpr := __src.gpr, rip := c.pcAt
  off, flags := __src.flags }) y) → c.wp Q a v -/
#guard_msgs (whitespace := lax) in #check @LambekX86Proof.Flat.invoke_block

/-- info: @tail_invoke_block : ∀ {c : Context} {v : V} {Q : Post} {i j : Nat} {a : IntRegs} {s : MSSAState} {dst :
  MSSACore} {limit : Nat} {ctx : Ctx} {args : List MVReg} {fn : MSSAFunc} {kind : MCallTarget} {sig : CallABI} {img :
  ImageOffsets} {xs : NativeLower.Code}, fn ∈ c.prog.funcs → Inside (MSSAExpr.tailCall kind args sig) fn.body →
  s.status = RawStatus.running → s.expr = MSSAExpr.tailCall kind args sig → s.stackSlots = [] → s.enter c.prog kind
  args = some dst → AddressRel c.view c.base img s.heap → Linked c img dst.funcId → Prepared s.toMSSACore a kind →
  ctx.arch = ArchId.x86_64 → callCode ctx kind true = Except.ok xs → AtCode c i j xs → RuntimeWP.Code c.view c.base
  c.fp v → a.rip = c.pcAt i → (∀ (off : Nat), Entered c img s dst kind args sig limit off → c.wp Q { gpr := a.gpr,
  rip := c.pcAt off, flags := a.flags } v) → c.wp Q a v -/
#guard_msgs (whitespace := lax) in #check @LambekX86Proof.Flat.tail_invoke_block

/-- info: @ret_block : ∀ {c : Context} {v : V} {Q : Post} {i j : Nat} {a : IntRegs} {sp target : U64}, AtCode c i j
  (retCode ArchId.x86_64) → RuntimeWP.Code c.view c.base c.fp v → a.rip = c.pcAt i → a.gpr.get Gpr.rsp = sp →
  ReturnSlot c.fp v sp target → c.wp Q (have __src := a.set Gpr.rsp (sp + 8#64); { gpr := __src.gpr, rip := target,
  flags := __src.flags }) v → c.wp Q a v -/
#guard_msgs (whitespace := lax) in #check @LambekX86Proof.Flat.ret_block

/-- info: @return_block : ∀ {c : Context} {v : V} {Q : Post} {i j : Nat} {a : IntRegs} {ctx : Ctx} {xs :
  NativeLower.Code} {entry : IntRegs} {pt : Point} {s : MSSAState} {target : U64}, FrameRel c.prog c.fp v s.heap
  ctx.f pt ctx.fr s.stackSlots entry a target → SaveArea c ctx.fr (a.gpr.get Gpr.rsp) v → pt.terminal = true →
  Callees (SW.restoredAt ctx.f.shrinkWrap pt) → protect ctx pt.site false = Except.ok xs → AtCode c i j (xs ++
  NativeLower.epilogue ArchId.x86_64 ctx.fr ++ retCode ArchId.x86_64) → a.rip = c.pcAt i → (∀ (b : IntRegs), b.rip =
  target → b.gpr.get Gpr.rsp = entry.gpr.get Gpr.rsp + 8#64 → KeepsResults a b → PreservesCallee entry b → c.wp Q b
  v) → c.wp Q a v -/
#guard_msgs (whitespace := lax) in #check @LambekX86Proof.Flat.return_block

/-- info: @caller_resume : ∀ {c : Context} {v : V} {entry b : IntRegs} {s : MSSAState} {target root : U64} {parent :
  MSSAFrame} {parents : List MSSAFrame}, CallersRel c.prog c.fp v s.heap root (parent :: parents) entry target →
  PreservesCallee entry b → b.gpr.get Gpr.rsp = entry.gpr.get Gpr.rsp + 8#64 → Bits.toNat (entry.gpr.get Gpr.rsp) < 2
  ^ 47 → b.rip = target → ∃ fn pt fr prior caller ret, fn.id = parent.funcId ∧ pt.cross = true ∧ FrameRel c.prog c.fp
  v s.heap fn pt fr parent.stackSlots prior caller ret ∧ caller.rip = b.rip ∧ caller.gpr.get Gpr.rsp = b.gpr.get
  Gpr.rsp ∧ RegsRel c.fp v b (suspended s.heap parent) fn fr (Bits.toNat (b.gpr.get Gpr.rsp)) pt.through ∧ CallersRel
  c.prog c.fp v s.heap root parents prior ret -/
#guard_msgs (whitespace := lax) in #check @LambekX86Proof.Flat.caller_resume

/-- info: @main_post : ∀ {c : Context} {v : V} {a : IntRegs} {src dst : MSSAState} {w : UInt64} {rest : List RawVal}
  {top : Nat}, Initial c.view c.layout c.prog c.base src → MSSAStar { prog := c.prog } src dst → TraceRel v dst.ioLog
  → dst.status = RawStatus.halted (RawVal.word w :: rest) → RuntimeWP.Code c.view c.base c.fp v → a.rip = c.pcAt 63 →
  a.gpr.get Gpr.rsp = stackAt top 0 → a.gpr.get Gpr.rax = w.toBitVec → MainPost c.view c.base c.fp top (goal c.view
  c.layout c.prog c.base) a v -/
#guard_msgs (whitespace := lax) in #check @LambekX86Proof.Flat.main_post

/-- info: @exit_block : ∀ {c : Context} {v : V} {Q : Post} {i j : Nat} {a : IntRegs} {sp : U64} {old : List Byte}
  {src dst : MSSAState} {x : MVReg} {w : UInt64}, Initial c.view c.layout c.prog c.base src → MSSAStar { prog :=
  c.prog } src dst → TraceRel v dst.ioLog → dst.status = RawStatus.running → dst.expr = MSSAExpr.exit x → dst.word x
  = some w → a.gpr.get Gpr.rdi = w.toBitVec → AtCode c i j (rt ArchId.x86_64 "rt_exit" ++ trap ArchId.x86_64) →
  RuntimeWP.Code c.view c.base c.fp v → a.rip = c.pcAt i → Bits.toNat (c.pcAt 318) < 2 ^ 47 → Slot c.fp v sp old →
  v.kernel.space.Apart → a.gpr.get Gpr.rsp = sp + 8#64 → c.base + c.view.baseVaddr + c.view.textBytes.length ≤
  Bits.toNat sp → c.goal = goal c.view c.layout c.prog c.base → c.wp Q a v -/
#guard_msgs (whitespace := lax) in #check @LambekX86Proof.Flat.exit_block

/-- info: @trap_block : ∀ {c : Context} {v : V} {Q : Post} {a : IntRegs} {src dst : MSSAState}, Initial c.view
  c.layout c.prog c.base src → MSSAStar { prog := c.prog } src dst → Safe c.view c.layout c.prog c.base → dst.status
  = RawStatus.running → dst.expr = MSSAExpr.trap → c.wp Q a v -/
#guard_msgs (whitespace := lax) in #check @LambekX86Proof.Flat.trap_block

/-- info: @jp_step : ∀ {c : Context} {s : MSSAState} {ps : MPorts} {body next : MSSAExpr} {fn : MSSAFunc} {key :
  JoinId}, fn ∈ c.prog.funcs → Inside (MSSAExpr.jp key ps body next) fn.body → s.status = RawStatus.running → s.expr
  = MSSAExpr.jp key ps body next → ∀ (env : NativeLower.Scope) (id limit : Nat), have out := Ctrl.install s key ps
  body next; MSSAStep { prog := c.prog, stackLimit := limit } s out ∧ SortedMap.find? out.joins key = some ((List.map
  Prod.fst ps, body), s.loopTarget) ∧ (env.joins.put key (id, ps)).get key = some (id, ps) ∧ ∀ (j : JoinId), j ∈
  joinIds body ++ joinIds next → SortedMap.find? out.joins j = SortedMap.find? s.joins j ∧ (env.joins.put key (id,
  ps)).get j = env.joins.get j -/
#guard_msgs (whitespace := lax) in #check @LambekX86Proof.Flat.jp_step

/-- info: @jmp_step : ∀ {c : Context} {s : MSSAState} {dst : MSSACore} {limit : Nat} {args : List MVReg} {ps :
  MPorts} {body : MSSAExpr} {key : JoinId} {back : MSSALoop}, s.status = RawStatus.running → s.expr = MSSAExpr.jmp
  key args → SortedMap.find? s.joins key = some ((List.map Prod.fst ps, body), back) → (have __src := s.toMSSACore; {
  heap := __src.heap, funcId := __src.funcId, expr := __src.expr, regs := __src.regs, joins := __src.joins,
  loopTarget := back, stackSlots := __src.stackSlots, callStack := __src.callStack, stackUsed := __src.stackUsed,
  nextAddr := __src.nextAddr, status := __src.status, caps := __src.caps, choices := __src.choices, attempts :=
  __src.attempts }).jump (List.map Prod.fst ps, body) args = some dst → MSSAStep { prog := c.prog, stackLimit :=
  limit } s { toMSSACore := dst, ioLog := s.ioLog, mmioLog := s.mmioLog } -/
#guard_msgs (whitespace := lax) in #check @LambekX86Proof.Flat.jmp_step

/-- info: @loop_step : ∀ {c : Context} {s : MSSAState} {dst : MSSACore} {limit : Nat} {args : List MVReg} {ps :
  MPorts} {body : MSSAExpr}, s.status = RawStatus.running → s.expr = MSSAExpr.loop args ps body → (have __src :=
  s.toMSSACore; { heap := __src.heap, funcId := __src.funcId, expr := __src.expr, regs := __src.regs, joins :=
  __src.joins, loopTarget := some (List.map Prod.fst ps, body), stackSlots := __src.stackSlots, callStack :=
  __src.callStack, stackUsed := __src.stackUsed, nextAddr := __src.nextAddr, status := __src.status, caps :=
  __src.caps, choices := __src.choices, attempts := __src.attempts }).jump (List.map Prod.fst ps, body) args = some
  dst → MSSAStep { prog := c.prog, stackLimit := limit } s { toMSSACore := dst, ioLog := s.ioLog, mmioLog :=
  s.mmioLog } -/
#guard_msgs (whitespace := lax) in #check @LambekX86Proof.Flat.loop_step

/-- info: @contLoop_step : ∀ {c : Context} {s : MSSAState} {dst : MSSACore} {limit : Nat} {args : List MVReg} {ps :
  MPorts} {body : MSSAExpr}, s.status = RawStatus.running → s.expr = MSSAExpr.contLoop args → s.loopTarget = some
  (List.map Prod.fst ps, body) → s.jump (List.map Prod.fst ps, body) args = some dst → MSSAStep { prog := c.prog,
  stackLimit := limit } s { toMSSACore := dst, ioLog := s.ioLog, mmioLog := s.mmioLog } -/
#guard_msgs (whitespace := lax) in #check @LambekX86Proof.Flat.contLoop_step

/-- info: @resume_step : ∀ {c : Context} {s : MSSAState} {dst : MSSACore} {limit : Nat} {args : List MVReg} {abi :
  CallABI}, s.status = RawStatus.running → s.expr = MSSAExpr.ret args abi → s.resume args = some dst → MSSAStep {
  prog := c.prog, stackLimit := limit } s { toMSSACore := dst, ioLog := s.ioLog, mmioLog := s.mmioLog } -/
#guard_msgs (whitespace := lax) in #check @LambekX86Proof.Flat.resume_step

/-- info: @transfer_suffix : ∀ {ctx : Ctx} {p : Plan} {args : List MVReg} {ps : MPorts} {id : Nat} {env :
  NativeLower.Scope} {before after : Out}, ctx.arch = ArchId.x86_64 → ctx.f.id = p.fn → transferCode ctx env before
  id ps args = Except.ok after → ∃ moves zero, edgeMoves ctx args ps = Except.ok moves ∧ (zero = [] ∨ zero = upper
  ctx) ∧ after = before.emit (moves ++ zero ++ [NativeInstr.x (PhysInstr.jmp (p.fn, id))]) -/
#guard_msgs (whitespace := lax) in #check @LambekX86Proof.Flat.transfer_suffix

/-- info: @edge_block : ∀ {c : Context} {t : FileRegs} {f : X86.Flags} {v : V} {Q : Post} {i j : Nat} {s : MSSAState}
  {limit : Nat} {p : Plan} {id : Nat} {nextState : MSSAState} {img : ImageOffsets}, MSSAStep { prog := c.prog,
  stackLimit := limit } s nextState → AddressRel c.view c.base img s.heap → Ctrl.Label c p id → Ctrl.Layout c p j →
  AtCode c i j (p.finish [NativeInstr.x (PhysInstr.jmp (p.fn, id))]) → (∀ (y : V), Changes (Table.get t Gpr.rsp) v y
  → Room c (Table.get t Gpr.rsp) y) → (∀ (off : Nat) (u : FileRegs) (f' : X86.Flags) (y : V), MSSAStep { prog :=
  c.prog, stackLimit := limit } s nextState → AddressRel c.view c.base img nextState.heap → Ctrl.Target c (p.dest id)
  off → Keeps t u → Changes (Table.get t Gpr.rsp) v y → c.wp Q { gpr := u, rip := c.pcAt off, flags := f' } y) → c.wp
  Q { gpr := t, rip := c.pcAt i, flags := f } v -/
#guard_msgs (whitespace := lax) in #check @LambekX86Proof.Flat.edge_block
end LambekX86Proof.Flat
