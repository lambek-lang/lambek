import LambekX86Proof.ValFlatStitchLayout
import LambekX86Proof.ValFlatStitchStartup

/-! Enter the main function or its indirect-result wrapper. Only the push
of RBP accesses the stack during the prologue. The reservation itself
makes no promise that addresses below the new RSP are mapped. -/
namespace LambekX86Proof.Flat.Stitch
open LambekBackend
open _root_.X86 _root_.X86.User _root_.X86.User.Linux RuntimeWP Alu Ctrl Startup

variable {c : Context} {first top : Nat} {a : IntRegs} {v : V}

/-- Only the frame specification and link bit occur in the prologue. -/
def entryFrame (f : NativeFunc) : NativeLower.Frame where
  spec := f.frame
  link := linked f
  spills := #[]
  stack := []
  saved := []
  hidden := 0
  result := 0
  packet := 0
  stage := 0
  vecTemp := 0
  temp := 0
  target := 0

def Body (c : Context) (first top : Nat) (a : IntRegs) (v : V) : Post := fun b y =>
  let g := entryFrame c.fn.native
  let bp := stackAt top 16
  b.gpr = entered g bp a.gpr ∧ y = pushed g bp a.gpr v ∧
  (g.link = true → PointsTo y.kernel.space c.fp y.mem .read bp.toNat
    (a.gpr.get .rbp).toBytes) ∧
  Start.LoadedStack c.view c.base first c.fp y top c.launch ∧
  StackGuard y ∧ y.kernel.stack.low * pageBytes + 16 ≤ top ∧
  ReturnSlot c.fp y (stackAt top 8) (c.pcAt 63) ∧
  ∃ block tail rest i j, c.fn.native.blocks = block :: tail ∧ block.id = 0 ∧
    block.code = NativeLower.prologue .x86_64 g ++ rest ∧ b.rip = c.pcAt i ∧
    AtCode c i j rest

theorem enter (start : c.fn.start = c.layout.mainOff)
    (entry : MainEntry c.view c.layout c.base first top c.launch c.fp a v)
    (guarded : StackGuard v) : c.wp (Body c first top a v) a v := by
  obtain ⟨ip,sp,room,stack,ret⟩ := entry
  let g := entryFrame c.fn.native
  let bp := stackAt top 16
  have above : c.base + c.view.bssVaddr ≤ bp.toNat := by
    have low := stack.before
    rw [stack.addr]
    omega
  have space : FrameSpace c g a v bp :=
    ⟨fun _ => stack.slot 16 room (by decide),fun _ => Nat.le_trans stack.after above,
      fun _ => sp.trans (stack.up 8 (by decide)).symm,stack.apart⟩
  obtain ⟨block,tail,rest,i,j,blocks,id,code,prol,more⟩ := entryPrologue c g rfl rfl
  rw [← start] at ip
  refine prologue_block prol stack.code ip space fun _ held flags => .done ?_
  refine ⟨rfl,rfl,held,?_,?_,?_,?_,block,tail,rest,i,j,blocks,id,code,rfl,more⟩
  · change Start.LoadedStack _ _ _ _ (pushed g bp a.gpr v) _ _
    unfold pushed
    split
    · exact stack.write _ _ above
    exact stack
  · change StackGuard (pushed g bp a.gpr v)
    unfold pushed
    split
    · exact guarded.store _ _
    exact guarded
  · change (pushed g bp a.gpr v).kernel.stack.low * pageBytes + 16 ≤ top
    unfold pushed
    split <;> exact room
  · change ReturnSlot c.fp (pushed g bp a.gpr v) _ _
    unfold pushed
    split
    · have enough : 16 ≤ top := Nat.le_trans (Nat.le_add_left _ _) room
      refine {ret with held := ?_}
      exact ret.held.store_outside stack.apart (more := (a.gpr.get .rbp).toBytes)
        (start := bp.toNat) (.inr (by rw [toBytes8,stack.addr,stack.addr]; omega))
    exact ret

/-- A store within a page of the original stack top is either mapped
already or in the gap whose freedom was proved at startup. -/
theorem Body.probe {b y} {p : U64} (here : Body c first top a v b y)
    (align : p.toNat % 8 = 0) (fits : p.toNat + 8 ≤ top) (near : top ≤ p.toNat + pageBytes) :
    Probe c.fp y first top p := by
  obtain ⟨_,_,_,stack,guarded,_,_⟩ := here
  have pages := StackPages.loaded stack
  exact guarded.guardPage.probe pages align fits (Nat.le_trans stack.above near)

theorem Body.stackGuard {b y} (here : Body c first top a v b y) : StackGuard y :=
  here.2.2.2.2.1

end LambekX86Proof.Flat.Stitch
