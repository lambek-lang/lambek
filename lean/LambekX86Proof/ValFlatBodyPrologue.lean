import LambekX86Proof.ValFlatBodyEntry

/-! Enter the main function after a startup wrapper. Preserve the
hidden destination across the prologue, including dynamic alignment. -/
namespace LambekX86Proof.Flat.Stitch
open LambekBackend
open _root_.X86 _root_.X86.User _root_.X86.User.Linux RuntimeWP Alu Ctrl

variable {view : ElfView} {l : FlatLayout} {m : MSSAProg} {r : Run view l m}
  {t : MSSAState} {a b : IntRegs} {v y : V} {bp : U64} {c : Context}

structure Prologue (c : Context) (a : IntRegs) (v : V) (bp : U64) (b : IntRegs) (y : V) :
    Prop where
  addr : bp.toNat + 8 = (a.gpr.get .rsp).toNat
  aligned : bp.toNat % 16 = 0
  above : c.base + c.view.baseVaddr + c.view.textBytes.length ≤ bp.toNat
  regs : b.gpr = entered (entryFrame c.fn.native) bp a.gpr
  store : y = pushed (entryFrame c.fn.native) bp a.gpr v
  held : linked c.fn.native = true →
    PointsTo y.kernel.space c.fp y.mem .read bp.toNat (a.gpr.get .rbp).toBytes
  code : Code c.view c.base c.fp y
  cursor : ∃ block tail rest i j, c.fn.native.blocks = block :: tail ∧ block.id = 0 ∧
    block.code = NativeLower.prologue .x86_64 (entryFrame c.fn.native) ++ rest ∧
    b.rip = c.pcAt i ∧ AtCode c i j rest

theorem Prologue.hidden (p : Prologue c a v bp b y) : b.gpr.get .r10 = a.gpr.get .r10 := by
  rw [p.regs]
  unfold entered
  split <;> rfl

theorem Prologue.trace (p : Prologue c a v bp b y) : y.trace = v.trace := by
  rw [p.store]
  unfold pushed
  split <;> rfl

theorem runPrologue (c : Context)
    (room : PushSpace c.fp v (c.base + c.view.baseVaddr + c.view.textBytes.length)
      (a.gpr.get .rsp)) (apart : v.kernel.space.Apart)
    (code : Code c.view c.base c.fp v) (ip : a.rip = c.pcAt c.fn.start) :
    c.wp (fun b y => ∃ bp, Prologue c a v bp b y) a v := by
  obtain ⟨bp,addr,align,above,slot⟩ := room
  have up : a.gpr.get .rsp = bp + 8#64 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add,Nat.mod_eq_of_lt]
    · exact addr.symm
    change bp.toNat + 8 < 2^64
    rw [addr]
    exact (a.gpr.get .rsp).isLt
  let g := entryFrame c.fn.native
  have space : FrameSpace c g a v bp :=
    ⟨fun _ => slot,fun _ => above,fun _ => up,apart⟩
  obtain ⟨block,tail,rest,i,j,blocks,id,body,start,more⟩ := entryPrologue c g rfl rfl
  refine prologue_block start code ip space fun cy held flags => .done ?_
  exact ⟨bp,addr,align,above,rfl,rfl,held,cy,block,tail,rest,i,j,blocks,id,body,rfl,more⟩

namespace Run

def Wrapped (r : Run view l m) (t : MSSAState) : Post := fun b y =>
  ∃ (fn : MSSAFunc) (f : FlatFunc) (mem : f ∈ l.funcs), ∃ a v bp,
    r.Main fn t ∧ f.native.id = fn.id ∧ a.rip = pc view r.base f.start ∧
    r.CheckedIndirect t a v ∧ Prologue (r.context f mem) a v bp b y ∧
    b.gpr.get .r10 = a.gpr.get .r10 ∧ TraceRel y t.ioLog

theorem CheckedIndirect.enter (entry : r.CheckedIndirect t a v) {Q : Post}
    (tail : ∀ b y, r.Wrapped t b y → r.block Q b y) : r.block Q a v := by
  have keep := entry
  obtain ⟨fn,w,mw,f,g,off,sp,saved,main,mem,id,_,_,_,_,room,_,_,_,ip,rsp,_,_,_,trace,
    frame,_⟩ := entry
  rw [← rsp] at room
  have step := runPrologue (r.context f mem) (a := a) room
    frame.reservation.pages.apart frame.code ip
  refine (LinuxBlock.ofBlock step).seq ?_
  rintro b y ⟨bp,p⟩
  refine tail b y ⟨fn,f,mem,a,v,bp,main,id,ip,keep,p,p.hidden,?_⟩
  unfold TraceRel
  rw [p.trace]
  exact trace

end Run
end LambekX86Proof.Flat.Stitch
