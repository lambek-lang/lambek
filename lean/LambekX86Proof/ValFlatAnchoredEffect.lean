import LambekX86Proof.ValFlatAnchoredUnary
import LambekX86Proof.ValFlatAnchoredSources

/-! Scalar postconditions for the Linux instruction semantics. The limits
on private writes distinguish pushes from the signed division mask. -/
namespace LambekX86Proof.Flat.Stitch.ScratchAlu
open LambekBackend hiding Flags
open LambekSpec hiding Instr
open _root_.X86 _root_.X86.User _root_.X86.User.Linux RuntimeWP Alu

structure Site where
  view : ElfView
  layout : FlatLayout
  prog : MSSAProg
  run : Stitch.Run view layout prog
  state : MSSAState
  fn : FlatFunc
  mem : fn ∈ layout.funcs
  cursor : Nat

abbrev Site.ctx (c : Site) := c.run.context c.fn c.mem
abbrev Site.space (c : Site) (v : V) (t : FileRegs) :=
  Room c.run c.state v c.cursor (t.get .rsp).toNat headroom

abbrev Dirty (c : Site) (lo hi : Nat) (v y : V) :=
  Stores c.run.fp c.run.x.frames c.run.x.rsp c.cursor lo hi v y

def dirty (c : Site) (top off : Nat) (sign : Bool) (v y : V) :=
  if sign then Dirty c (top+off) (top+off+8) v y else Dirty c (top-headroom) top v y

def Exec (c : Site) (i j : Nat) (v : V) (t : FileRegs) (post : FileRegs → V → Prop) : Prop :=
  ∀ ⦃Q : Post⦄ ⦃f : Flags⦄, (∀ u y flags, Code c.view c.run.base c.run.fp y →
    post u y → c.run.block Q ⟨u,c.ctx.pcAt j,flags⟩ y) →
    c.run.block Q ⟨t,c.ctx.pcAt i,f⟩ v

def Done (c : Site) (i j : Nat) (v : V) (t : FileRegs) (ctx : NativeLower.Ctx)
    (op : MSSAInstr) (s s' : MSSACore) (log : List UInt64) :=
  s'.heap = s.heap ∧ log = [] ∧ Exec c i j v t (fun u y =>
    Assigned ctx op s' t u ∧ dirty c (t.get .rsp).toNat ctx.fr.temp (needsTemp op) v y)

def ValueExec (c : Site) (i j : Nat) (v : V) (t : FileRegs) (z : X86Reg) (value : U64) :=
  Exec c i j v t (fun u y => u.get (reg z) = value ∧ Framed t u [reg z,.r10,.r11] ∧
    Dirty c ((t.get .rsp).toNat-headroom) (t.get .rsp).toNat v y)

variable {ctx : NativeLower.Ctx} {op : MSSAInstr} {s s' : MSSACore} {log : List UInt64}
  {t : FileRegs} {z : X86Reg} {d : MVReg} {v : V} {c : Site} {i j : Nat} {xs : NativeLower.Code}
  {value : U64} {val : RawVal} {w : UInt64}

structure Setup (c : Site) (v : V) (t : FileRegs) (ctx : NativeLower.Ctx)
    (s : MSSACore) : Prop where
  arch : ctx.arch = .x86_64
  room : c.space v t
  image : ∃ img, AddressRel c.view 0 img c.layout.heap ∧ AddressRel c.view c.run.base img s.heap
  member : ctx.f ∈ c.prog.funcs
  stack : Locals (requirements c.prog ctx.f).stack ctx.fr (t.get .rsp).toNat s.heap s.stackSlots
  caps : s.caps = fun _ => false

theorem Setup.localAddr (env : Setup c v t ctx s)
    {k l sz : Nat} (hit : s.stackSlots.lookup k = some (l,sz)) :
    ∃ n, ctx.stackOff k = .ok n ∧ mssaBits s.heap (.ptr l 0) =
      some (UInt64.ofNat ((t.get .rsp).toNat+n)) := by
  obtain ⟨n,b,off,live,_,base,_⟩ := env.stack.slot _ _ _ (lookupMember hit)
  refine ⟨n,by rw [NativeLower.Ctx.stackOff,off]; rfl,?_⟩
  rw [mssaBits,live.1]
  change some (UInt64.ofNat b.baseAddr) = _
  rw [base]

theorem Writes.exec (h : Writes (native xs) t z value) (span : Span c.ctx (native xs) i j)
    (room : c.space v t) : ValueExec c i j v t z value := by
  obtain ⟨u,run,eq,rest⟩ := h
  intro Q f k
  exact run span room fun y flags mem => k u y flags
    (mem.code room.code (Nat.le_trans room.below (Nat.le_sub_of_add_le room.above))) ⟨eq,rest,mem⟩

theorem donePut (defs : op.defs = [d]) (dst : ctx.reg d true = .ok (.x86Gpr z))
    (bits : mssaBits s.heap val = some w)
    (step : some (s.put d val, ([] : List UInt64)) = some (s',log))
    (work : Exec c i j v t (fun u y => u.get (reg z) = w.toBitVec ∧
      Framed t u (reg z :: scratchRegs op) ∧
      dirty c (t.get .rsp).toNat ctx.fr.temp (needsTemp op) v y)) :
    Done c i j v t ctx op s s' log := by
  cases step
  refine ⟨rfl,rfl,?_⟩
  intro Q f next
  apply work
  rintro u y flags code ⟨eq,frame,mem⟩
  refine next _ _ flags code ⟨⟨?_,?_⟩,mem⟩
  · intro x hx
    rw [defs,List.mem_singleton] at hx
    subst x
    refine ⟨z,w,dst,?_,eq⟩
    simp only [MSSACore.word,MSSACore.put,SortedMap.find?_insert_same]
    exact bits
  · intro g free other
    apply frame
    rw [List.mem_cons]
    exact fun h => h.elim (other d (by simp [defs]) z dst) free

theorem doneWord (defs : op.defs = [d]) (scratch : scratchRegs op = [.r10,.r11])
    (temp : needsTemp op = false) (dst : ctx.reg d true = .ok (.x86Gpr z))
    (step : some (s.put d (.word w), ([] : List UInt64)) = some (s',log))
    (work : ValueExec c i j v t z w.toBitVec) : Done c i j v t ctx op s s' log := by
  apply donePut (w := w) defs dst rfl step
  rw [scratch,temp]
  exact work

theorem ValueExec.direct (code : RuntimeWP.Code c.view c.run.base c.run.fp v)
    (run : ∀ {Q : Post} {f : Flags}, c.ctx.wp Q ⟨t.set (reg z) value,c.ctx.pcAt j,f⟩ v →
      c.ctx.wp Q ⟨t,c.ctx.pcAt i,f⟩ v) : ValueExec c i j v t z value := by
  intro Q f next
  refine (LinuxBlock.ofBlock (run (Q := c.run.block Q) (f := f) (.done ?_))).seq (fun _ _ h => h)
  refine next _ _ f code ⟨Table.get_set_self ..,?_,.refl⟩
  intro g h
  simp at h
  simp [Table.get_set',h.1]

end LambekX86Proof.Flat.Stitch.ScratchAlu
