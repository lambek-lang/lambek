import LambekX86Proof.ValFlatTemplatesAluConst

namespace LambekX86Proof.Flat.Alu
open LambekBackend hiding Flags
open LambekSpec hiding Instr
open _root_.X86 _root_.X86.User _root_.X86.User.Linux RuntimeWP
open LambekBackend.X86 (Atom)

def PureInstr : MSSAInstr → Prop
  | .movImm .. | .movReg .. | .slotCast .. | .leaAddr .. | .alu .. | .aluImm ..
  | .unop .. | .divNz .. | .divConst .. | .select .. | .ptrEq .. | .fnAddr ..
  | .depPreserve .. | .hasFeat .. => True
  | _ => False

def needsTemp : MSSAInstr → Bool
  | .divConst _ _ _ _ s .. => s
  | _ => false

def scratchRegs : MSSAInstr → List Gpr
  | .divConst d _ _ _ s .. => temps d s
  | .depPreserve .. => []
  | _ => [.r10,.r11]

def args (op : MSSAInstr) : List MVReg :=
  match op with
  | .depPreserve .. => []
  | _ => op.uses

def Inputs (ctx : NativeLower.Ctx) (t : FileRegs) (s : MSSACore) (op : MSSAInstr) :=
  ∀ x ∈ args op, ∃ r : X86Reg, ∃ w : UInt64, ctx.reg x = .ok (.x86Gpr r) ∧ Usable r ∧
    s.word x = some w ∧ t.get (reg r) = w.toBitVec

def Outputs (ctx : NativeLower.Ctx) (op : MSSAInstr) :=
  ∀ x ∈ op.defs, ∃ r, ctx.reg x true = .ok (.x86Gpr r) ∧ Usable r

/-- Reloads need only realize each live source home at the register chosen by Ctx.reg. -/
theorem Inputs.ofRegsRel {ctx : NativeLower.Ctx} {t : FileRegs} {s : MSSACore} {op : MSSAInstr}
    {fp : Footprint} {v : V} {a : IntRegs} {live : List MVReg}
    (regs : RegsRel fp v a s ctx.f ctx.fr (a.gpr.get .rsp).toNat live)
    (uses : ∀ x ∈ args op, x ∈ live)
    (placed : ∀ x ∈ args op, ∀ loc w, (RegAlloc.homes ctx.f)[x]?.join = some loc →
      HomeRel fp v a s ctx.fr (a.gpr.get .rsp).toNat w loc →
      ∃ r, ctx.reg x = .ok (.x86Gpr r) ∧ Usable r ∧ t.get (reg r) = w) :
    Inputs ctx t s op := by
  intro x mem
  obtain ⟨val,w,loc,src,rel,home,held⟩ := regs x (uses x mem)
  obtain ⟨r,eq,free,get⟩ := placed x mem loc w home held
  obtain ⟨word,bits,rfl⟩ := Option.map_eq_some_iff.mp rel
  exact ⟨r,word,eq,free,by rw [MSSACore.word,src]; exact bits,get⟩

def Assigned (ctx : NativeLower.Ctx) (op : MSSAInstr) (s' : MSSACore) (t u : FileRegs) :=
  (∀ d ∈ op.defs, ∃ r w, ctx.reg d true = .ok (.x86Gpr r) ∧ s'.word d = some w ∧
    u.get (reg r) = w.toBitVec) ∧
  ∀ g, g ∉ scratchRegs op → (∀ d ∈ op.defs, ∀ r, ctx.reg d true = .ok (.x86Gpr r) →
    g ≠ reg r) → u.get g = t.get g

def Done (c : Context) (i j : Nat) (v : V) (t : FileRegs) (ctx : NativeLower.Ctx)
    (op : MSSAInstr) (s s' : MSSACore) (log : List UInt64) :=
  s'.heap = s.heap ∧ log = [] ∧ Exec c i j v t (fun u y =>
    Assigned ctx op s' t u ∧ dirty (t.get .rsp).toNat ctx.fr.temp (needsTemp op) v y)

def ValueExec (c : Context) (i j : Nat) (v : V) (t : FileRegs) (z : X86Reg) (value : U64) :=
  Exec c i j v t (fun u y => u.get (reg z) = value ∧ Framed t u [reg z,.r10,.r11] ∧
    Changes ((t.get .rsp).toNat-headroom) (t.get .rsp).toNat v y)

variable {ctx : NativeLower.Ctx} {op : MSSAInstr} {s s' : MSSACore} {log : List UInt64}
  {t : FileRegs} {z : X86Reg} {d : MVReg} {v : V} {c : Context} {i j : Nat} {xs : NativeLower.Code}
  {value : U64} {val : RawVal} {w : UInt64}

theorem Writes.exec (h : Writes (native xs) t z value) (span : Span c (native xs) i j)
    (room : Space c v (t.get .rsp).toNat headroom) : ValueExec c i j v t z value := by
  obtain ⟨u,run,eq,rest⟩ := h
  intro Q f k
  exact run span room fun y flags code mem => k u y flags code ⟨eq,rest,mem⟩

theorem donePut (defs : op.defs = [d]) (dst : ctx.reg d true = .ok (.x86Gpr z))
    (bits : mssaBits s.heap val = some w)
    (step : some (s.put d val, ([] : List UInt64)) = some (s',log))
    (work : Exec c i j v t (fun u y => u.get (reg z) = w.toBitVec ∧
      Framed t u (reg z :: scratchRegs op) ∧
      dirty (t.get .rsp).toNat ctx.fr.temp (needsTemp op) v y)) :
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

theorem ValueExec.direct (code : RuntimeWP.Code c.view c.base c.fp v)
    (run : ∀ {Q : Post} {f : Flags}, c.wp Q ⟨t.set (reg z) value,c.pcAt j,f⟩ v →
      c.wp Q ⟨t,c.pcAt i,f⟩ v) : ValueExec c i j v t z value := by
  intro Q f next
  apply run
  refine next _ _ f code ⟨Table.get_set_self ..,?_,.refl⟩
  intro g h
  simp at h
  simp [Table.get_set',h.1]

end LambekX86Proof.Flat.Alu
