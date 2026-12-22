import LambekX86Proof.ValFlat
import LambekX86Proof.ValFlatInstrWP
import LambekX86Proof.FlatStackRel

namespace LambekX86Proof.Flat
open LambekBackend LambekBackend.RegAlloc
open LambekSpec hiding Instr
open _root_.X86 _root_.X86.User _root_.X86.User.Linux RuntimeWP

variable {view : ElfView} {layout : FlatLayout} {func : FlatFunc} {site : FlatSite}
  {p : MSSAProg} {fn : MSSAFunc} {pt : Point} {fr : NativeLower.Frame}
  {base : Nat} {img : ImageOffsets} {root : U64} {fp : Footprint} {map : HeapMap}
  {s : MSSAState} {a : IntRegs} {v : V} {ω : Type} {W : World interface ω}
  {e h launch} {goal : TraceSpec interface} {Q : Post}
  {d x y : MVReg} {r rx ry : X86Reg} {limit : Nat}

theorem wordAt (rel : FlatStackRel view base img p fn pt fr root fp map s a v)
    (used : x ∈ pt.uses) (home : (homes fn)[x]?.join = some (.reg (.x86Gpr rx))) :
    ∃ w, s.word x = some w ∧ a.gpr.get (reg rx) = w.toBitVec := by
  obtain ⟨z,u,l,get,bits,loc,atLoc⟩ :=
    rel.regs x (List.mem_append_left _ (List.mem_eraseDups.mpr used))
  cases Option.some.inj (loc.symm.trans home)
  obtain ⟨w, hw, rfl⟩ := Option.map_eq_some_iff.mp bits
  exact ⟨w, by rw [MSSACore.word, get]; exact hw, atLoc⟩

/-- Only use the allocator's live-out clique. No destination is required
to be distinct from an operand that is dead after this instruction. -/
theorem writeReg (ok : checkFlatX86 view p = true)
    (rel : FlatStackRel view base img p fn pt fr root fp map s a v)
    (defs : pt.defs = [d]) (home : (homes fn)[d]?.join = some (.reg (.x86Gpr r)))
    {val : RawVal} {w : U64} (bits : ValRel s.heap val w)
    (stable : ∀ i ∈ pt.through, ∀ q, (homes fn)[i]?.join = some (.remat q) →
      recipe (s.put d val) q = recipe s.toMSSACore q) :
    RegsRel fp v (a.set (reg r) w) (s.put d val) fn fr (a.gpr.get .rsp).toNat pt.liveOut := by
  obtain ⟨_,_,frame,_⟩ := rel.stack.frames
  have clique : pt.defs ++ pt.through ∈ V4.cliques pt := by simp [V4.cliques]
  have through (i) (hi : i ∈ pt.defs ++ pt.through) (ne : i ≠ d) : i ∈ pt.through :=
    (List.mem_append.mp hi).resolve_left (by simp [defs, ne])
  have live : RegsRel fp v a s.toMSSACore fn fr (a.gpr.get .rsp).toNat
      ((pt.defs ++ pt.through).filter (· != d)) := by
    intro i hi
    obtain ⟨mem,ne⟩ := List.mem_filter.mp hi
    apply rel.regs
    unfold Point.liveIn unionLive
    by_cases h : i ∈ pt.uses.eraseDups
    · exact List.mem_append_left _ h
    exact List.mem_append_right _ (List.mem_filter.mpr
      ⟨through i mem (bne_iff_ne.mp ne), by simp [h]⟩)
  have out := alloc_write_preserves (b := a.set (reg r) w) (y := v)
    (checkFlatX86_alloc ok) frame.member frame.point clique (by simp [defs]) home
    rel.apart frame.spills live ⟨rfl,rfl⟩ (fun i hi ne => stable i (through i hi ne)) bits
    (by exact Table.get_set_self ..)
  intro i hi
  apply out
  by_cases eq : i = d
  · simp [eq,defs]
  exact List.mem_append_right _ (List.mem_filter.mpr ⟨hi,by simp [defs,eq]⟩)

/-- The current address and decoded operation must both come from the
checked layout. An operation that sets a register can leave flags arbitrary. -/
structure SiteAt (view : ElfView) (p : MSSAProg) (base : Nat) (a : IntRegs)
    (site : FlatSite) (i : Instr) : Prop where
  valid : checkFlatX86 view p = true
  checked : ∃ l f, flatLayout view p = some l ∧ f ∈ l.funcs ∧ site ∈ f.sites ∧
    resolve view l f site = some i
  here : a.rip = pc view base site.off

theorem SiteAt.ins {i : Instr} (c : SiteAt view p base a site i) :
    At view site.off site.len i := by
  obtain ⟨_,_,eq,hf,hs,hi⟩ := c.checked
  exact checkFlatX86_at c.valid eq hf hs hi

variable (ready : ReadyHost e h .any launch W)
    (rel : FlatStackRel view base img p fn pt fr root fp map s a v)

include ready rel in
theorem scalarStep {i : Instr} {ins : MSSAInstr} {value : Table Gpr U64 → U64}
    (c : SiteAt view p base a site i)
    (enabled : scalarEnabled h.osxsave i = true)
    (sets : WpEnv.Sets i (reg r) value)
    (defs : pt.defs = [d]) (home : (homes fn)[d]?.join = some (.reg (.x86Gpr r)))
    {val : RawVal} (bits : ValRel s.heap val (value a.gpr))
    (step : stepMSSAInstr ⟨p,limit⟩ s.toMSSACore ins = some (s.put d val,[]))
    (stable : ∀ j ∈ pt.through, ∀ q, (homes fn)[j]?.join = some (.remat q) →
      recipe (s.put d val) q = recipe s.toMSSACore q)
    (next : ∀ b : IntRegs, ∀ t,
      stepMSSAInstr ⟨p,limit⟩ s.toMSSACore ins = some (t,[]) →
      b.rip = pc view base (site.off+site.len) →
      RegsRel fp v b t fn fr (a.gpr.get .rsp).toNat pt.liveOut →
      Block h.config fp W goal Q b v) :
    Block h.config fp W goal Q a v := by
  have out := writeReg c.valid rel defs home bits stable
  refine .sets (c.ins.fetch rel.code c.here ready enabled) sets fun flags =>
    next _ _ step rfl ?_
  intro j hj
  obtain ⟨z,u,l,get,hv,loc,atLoc⟩ := out j hj
  refine ⟨z,u,l,get,hv,loc,?_⟩
  cases l with
  | reg r => cases r <;> exact atLoc
  | spill k bank w => cases bank <;> exact atLoc
  | remat => exact atLoc

/-- Convert the low signed product back to the virtual word operation. -/
theorem evalMul (x y : UInt64) :
    (evalAluOp .mul .u64 x y).toBitVec = x.toBitVec * y.toBitVec := by
  apply BitVec.eq_of_toNat_eq
  change ((x.toNat % 2^64 * (y.toNat % 2^64)) % 2^64) % 2^64 =
    (x.toBitVec * y.toBitVec).toNat
  rw [Nat.mod_mod, Nat.mod_eq_of_lt x.toNat_lt, Nat.mod_eq_of_lt y.toNat_lt, BitVec.toNat_mul]
  rfl

theorem evalAdd (x y : UInt64) :
    (evalAluOp .add .u64 x y).toBitVec = x.toBitVec + y.toBitVec := by
  apply BitVec.eq_of_toNat_eq
  change ((x.toNat % 2^64 + (y.toNat % 2^64)) % 2^64) % 2^64 =
    (x.toBitVec + y.toBitVec).toNat
  rw [Nat.mod_mod, Nat.mod_eq_of_lt x.toNat_lt, Nat.mod_eq_of_lt y.toNat_lt, BitVec.toNat_add]
  rfl

private theorem subNat (m x y : Nat) (hx : x < m) (hy : y < m) :
    (x % m + m - y % m) % m % m = (m - y + x) % m := by
  rw [Nat.mod_mod, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy, Nat.add_sub_assoc (Nat.le_of_lt hy),
    Nat.add_comm]

theorem evalSub (x y : UInt64) :
    (evalAluOp .sub .u64 x y).toBitVec = x.toBitVec - y.toBitVec := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub]
  change (evalAluOp .sub .u64 x y).toNat = _
  simp only [evalAluOp, IntWidth.byteWidth, UInt64.toNat_ofNat', UInt64.toNat_toBitVec,
    show 256^8 = 2^64 by decide]
  exact subNat (2^64) x.toNat y.toNat x.toNat_lt y.toNat_lt

/-- A register result advances exactly one virtual instruction. -/
def Continues (p : MSSAProg) (limit : Nat) (s : MSSAState) (ins : MSSAInstr)
    (fn : MSSAFunc) (pt : Point) (fr : NativeLower.Frame) (top : Nat)
    (f : Footprint) (v : V) (target : U64) (k : IntRegs → Prop) : Prop :=
  ∀ b : IntRegs, ∀ t, stepMSSAInstr ⟨p,limit⟩ s.toMSSACore ins = some (t,[]) →
    b.rip = target → RegsRel f v b t fn fr top pt.liveOut → k b

def Stable (s : MSSACore) (fn : MSSAFunc) (pt : Point) (d : MVReg) : Prop :=
  ∀ val, ∀ i ∈ pt.through, ∀ q, (homes fn)[i]?.join = some (.remat q) →
    recipe (s.put d val) q = recipe s q

variable (defs : pt.defs = [d]) (home : (homes fn)[d]?.join = some (.reg (.x86Gpr r)))
    (stable : Stable s.toMSSACore fn pt d)

include ready rel defs home stable in
theorem movabsStep {w : UInt64}
    (c : SiteAt view p base a site (.move (.mov .b64 (.reg (.low (reg r)) (.imm w.toBitVec)))))
    (next : Continues p limit s (.movImm w d) fn pt fr (a.gpr.get .rsp).toNat fp v
      (pc view base (site.off+site.len)) (fun b => Block h.config fp W goal Q b v)) :
    Block h.config fp W goal Q a v :=
  scalarStep ready rel c rfl .movImm defs home (val := .word w) (ins := .movImm w d)
    (limit := limit) rfl rfl (stable _) next

include ready rel defs home stable in
theorem movStep (used : x ∈ pt.uses)
    (src : (homes fn)[x]?.join = some (.reg (.x86Gpr rx)))
    (c : SiteAt view p base a site (movR .b64 (reg r) (reg rx)))
    (next : Continues p limit s (.movReg x d) fn pt fr (a.gpr.get .rsp).toNat fp v
      (pc view base (site.off+site.len)) (fun b => Block h.config fp W goal Q b v)) :
    Block h.config fp W goal Q a v := by
  obtain ⟨z,u,l,get,bits,loc,atLoc⟩ :=
    rel.regs x (List.mem_append_left _ (List.mem_eraseDups.mpr used))
  cases Option.some.inj (loc.symm.trans src)
  have read : a.gpr.get (reg rx) = u := atLoc
  refine scalarStep ready rel c rfl .mov defs home (val := z) (ins := .movReg x d)
    (limit := limit) ?_ ?_ (stable _) next
  · rw [read]; exact bits
  · simp only [stepMSSAInstr, get, bind, Option.bind_some, pure]

/- Word operations with one in-place input. The read precedes the
write even if both virtual inputs name the same register. -/
include ready rel defs home stable in
theorem binaryStep {i : Instr} {op : LambekSpec.AluOp}
    (ux : x ∈ pt.uses) (uy : y ∈ pt.uses)
    (left : (homes fn)[x]?.join = some (.reg (.x86Gpr r)))
    (right : (homes fn)[y]?.join = some (.reg (.x86Gpr ry)))
    (c : SiteAt view p base a site i) (enabled : scalarEnabled h.osxsave i = true)
    (op64 : U64 → U64 → U64)
    (sets : WpEnv.Sets i (reg r) fun t => op64 (t.get (reg r)) (t.get (reg ry)))
    (eval : ∀ a b, (evalAluOp op .u64 a b).toBitVec = op64 a.toBitVec b.toBitVec)
    (next : Continues p limit s (.alu op .u64 x y d) fn pt fr (a.gpr.get .rsp).toNat fp v
      (pc view base (site.off+site.len)) (fun b => Block h.config fp W goal Q b v)) :
    Block h.config fp W goal Q a v := by
  obtain ⟨l,hl,gl⟩ := wordAt rel ux left
  obtain ⟨b,hb,gb⟩ := wordAt rel uy right
  refine scalarStep ready rel c enabled sets defs home
    (val := .word (evalAluOp op .u64 l b)) (ins := .alu op .u64 x y d) (limit := limit)
    ?_ ?_ (stable _) next
  · rw [gl, gb, ← eval]; rfl
  · simp only [stepMSSAInstr, hl, hb, bind, Option.bind_some, pure]

include ready rel defs home stable in
theorem imulImmStep {n : Int} {imm : Bits 32}
    (used : x ∈ pt.uses) (src : (homes fn)[x]?.join = some (.reg (.x86Gpr rx)))
    (exactImm : imm.signExtend 64 = (mssaImm n).toBitVec)
    (c : SiteAt view p base a site (.arithmetic
      (.imulImm .b64 (reg r) (.reg (.low (reg rx))) (imm.signExtend 64) .set)))
    (next : Continues p limit s (.aluImm .mul .u64 n x d) fn pt fr (a.gpr.get .rsp).toNat fp v
      (pc view base (site.off+site.len)) (fun b => Block h.config fp W goal Q b v)) :
    Block h.config fp W goal Q a v := by
  obtain ⟨b,hb,gb⟩ := wordAt rel used src
  refine scalarStep ready rel c rfl .imulImm defs home
    (val := .word (evalAluOp .mul .u64 b (mssaImm n)))
    (ins := .aluImm .mul .u64 n x d) (limit := limit) ?_ ?_ (stable _) next
  · rw [gb, exactImm, ← evalMul]; rfl
  · simp only [stepMSSAInstr, hb, IntWidth.trunc64_u64, bind, Option.bind_some, pure]

end LambekX86Proof.Flat
