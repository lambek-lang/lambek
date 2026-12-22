import LambekX86Proof.ValFlatAnchoredRoute

namespace LambekX86Proof.Flat.Stitch.Branch
open LambekBackend hiding Flags
open LambekSpec hiding Instr
open _root_.X86 _root_.X86.User _root_.X86.User.Linux RuntimeWP Alu Ctrl

variable {p : Plan} {t u : FileRegs} {f : Flags} {v : V} {Q : Post}
  {i j n dest : Nat} {a : IntRegs} {r : X86Reg}

variable {c : ScratchAlu.Site} {id y z arm : Nat} {cc : CondCode}
  {xs ys : NativeLower.Code} {P : Flags → Prop} {ls : List Nat}
  {active : MSSAState → Post} {s : MSSAState}

private theorem targetSum (c : Context) (base dest : Nat) :
    (BitVec.ofNat 64 c.base + BitVec.ofNat 64 base) +
      Bits.ofInt 64 (Int.ofNat (origin c.view+dest) - Int.ofNat base) = c.pcAt dest := by
  rw [Bits.ofInt,Int.sub_eq_add_neg,BitVec.ofInt_add,BitVec.ofInt_neg,
    Int.ofNat_eq_natCast,Int.ofNat_eq_natCast,BitVec.ofInt_natCast,BitVec.ofInt_natCast,
    BitVec.add_assoc,BitVec.add_comm (BitVec.ofNat 64 (origin c.view+dest)),
    ← BitVec.add_assoc (BitVec.ofNat 64 base),← BitVec.sub_eq_add_neg,BitVec.sub_self,BitVec.zero_add]
  simp only [Context.pcAt,pc,Bits.ofNat,origin,BitVec.ofNat_add,BitVec.add_assoc]

private theorem tableRest {c : Context} {y : V} {base : Nat} {bs : List Byte}
    (free : Free r) (target : Target c (p.dest id) dest)
    (sel : ls[(t.get (reg r)).toNat]? = some id)
    (owner : p.fn = c.fn.native.id) (code : Code c.view c.base c.fp y)
    (bytes : tableBytes c.view c.fn base (ls.map fun z => (p.fn,p.dest z)) = some bs)
    (al : (c.base+base)%4 = 0) (low : c.base+base+bs.length < 2^47)
    (held : PointsTo y.kernel.space c.fp y.mem .read (c.base+base) bs)
    (aligned : (t.get .rsp - 8#64).toNat % 8 = 0)
    (small : (t.get .rsp - 8#64).toNat < 2^47)
    (heldIndex : PointsTo y.kernel.space c.fp y.mem .read (t.get .rsp - 8#64).toNat
      (t.get (reg r)).toBytes)
    (post : Span c (atoms (tailAtoms r).tail) i j)
    (k : ∀ u, Keeps t u → Q ⟨u,c.pcAt dest,f⟩ y) :
    c.wp Q ⟨(t.set .r11 (BitVec.ofNat 64 c.base + BitVec.ofNat 64 base)).set .rsp
      (t.get .rsp - 8#64),c.pcAt i,f⟩ y := by
  let top := t.get .rsp
  let ptr := top - 8#64
  let b := reg r
  let index := t.get b
  let start := BitVec.ofNat 64 c.base + BitVec.ofNat 64 base
  have b11 : b ≠ .r11 := mt (reg_inj (x := r) (y := .r11)).mp free.2.1
  rw [tailAtoms,List.tail_cons] at post
  obtain ⟨load,post⟩ := atom_head post rfl
  obtain ⟨add,post⟩ := atom_head post rfl
  obtain ⟨restore,post⟩ := atom_head post rfl
  obtain ⟨jmp,_⟩ := atom_head post rfl
  have link : c.fn.target (p.fn,p.dest id) = some dest := by
    simp [FlatFunc.target,owner,target.1,guard]
  obtain ⟨row,sign⟩ := table_row (n := index.toNat) bytes
    (by rw [List.getElem?_map,sel]; rfl) link
  let delta := Int.ofNat (origin c.view+dest) - Int.ofNat base
  let d := Bits.ofInt 32 delta
  let addr := c.base+base+4*index.toNat
  let word := BitVec.ofNat 64 addr
  have size := congrArg List.length row
  rw [List.length_take,List.length_drop,show d.toBytes.length = 4 by simp [Bits.toBytes]] at size
  have bound : addr < 2^47 := by unfold addr; omega
  have pos : word.toNat = addr := Nat.mod_eq_of_lt (by omega)
  have data := (held.drop (4*index.toNat)).take 4
  rw [row] at data
  have atWord : PointsTo y.kernel.space c.fp y.mem .read word.toNat d.toBytes := pos.symm ▸ data
  have eff : start + (index <<< 2) + 0#64 = word := by
    unfold start word addr
    rw [BitVec.add_zero,← BitVec.ofNat_add,BitVec.ofNat_add (c.base+base)]
    congr 1
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_shiftLeft,BitVec.toNat_ofNat,Nat.shiftLeft_eq,Nat.mul_comm]
  have bsp : b ≠ .rsp := mt (reg_inj (x := r) (y := .rsp)).mp free.2.2
  have idx : ((t.set .r11 start).set .rsp ptr).get b = index := by
    simp [Table.get_set',b11,bsp,index]
  have baseEq : (((t.set .r11 start).set .rsp ptr).set b (d.signExtend 64)).get .r11 = start := by
    rw [Table.get_set',ite_eq_right (Ne.symm b11)]; rfl
  refine .compute (load.fetch code rfl c.ready rfl) fun _ _ _ pl rs =>
    .loadExtend pl rs (.inl rfl) ?_ (by change word.toNat < _; rw [pos]; exact bound)
      .signed .b64 .b32 (v := d) ?_ atWord ?_
  · change start + (((t.set .r11 start).set .rsp ptr).get b <<< 2) + 0#64 = word
    rw [idx,eff]
  · change word.toNat % 4 = 0; rw [pos]; unfold addr; omega
  let u := ((t.set .r11 start).set .rsp ptr).set b (d.signExtend 64)
  refine .compute (add.fetch code rfl c.ready rfl) fun _ _ _ _ _ => .leaSib ?_
  have destEq : u.get .r11 + (u.get b <<< 0) + 0#64 = c.pcAt dest := by
    rw [BitVec.shiftLeft_zero,BitVec.add_zero]
    unfold u
    rw [baseEq,Table.get_set_self,show d.signExtend 64 = _ from sign]
    exact targetSum ..
  change c.wp Q ⟨u.set .r11 (u.get .r11 + (u.get b <<< 0) + 0#64),_,_⟩ y
  rw [destEq]
  have spEq : (u.set .r11 (c.pcAt dest)).get .rsp = ptr := by
    unfold u
    simp [Table.get_set',Ne.symm bsp]
  refine .compute (restore.fetch code rfl c.ready rfl) fun _ _ _ pl rs =>
    .pop pl rs aligned small spEq heldIndex ?_
  let z := (((u.set .r11 (c.pcAt dest)).set .rsp (ptr+8#64)).set b index)
  have ip : z.get .r11 = c.pcAt dest := by
    unfold z
    rw [Table.get_set',ite_eq_right (Ne.symm b11)]; rfl
  refine .compute (jmp.fetch code rfl c.ready rfl) fun _ _ _ _ _ =>
    .jmpIndirect (src := .r11) (by change (z.get .r11).toNat < 2^47; rw [ip]; exact target.2) ?_
  change c.wp Q ⟨z,z.get .r11,f⟩ y
  rw [ip]
  refine .done (k _ ?_)
  intro g _ ne
  by_cases same : g = b
  · subst g; exact Table.get_set_self ..
  by_cases sp : g = .rsp
  · subst g; unfold z
    rw [Table.get_set',ite_eq_right same,Table.get_set_self,sub_up]
  simp [z,u,Table.get_set',same,sp,ne]

theorem tableJump (free : Free r) (label : Label c.ctx p id)
    (sel : ls[(t.get (reg r)).toNat]? = some id) :
    Travel c p (table p r ls) t f id := by
  intro i j v active s l span room tables k
  obtain ⟨dest,target⟩ := label
  let ts := ls.map fun z => (p.fn,p.dest z)
  have shape : p.finish (table p r ls) = [.x (.jmpTable r ts)] := by
    simp only [Plan.finish,Plan.map,table,List.map_cons,List.map_nil,Flow.table_to]
    cases p.next <;> rfl
  rw [shape] at span
  obtain ⟨mid,lea,post⟩ := table_split span
  let top := t.get .rsp
  let ptr := top - 8#64
  let b := reg r
  let index := t.get b
  have site : FlatSite.mk i 7 (.rel (.lea .r11) (.jmpTable ts)) ∈ c.fn.sites := by
    obtain ⟨tpl,eq,sl,_⟩ := lea
    cases eq
    exact sl [] 7 _ [] rfl
  obtain ⟨base,_,lookup,_,_,_,_⟩ := tables v .refl i 7 ts site
  let start := BitVec.ofNat 64 c.run.base + BitVec.ofNat 64 base
  have b11 : b ≠ .r11 := mt (reg_inj (x := r) (y := .r11)).mp free.2.1
  have pushed : (t.set .r11 start).get b = index := by rw [Table.get_set',ite_eq_right b11]
  unfold tailAtoms at post
  obtain ⟨save,post⟩ := atom_head post rfl
  have enough := room.above
  have limit := room.limit
  have pad := room.align
  unfold headroom at enough
  have pos : ptr.toNat = top.toNat-8 := by
    change BitVec.toNat (top - 8#64) = BitVec.toNat top - 8
    rw [BitVec.toNat_sub_of_not_usubOverflow] <;> simp [BitVec.usubOverflow,top,Bits.toNat] at * <;> omega
  have inside : c.cursor ≤ ptr.toNat := by rw [pos]; unfold top; omega
  have high : ptr.toNat+8 ≤ c.run.x.rsp := by rw [pos]; unfold top; omega
  have aligned : ptr.toNat % 8 = 0 := by rw [pos]; unfold top; omega
  have probe := room.reserve.probe inside high aligned
  change c.ctx.layout.tables.lookup i = some base at lookup
  apply Run.Fragment.seq (P := c.run.Fragment active s) _ (fun _ _ h => h)
  refine LinuxBlock.ofBlock (leaRel_block (d := .r11) (addr := Int.ofNat base) lea
    (by rw [address,lookup]; rfl) room.code (.done ?_))
  have attempt := push_or_fault (W := c.run.W) (src := b) probe (room.path.abort room.trace)
    (save.fetch room.code (a := ⟨t.set .r11 start,c.ctx.pcAt mid,f⟩) rfl c.run.ready rfl)
    (sub_up top).symm
  apply Run.Fragment.access attempt
  intro a y stored
  obtain ⟨rfl,write⟩ := room.reserve.write probe inside stored
  have changeV : Writes c t v y := .cons (by rw [pos]; unfold top headroom; omega)
    (by rw [pos]; unfold top; omega) write .refl
  have after := roomAfter room changeV (.refl _)
  obtain ⟨other,bs,loc,bytes,al,low,held⟩ := tables y changeV i 7 ts site
  cases Option.some.inj (loc.symm.trans lookup)
  have heldIndex : PointsTo y.kernel.space c.run.fp y.mem .read ptr.toNat index.toBytes :=
    by have h := write.held; change PointsTo _ _ _ _ _ ((t.set .r11 start).get b).toBytes at h
       rwa [pushed] at h
  refine LinuxBlock.seq (LinuxBlock.ofBlock (Q := c.run.block (c.run.resume active s)) ?_)
    (fun _ _ h => h)
  apply tableRest free target sel l.owner after.code bytes al low held aligned probe.low heldIndex post
  exact fun u h => k _ u _ _ target h changeV

end LambekX86Proof.Flat.Stitch.Branch
