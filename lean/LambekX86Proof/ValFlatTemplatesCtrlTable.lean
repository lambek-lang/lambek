import LambekX86Proof.ValFlatTemplatesCtrlRows
import LambekX86Proof.ValFlatTemplatesCtrlSelect
import LambekX86Proof.ValFlatTemplatesAluAddr

namespace LambekX86Proof.Flat
open LambekBackend hiding Flags
open LambekSpec hiding Instr
open _root_.X86 _root_.X86.User _root_.X86.User.Linux RuntimeWP
open Alu

namespace Ctrl
variable {c : Context} {t u : FileRegs} {f : Flags} {v : V} {Q : Post}
  {i j n dest : Nat} {a : IntRegs} {r : X86Reg}

open LambekBackend.X86 (Atom push pop)
variable {p : Plan} {ls : List Nat} {id : Nat}

def table (p : Plan) (r : X86Reg) (ls : List Nat) : NativeLower.Code :=
  [.x (.jmpTable r (ls.map fun k => (p.fn,k)))]

private theorem table_end (fn k r ts) (pre : NativeLower.Code) :
    Flow.fallthrough fn k (pre ++ [NativeInstr.x (.jmpTable r ts)]) =
      pre ++ [NativeInstr.x (.jmpTable r ts)] := by
  rw [Flow.fall_eq,List.getLast?_append]; rfl

theorem table_stable (p r ls) : StableEnd p (table p r ls) := by
  intro pre
  simp only [Plan.finish,Plan.map,List.map_append,table,List.map_cons,List.map_nil,Flow.table_to]
  cases p.next with
  | none => rfl
  | some k =>
    dsimp only
    rw [table_end]; rfl

def tailAtoms (r : X86Reg) : LambekBackend.X86.Code :=
  [push r,.mem .sx .u32 r .r11 0 (some (r,.four)),
   .mem .lea .u64 .r11 .r11 0 (some (r,.one)),pop r,.group .jmp .r11]

theorem table_split {ts} (span : AtCode c i j [.x (.jmpTable r ts)]) :
    ∃ k, Span c (some [(7,.rel (.lea .r11) (.jmpTable ts))]) i k ∧
      Span c (atoms (tailAtoms r)) k j := by
  apply Span.cut
  obtain ⟨tpl,eq,sl,last⟩ := span
  refine ⟨tpl,?_,sl,last⟩
  rw [native_single,template] at eq
  simp only [bind,pure,Option.bind_eq_some_iff,Option.some.injEq,
    LambekBackend.X86.lower,LambekBackend.X86.table] at eq
  obtain ⟨_,_,_,_,_,_,pre,hpre,more,hmore,rfl⟩ := eq
  cases hpre
  unfold cat
  simp only [bind,pure,Option.bind_some]
  rw [show atoms (tailAtoms r) = some more from hmore]
  rfl

private theorem targetSum (c : Context) (base dest : Nat) :
    (BitVec.ofNat 64 c.base + BitVec.ofNat 64 base) +
      Bits.ofInt 64 (Int.ofNat (origin c.view+dest) - Int.ofNat base) = c.pcAt dest := by
  rw [Bits.ofInt,Int.sub_eq_add_neg,BitVec.ofInt_add,BitVec.ofInt_neg,
    Int.ofNat_eq_natCast,Int.ofNat_eq_natCast,BitVec.ofInt_natCast,BitVec.ofInt_natCast,
    BitVec.add_assoc,BitVec.add_comm (BitVec.ofNat 64 (origin c.view+dest)),
    ← BitVec.add_assoc (BitVec.ofNat 64 base),← BitVec.sub_eq_add_neg,BitVec.sub_self,BitVec.zero_add]
  simp only [Context.pcAt,pc,Bits.ofNat,origin,BitVec.ofNat_add,BitVec.add_assoc]

theorem table_block (free : Free r) (label : Label c p id)
    (sel : ls[(t.get (reg r)).toNat]? = some id) :
    Reaches c p (table p r ls) t f id := by
  intro i j v Q l span room k
  obtain ⟨dest,target⟩ := label
  let ts := ls.map fun z => (p.fn,p.dest z)
  have shape : p.finish (table p r ls) = [.x (.jmpTable r ts)] := by
    simp only [Plan.finish,Plan.map,table,List.map_cons,List.map_nil,Flow.table_to]
    cases p.next <;> rfl
  rw [shape] at span
  obtain ⟨_,lea,post⟩ := table_split span
  have before := room v (.refl _)
  let top := t.get .rsp
  let ptr := top - 8#64
  let b := reg r
  let index := t.get b
  obtain ⟨_,slot⟩ := before.slot 8 (.inl rfl)
  have site : FlatSite.mk i 7 (.rel (.lea .r11) (.jmpTable ts)) ∈ c.fn.sites := by
    obtain ⟨tpl,eq,sl,_⟩ := lea
    cases eq
    exact sl [] 7 _ [] rfl
  obtain ⟨base,_,lookup,_,_,_,_⟩ := before.tables i 7 ts site
  let start := BitVec.ofNat 64 c.base + BitVec.ofNat 64 base
  have b11 : b ≠ .r11 := mt (reg_inj (x := r) (y := .r11)).mp free.2.1
  have pushed : (t.set .r11 start).get b = index := by rw [Table.get_set',ite_eq_right b11]
  let y := storeAt v ptr ((t.set .r11 start).get b)
  have changeV : Changes top v y := .push _ 8 (.inl rfl)
  have after := room y changeV
  obtain ⟨other,bs,loc,bytes,al,low,held⟩ := after.tables i 7 ts site
  cases Option.some.inj (lookup.symm.trans loc)
  have link : c.fn.target (p.fn,p.dest id) = some dest := by
    simp [FlatFunc.target,l.owner,target.1,guard]
  obtain ⟨row,sign⟩ := table_row (n := index.toNat) bytes
    (by unfold ts; rw [List.getElem?_map,sel]; rfl) link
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
  have heldIndex : PointsTo y.kernel.space c.fp y.mem .read ptr.toNat index.toBytes :=
    by unfold y; rw [pushed]; exact slot.saved before.apart _
  unfold tailAtoms at post
  obtain ⟨save,post⟩ := atom_head post rfl
  obtain ⟨load,post⟩ := atom_head post rfl
  obtain ⟨add,post⟩ := atom_head post rfl
  obtain ⟨restore,post⟩ := atom_head post rfl
  obtain ⟨jmp,_⟩ := atom_head post rfl
  refine leaRel_block (d := .r11) (addr := Int.ofNat base) lea (by rw [address,lookup]; rfl)
    before.code ?_
  refine .compute (save.fetch before.code rfl c.ready rfl) fun _ _ _ pl rs =>
    .push pl rs slot.aligned slot.low (sub_up top).symm slot.write slot.size ?_
  refine .compute (load.fetch after.code rfl c.ready rfl) fun _ _ _ pl rs =>
    .loadExtend pl rs (.inl rfl) ?_ (by change word.toNat < _; rw [pos]; exact bound)
      .signed .b64 .b32 (v := d) ?_ atWord ?_
  · change start + (((t.set .r11 start).set .rsp ptr).get b <<< 2) + 0#64 = word
    rw [idx,eff]
  · change word.toNat % 4 = 0; rw [pos]; unfold addr; omega
  let u := ((t.set .r11 start).set .rsp ptr).set b (d.signExtend 64)
  refine .compute (add.fetch after.code rfl c.ready rfl) fun _ _ _ _ _ => .leaSib ?_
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
  refine .compute (restore.fetch after.code rfl c.ready rfl) fun _ _ _ pl rs =>
    .pop pl rs slot.aligned slot.low spEq heldIndex ?_
  let z := (((u.set .r11 (c.pcAt dest)).set .rsp (ptr+8#64)).set b index)
  have ip : z.get .r11 = c.pcAt dest := by
    unfold z
    rw [Table.get_set',ite_eq_right (Ne.symm b11)]; rfl
  refine .compute (jmp.fetch after.code rfl c.ready rfl) fun _ _ _ _ _ =>
    .jmpIndirect (src := .r11) (by change (z.get .r11).toNat < 2^47; rw [ip]; exact target.2) ?_
  change c.wp Q ⟨z,z.get .r11,f⟩ y
  rw [ip]
  refine k _ _ _ _ target ?_ changeV
  intro g _ ne
  by_cases same : g = b
  · subst g; exact Table.get_set_self ..
  by_cases sp : g = .rsp
  · subst g; unfold z
    rw [Table.get_set',ite_eq_right same,Table.get_set_self,sub_up]
  simp [z,u,Table.get_set',same,sp,ne]

end Ctrl
end LambekX86Proof.Flat
