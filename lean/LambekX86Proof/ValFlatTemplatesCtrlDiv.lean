import LambekX86Proof.ValFlatTemplatesCtrlCompare

namespace LambekX86Proof.Flat
open LambekBackend hiding Flags
open LambekSpec hiding Instr
open _root_.X86 _root_.X86.User _root_.X86.User.Linux RuntimeWP
open Alu

namespace Ctrl
variable {c : Context} {t u : FileRegs} {f : Flags} {v : V} {Q : Post}
  {i j n dest : Nat} {a : IntRegs} {r : X86Reg}

open LambekBackend.X86 (Atom push pop mov)
variable {p : Plan}

theorem atom_head {z : Atom} {zs ins} (span : Span c (atoms (z::zs)) i j)
    (dec : atom z = some ins) :
    At c.view i z.bytes.length ins ∧ Span c (atoms zs) (i+z.bytes.length) j := by
  obtain ⟨_,one,tail⟩ := Span.cut (xs := atoms [z]) (ys := atoms zs)
    (by rw [← atoms_append]; exact span)
  simp only [atoms,List.mapM_cons,dec,List.mapM_nil,bind,pure,Option.bind_some] at one
  obtain ⟨ins,rfl⟩ := one.one
  exact ⟨ins,tail⟩

theorem sub_up (u : U64) : u - 8#64 + 8#64 = u := BitVec.sub_add_cancel ..

theorem div_block (free : Free r) (nz : t.get .r11 ≠ 0#64)
    (span : AtCode c i j [.x (.divNz true false .r10 r .r11)])
    (room : ∀ y, Changes (t.get .rsp) v y → Room c (t.get .rsp) y)
    (k : ∀ u g y, Keeps t u → Changes (t.get .rsp) v y →
      u.get .r10 = t.get (reg r) % t.get .r11 → c.wp Q ⟨u,c.pcAt j,g⟩ y) :
    c.wp Q ⟨t,c.pcAt i,f⟩ v := by
  have s := span.plain (a := LambekBackend.X86.divide true false .r10 r .r11) rfl
  have form : LambekBackend.X86.divide true false .r10 r .r11 =
      [push .rax,push .rdx] ++ LambekBackend.X86.copy .rax r ++
        [.rr .bxor .u32 .rdx .rdx,.group .div .r11,mov .r10 .rdx,pop .rdx,pop .rax] := by
    cases r <;> first | rfl | exact False.elim (free.2.1 rfl) | exact False.elim (free.2.2 rfl)
  rw [form,List.append_assoc,List.cons_append,List.cons_append,List.nil_append] at s
  obtain ⟨pushA,s⟩ := atom_head s rfl
  obtain ⟨pushD,s⟩ := atom_head s rfl
  rw [atoms_append] at s
  obtain ⟨_,copy,s⟩ := s.cut
  obtain ⟨clear,s⟩ := atom_head s rfl
  obtain ⟨divide,s⟩ := atom_head s rfl
  obtain ⟨move,s⟩ := atom_head s rfl
  obtain ⟨popD,s⟩ := atom_head s rfl
  obtain ⟨popA,s⟩ := atom_head s rfl
  rw [s.empty] at k
  let top := t.get .rsp
  let a := top - 8#64
  let b := top - 16#64
  let v1 := storeAt v a (t.get .rax)
  let v2 := storeAt v1 b (t.get .rdx)
  have m1 : Changes top v v1 := .push _ 8 (.inl rfl)
  have m2 : Changes top v v2 := m1.trans (.push _ 16 (.inr rfl))
  have before := room v (.refl _)
  have mid := room v1 m1
  have after := room v2 m2
  obtain ⟨_,sa⟩ := before.slot 8 (.inl rfl)
  obtain ⟨_,sb⟩ := mid.slot 16 (.inr rfl)
  have up : b + 8#64 = a := by
    change top - (8#64 + 8#64) + 8#64 = _
    rw [← BitVec.sub_sub,BitVec.sub_add_cancel]
  have heldA : PointsTo v2.kernel.space c.fp v2.mem .read a.toNat (t.get .rax).toBytes := by
    have old : PointsTo v1.kernel.space c.fp v1.mem .read a.toNat (t.get .rax).toBytes :=
      sa.saved before.apart _
    apply old.store_outside mid.apart
    right
    rw [toBytes8]
    have enough : 16 ≤ BitVec.toNat top := before.enough
    change BitVec.toNat (top - 16#64) + 8 ≤ BitVec.toNat (top - 8#64)
    rw [BitVec.toNat_sub_of_not_usubOverflow,BitVec.toNat_sub_of_not_usubOverflow] <;>
      simp [BitVec.usubOverflow] <;> omega
  have heldD : PointsTo v2.kernel.space c.fp v2.mem .read b.toNat (t.get .rdx).toBytes :=
    sb.saved mid.apart _
  let u := (t.set .rsp a).set .rsp b
  have read : u.get (reg r) = t.get (reg r) := by
    unfold u
    have ne : reg r ≠ .rsp := mt (reg_inj (x := r) (y := .rsp)).mp free.2.2
    rw [set_twice,Table.get_set',ite_eq_right ne]
  refine .compute (pushA.fetch before.code rfl c.ready rfl) fun _ _ _ pl rs =>
    .push pl rs sa.aligned sa.low (sub_up top).symm sa.write sa.size
      (.compute (pushD.fetch mid.code rfl c.ready rfl) fun _ _ _ pl rs =>
        .push pl rs sb.aligned sb.low up.symm sb.write sb.size ?_)
  refine Effect.copy u .rax r _ copy after.code fun _ _ =>
    .sets (clear.fetch after.code rfl c.ready rfl) .xor32 fun _ =>
    .compute (divide.fetch after.code rfl c.ready rfl) fun _ _ _ _ _ =>
    .div read rfl rfl nz fun g =>
    .compute (move.fetch after.code rfl c.ready rfl) fun _ _ _ _ _ =>
    .movScalar .b64 .r10 (.reg (.low .rdx))
      (.compute (popD.fetch after.code rfl c.ready rfl) fun _ _ _ pl rs =>
        .pop pl rs sb.aligned sb.low rfl heldD
          (.compute (popA.fetch after.code rfl c.ready rfl) fun _ _ _ pl rs =>
            .pop pl rs sa.aligned sa.low up heldA (k _ _ _ ?_ m2 rfl)))
  intro z h _
  cases z <;> first | rfl | contradiction | exact sub_up top

theorem test_zero (x : X86Reg) (ne : x ≠ .r11) :
    Produces p (immCmp x 0) t (fun f => f.zf = ((t.get (reg x)).toNat == 0)) := by
  apply (cmpN p t x 0 ne).imp
  rintro _ ⟨_,rfl⟩
  rw [WpEnv.cmp_zf]
  exact Bool.eq_iff_iff.mpr (by rw [beq_iff_eq,← BitVec.toNat_inj,beq_iff_eq]; rfl)

theorem literal (p : Plan) (n : Nat) (t : FileRegs) :
    Effect (native (p.map (NativeLower.literal (.x86Gpr .r11) n))) t
      (t.set .r11 (BitVec.ofNat 64 n)) := by
  have eq : p.map (NativeLower.literal (.x86Gpr .r11) n) =
      NativeLower.literal (.x86Gpr .r11) n := by
    rw [NativeLower.literal]
    split <;> first | rfl | split <;> rfl
  rw [eq]
  exact Effect.literal t .r11 n

theorem keep11 (n : U64) : Keeps t (t.set .r11 n) := by
  intro g _ h
  rw [Table.get_set',ite_eq_right h]

theorem keep10 (n : U64) : Keeps t (t.set .r10 n) := by
  intro g h _
  rw [Table.get_set',ite_eq_right h]

theorem div_test (free : Free r) (pos : 0 < n) (small : n < 2^64) :
    Produces p (NativeLower.literal (.x86Gpr .r11) n ++ [.x (.divNz true false .r10 r .r11)] ++
      immCmp .r10 0) t (fun f => f.zf = ((t.get (reg r)).toNat % n == 0)) := by
  rw [List.append_assoc]
  apply produces_pre (literal p n t) (keep11 _)
  let u := t.set .r11 (BitVec.ofNat 64 n)
  have read : u.get (reg r) = t.get (reg r) := read_other free.2.1 _ _
  have den : BitVec.toNat (u.get .r11) = n := Nat.mod_eq_of_lt small
  have nz : u.get .r11 ≠ 0#64 := by
    intro eq
    rw [eq,BitVec.toNat_zero] at den
    omega
  intro c i j v Q f s room k
  rw [show p.map ([.x (.divNz true false .r10 r .r11)] ++ immCmp .r10 0) =
    [.x (.divNz true false .r10 r .r11)] ++ p.map (immCmp .r10 0) by rfl] at s
  obtain ⟨_,d,cmp⟩ := cut s
  refine div_block free nz d room fun z g y kept mem rem =>
    test_zero (t := z) .r10 (by decide) cmp ?_ ?_
  · rw [kept .rsp (by decide) (by decide)]
    exact fun w h => room w (mem.trans h)
  intro w flags b zero same m
  rw [kept .rsp (by decide) (by decide)] at m
  refine k _ _ _ ?_ (kept.trans same) (.trans mem m)
  change flags.zf = (BitVec.toNat (z.get .r10) == 0) at zero
  rw [rem,BitVec.toNat_umod,read,den] at zero
  exact zero

theorem and_test (free : Free r) (small : n < 2^64) :
    Produces p (NativeLower.literal (.x86Gpr .r11) n ++
      NativeLower.xalu .and .u64 .r10 r .r11 ++ immCmp .r10 0) t
      (fun f => f.zf = ((t.get (reg r)).toNat &&& n == 0)) := by
  have eq : NativeLower.xalu .and .u64 .r10 r .r11 =
      [.x (.movReg .r10 r)] ++ [NativeInstr.x (.alu .and .u64 .r10 .r11)] := by
    simp [NativeLower.xalu,Ne.symm free.1,NativeLower.intel]
  rw [eq,List.append_assoc,List.append_assoc]
  apply produces_pre (literal p n t) (keep11 _)
  let u := t.set .r11 (BitVec.ofNat 64 n)
  apply produces_pre (xs := [.x (.movReg .r10 r)]) (Effect.mov u .r10 r) (keep10 _)
  let z := u.set .r10 (u.get (reg r))
  have eff : Effect (native (p.map [.x (.alu .and .u64 .r10 .r11)])) z
      (z.set .r10 (z.get .r10 &&& z.get .r11)) :=
    Effect.plain (a := [.rr .band .u64 .r10 .r11]) (p := .alu .and .u64 .r10 .r11)
      (Effect.atom rfl fun _ => Effect.sets (fun _ => rfl)
        (.aluScalar .and .b64 .r10 (.reg (.low .r11))) rfl) rfl
  apply produces_pre eff (keep10 _)
  refine (test_zero .r10 (by decide)).imp ?_
  intro f h
  change f.zf = (BitVec.toNat ((z.set .r10 _).get .r10) == 0) at h
  rw [Table.get_set_self,BitVec.toNat_and,show z.get .r10 = t.get (reg r) from
    read_other free.2.1 _ _,show BitVec.toNat (z.get .r11) = n from Nat.mod_eq_of_lt small] at h
  exact h

def multCode (r : X86Reg) (n : Nat) : NativeLower.Code :=
  if n == 0 || n >= 2^64 then immCmp r 0
  else if n &&& (n-1) == 0 then
    if n-1 < 2^32 then [.xv (.testImm32 r (UInt32.ofNat (n-1)))]
    else NativeLower.literal (.x86Gpr .r11) (n-1) ++
      NativeLower.xalu .and .u64 .r10 r .r11 ++ immCmp .r10 0
  else NativeLower.literal (.x86Gpr .r11) n ++ [.x (.divNz true false .r10 r .r11)] ++ immCmp .r10 0

theorem multiple_eq {ctx : NativeLower.Ctx} {x} (arch : ctx.arch = .x86_64)
    (read : ctx.reg x = .ok (.x86Gpr r)) (n) :
    NativeLower.multiple ctx x n = .ok (multCode r n) := by
  simp only [NativeLower.multiple,read,arch,show NativeLower.maxA .x86_64 = 2^64 by rfl,
    bind,Except.bind,multCode,NativeLower.maskFlags,guard]
  by_cases h : n-1 < 2^32 <;> simp only [h,↓reduceIte] <;> split <;> first | rfl | split <;> rfl

theorem multiple_test (free : Free r) (n : Nat) :
    Produces p (multCode r n) t (fun f => f.zf = ((t.get (reg r)).toNat % n == 0)) := by
  unfold multCode
  split
  · rename_i h
    simp only [Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq] at h
    rcases h with rfl|large
    · rw [Nat.mod_zero]; exact test_zero r free.2.1
    rw [Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (t.get (reg r)).isLt large)]
    exact test_zero r free.2.1
  rename_i h
  simp only [Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq] at h
  split
  · rename_i pow2
    have eq (x : Nat) : x % n = x &&& (n-1) := by
      obtain ⟨k,e⟩ := (Nat.and_sub_one_eq_zero_iff_isPowerOfTwo (by omega : n ≠ 0)).mp
        (eq_of_beq pow2)
      rw [e,Nat.and_two_pow_sub_one_eq_mod]
    simp only [eq]
    split
    · exact mask_test _ _ _ _ (by assumption)
    · exact and_test free (by omega)
  · exact div_test free (by omega) (by omega)

end Ctrl
end LambekX86Proof.Flat
