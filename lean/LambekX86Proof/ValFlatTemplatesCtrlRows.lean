import LambekX86Proof.ValFlatTemplatesCtrlSites
import LambekX86Proof.ValFlatTemplatesMemBytes

namespace LambekX86Proof.Flat
open LambekBackend hiding Flags
open LambekSpec hiding Instr
open _root_.X86 _root_.X86.User _root_.X86.User.Linux RuntimeWP
open Alu

namespace Ctrl
variable {c : Context} {t u : FileRegs} {f : Flags} {v : V} {Q : Post}
  {i j n dest : Nat} {a : IntRegs} {r : X86Reg}

variable {view : ElfView} {fn : FlatFunc} {base : Nat} {xs : List PC} {bs : List Byte}

private theorem bytes32 (d : Bits 32) :
    (encodeBytesNat 4 d.toNat).map UInt8.toBitVec = d.toBytes := by
  have eq := Mem.bytes .u32 (UInt64.ofNat d.toNat)
  have h : (UInt64.ofNat d.toNat).toBitVec.setWidth 32 = d := by
    rw [UInt64.toBitVec_ofNat',BitVec.setWidth_ofNat_of_le (by decide),BitVec.ofNat_toNat,
      BitVec.setWidth_eq]
  change (encodeBytesNat 4 (UInt64.ofNat d.toNat).toNat).map UInt8.toBitVec =
    Bits.toBytes ((UInt64.ofNat d.toNat).toBitVec.setWidth 32) at eq
  have small : d.toNat < 2^64 := Nat.lt_trans d.isLt (by decide)
  rw [h,UInt64.toNat_ofNat',Nat.mod_eq_of_lt small] at eq
  exact eq

def row (view : ElfView) (fn : FlatFunc) (base : Nat) (target : PC) :
    Option (List Byte) := do
  let d := Int.ofNat (origin view + (← fn.target target)) - Int.ofNat base
  guard (LambekBackend.X86.fits32 d)
  return (encodeBytesNat 4 (Bits.ofInt 32 d).toNat).map UInt8.toBitVec

private theorem row_eq {t bs} (ok : row view fn base t = some bs) :
    ∃ off, fn.target t = some off ∧
      LambekBackend.X86.fits32 (Int.ofNat (origin view+off) - Int.ofNat base) = true ∧
      bs = (Bits.ofInt 32 (Int.ofNat (origin view+off) - Int.ofNat base)).toBytes := by
  simp only [row,bind,pure,Option.bind_eq_some_iff,Option.some.injEq] at ok
  obtain ⟨off,link,_,guarded,rfl⟩ := ok
  refine ⟨off,link,?_,bytes32 _⟩
  unfold guard at guarded
  split at guarded <;> first | assumption | contradiction

private theorem rows {out : List (List Byte)} {t : PC} (sel : xs[n]? = some t)
    (ok : xs.mapM (row view fn base) = some out) :
    ∃ bs, row view fn base t = some bs ∧ (out.flatten.drop (4*n)).take 4 = bs := by
  induction xs generalizing n out with
  | nil => simp at sel
  | cons x xs ih =>
    rw [List.mapM_cons] at ok
    obtain ⟨b,hb,hr⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨tail,ht,eq⟩ := Option.bind_eq_some_iff.mp hr
    cases Option.some.inj eq
    obtain ⟨_,_,_,eq⟩ := row_eq hb
    have size : b.length = 4 := by rw [eq]; simp [Bits.toBytes]
    rw [List.flatten_cons]
    cases n with
    | zero =>
      cases Option.some.inj sel
      exact ⟨b,hb,by simp [← size]⟩
    | succ n =>
      rw [List.getElem?_cons_succ] at sel
      rw [Nat.mul_succ,Nat.add_comm,← size,← List.drop_drop,List.drop_left]
      rw [size]; exact ih sel ht

theorem table_row {t : PC} (ok : tableBytes view fn base xs = some bs)
    (sel : xs[n]? = some t) (link : fn.target t = some dest) :
    let d := Int.ofNat (origin view+dest) - Int.ofNat base
    (bs.drop (4*n)).take 4 = (Bits.ofInt 32 d).toBytes ∧
      (Bits.ofInt 32 d).signExtend 64 = Bits.ofInt 64 d := by
  simp only [tableBytes,bind,pure,Option.bind_eq_some_iff,Option.some.injEq] at ok
  obtain ⟨_,_,out,mapped,rfl⟩ := ok
  obtain ⟨_,atRow,slice⟩ := rows (view := view) (fn := fn) (base := base) sel mapped
  obtain ⟨off,addr,fit,bytes⟩ := row_eq atRow
  cases Option.some.inj (addr.symm.trans link)
  exact ⟨slice.trans bytes,tableDisplacement _ _ fit⟩

end Ctrl
end LambekX86Proof.Flat
