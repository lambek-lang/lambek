import LambekX86Proof.ValFlatTemplatesCtrlFlow
import LambekX86Proof.ValFlatTemplatesAluCore

namespace LambekX86Proof.Flat
open LambekBackend hiding Flags
open LambekSpec hiding Instr
open _root_.X86 _root_.X86.User _root_.X86.User.Linux RuntimeWP
open Alu

namespace Ctrl
variable {c : Context} {t u : FileRegs} {f : Flags} {v : V} {Q : Post}
  {i j n dest : Nat} {a : IntRegs} {r : X86Reg}

abbrev AtCode (c : Context) (i j : Nat) (xs : NativeLower.Code) := Span c (native xs) i j

theorem cut {xs ys} (h : AtCode c i j (xs ++ ys)) :
    ∃ k, AtCode c i k xs ∧ AtCode c k j ys := by
  unfold AtCode at h
  rw [native_append] at h
  exact h.cut

theorem fixed {p z ins} (span : AtCode c i j [.x p])
    (lower : LambekBackend.X86.lower none p = LambekBackend.X86.plain [z])
    (op : atom z = some ins) :
    ∃ n, At c.view i n ins ∧ j = i+n := by
  have s := span.plain lower
  simp only [atoms,List.mapM_cons,op,List.mapM_nil,bind,pure,Option.bind_some] at s
  exact ⟨_,s.one⟩

theorem relSite {op target} (span : Span c (some [(n,.rel op target)]) i j)
    (ip : a.rip = c.pcAt i) :
    ∃ len ins, j = i+len ∧
      SiteAt c.view c.prog c.base a ⟨i,len,.rel op target⟩ ins ∧
      resolve c.view c.layout c.fn ⟨i,len,.rel op target⟩ = some ins := by
  obtain ⟨_,eq,sl,rfl⟩ := span
  cases eq
  have mem := sl [] n (.rel op target) [] rfl
  obtain ⟨ins,res,_⟩ := checkFlatX86_site c.valid c.placed c.member mem
  exact ⟨_,ins,rfl,⟨c.valid,⟨_,_,c.placed,c.member,mem,res⟩,ip⟩,res⟩

def Target (c : Context) (id off : Nat) : Prop :=
  c.fn.labels.lookup id = some off ∧ (c.pcAt off).toNat < 2^47

theorem branch_block {id cc test inv}
    (span : AtCode c i j [.x (.jcc (if inv then NativeLower.inverse cc else cc)
      (c.fn.native.id,id))])
    (code : Code c.view c.base c.fp v) (ip : a.rip = c.pcAt i)
    (target : Target c id dest) (flags : (cond cc).holds a.flags = test)
    (k : c.wp Q {a with rip := c.pcAt (if test = inv then j else dest)} v) : c.wp Q a v := by
  obtain ⟨len,ins,rfl,site,res⟩ := relSite (op := .jcc (if inv then NativeLower.inverse cc else cc))
    (target := .pc (c.fn.native.id,id)) (n := 6) span ip
  simp only [resolve,address,FlatFunc.target,target.1,beq_self_eq_true,bind,pure,
    Option.bind_eq_some_iff,Option.some.injEq,guard,↓reduceIte] at res
  obtain ⟨_,⟨_,⟨_,_,rfl⟩,rfl⟩,_,_,rfl⟩ := res
  exact branch c.ready code (inv := inv) site flags (relocated ..) target.2
    (fun h => by rw [ite_eq_right h] at k; exact k) (fun h => by rw [ite_eq_left h] at k; exact k)

theorem jump_block {id} (span : AtCode c i j [.x (.jmp (c.fn.native.id,id))])
    (code : Code c.view c.base c.fp v) (ip : a.rip = c.pcAt i)
    (target : Target c id dest)
    (k : c.wp Q {a with rip := c.pcAt dest} v) : c.wp Q a v := by
  obtain ⟨len,ins,rfl,site,res⟩ := relSite (op := .jmp) (target := .pc (c.fn.native.id,id))
    (n := 5) span ip
  simp only [resolve,address,FlatFunc.target,target.1,beq_self_eq_true,bind,pure,
    Option.bind_eq_some_iff,Option.some.injEq,guard,↓reduceIte] at res
  obtain ⟨_,⟨_,⟨_,_,rfl⟩,rfl⟩,_,_,rfl⟩ := res
  exact jump c.ready code site (relocated ..) target.2 k

theorem pad_block (sl : Slice c.text c.fn.sites i (pad n))
    (code : Code c.view c.base c.fp v) (ip : a.rip = c.pcAt i)
    (k : c.wp Q {a with rip := c.pcAt (i+n)} v) : c.wp Q a v := by
  refine padding c.ready code ?_ ip k
  clear k ip
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    rw [pad,List.replicate_succ] at sl
    obtain ⟨ins,more⟩ := sl.fixed c.valid c.placed c.member
    rw [List.replicate_succ,checkScript_cons]
    exact ⟨ins,ih more⟩

end Ctrl
end LambekX86Proof.Flat
