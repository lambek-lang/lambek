import LambekX86Proof.ValFlatTemplatesCtrlTable

namespace LambekX86Proof.Flat
open LambekBackend hiding Flags
open LambekSpec hiding Instr
open _root_.X86 _root_.X86.User _root_.X86.User.Linux RuntimeWP
open Alu

namespace Ctrl
variable {c : Context} {t u : FileRegs} {f : Flags} {v : V} {Q : Post}
  {i j n dest : Nat} {a : IntRegs} {r : X86Reg}

variable {p : Plan} {ls : List Nat} {last l m h : Nat} {ctx : NativeLower.Ctx}
  {x : MVReg} {xs : NativeLower.Code}

theorem Keeps.free (k : Keeps t u) (hr : Free r) : u.get (reg r) = t.get (reg r) :=
  k _ (mt (reg_inj (y := .r10)).mp hr.1) (mt (reg_inj (y := .r11)).mp hr.2.1)

theorem table_selected (ok : AllLabels c p ls) (free : Free r)
    (defaultArm : ls[last]? = some h) :
    Selected c p (immCmp r last ++ ([.x (.jcc .ge (p.fn,h))] ++ table p r (ls.take last)))
      t ls (min (t.get (reg r)).toNat last) := by
  let a := (t.get (reg r)).toNat
  obtain ⟨bound,_⟩ := List.getElem?_eq_some_iff.mp defaultArm
  have valid : min a last < ls.length := by omega
  obtain ⟨id,pick⟩ : ∃ id, ls[min a last]? = some id := ⟨_,List.getElem?_eq_getElem valid⟩
  refine ⟨_,pick,fun f => ?_⟩
  by_cases small : last < 2^64
  case neg =>
    intro i j v Q layout span room _
    let ts := (ls.take last).map fun z => (p.fn,p.dest z)
    have shape : p.finish (table p r (ls.take last)) = [.x (.jmpTable r ts)] := by
      simp only [Plan.finish,Plan.map,table,List.map_cons,List.map_nil,Flow.table_to]
      cases p.next <;> rfl
    rw [← List.append_assoc,table_stable,shape] at span
    obtain ⟨mid,_,span⟩ := cut span
    obtain ⟨_,lea,_⟩ := table_split span
    obtain ⟨_,eq,sl,_⟩ := lea
    cases eq
    obtain ⟨base,bs,_,bytes,_,low,_⟩ :=
      (room v (.refl _)).tables mid 7 ts (sl [] 7 _ [] rfl)
    obtain ⟨key,sel⟩ : ∃ key, ls[last-1]? = some key :=
      ⟨_,List.getElem?_eq_getElem (by omega)⟩
    obtain ⟨off,dest⟩ := ok key (List.mem_of_getElem? sel)
    have row := (table_row (n := last-1) (t := (p.fn,p.dest key)) (dest := off) bytes
      (by unfold ts; rw [List.getElem?_map,List.getElem?_take,ite_eq_left (by omega),sel]; rfl)
      (by simp [FlatFunc.target,layout.owner,dest.1,guard])).1
    have size := congrArg List.length row
    simp only [List.length_take,List.length_drop,Bits.toBytes,List.length_map,List.length_range] at size
    omega
  apply prepend ((table_stable p r (ls.take last)).append _) (cmpN p t r last free.2.1)
  intro u z cmp keep
  obtain ⟨g,cmp⟩ := cmp
  have flags : (cond .ge).holds z = !decide (a < last) := by
    rw [cmp]
    simp [cond,Insn.Cond.holds,WpEnv.cmp_cf,BitVec.ult_eq_decide,
      Nat.mod_eq_of_lt small,Bits.toNat,a]
  apply early (table_stable p r _) (ok _ (List.mem_of_getElem? defaultArm))
  · intro hit
    simp [flags] at hit
    rw [Nat.min_eq_right hit] at pick
    exact Option.some.inj (pick.symm.trans defaultArm)
  intro skip
  simp [flags] at skip
  apply table_block free (ok _ (List.mem_of_getElem? pick))
  rw [keep.free free,List.getElem?_take]
  rw [Nat.min_eq_left (Nat.le_of_lt skip)] at pick
  rw [ite_eq_left skip]; exact pick

private theorem eq1 (hr : Free r) :
    Produces p (immCmp r 1) t (fun f => f.zf = ((t.get (reg r)).toNat == 1)) := by
  apply (cmpN p t r 1 hr.2.1).imp
  rintro _ ⟨_,rfl⟩
  rw [WpEnv.cmp_zf]
  exact Bool.eq_iff_iff.mpr (by rw [beq_iff_eq,← BitVec.toNat_inj,beq_iff_eq]; rfl)

theorem two_selected (ok : AllLabels c p (l::m::h::ls)) (hr : Free r) :
    Selected c p (immCmp r 0 ++ ([.x (.jcc .eq (p.fn,l))] ++
      (immCmp r 1 ++ pair p .eq m h))) t (l::m::h::ls) (min (t.get (reg r)).toNat 2) := by
  let a := (t.get (reg r)).toNat
  refine ⟨if a == 0 then l else if a == 1 then m else h,?_,fun f => ?_⟩
  · change (l::m::h::ls)[min a 2]? = _
    split
    · rename_i e; rw [eq_of_beq e]; rfl
    split
    · rename_i e; rw [eq_of_beq e]; rfl
    rw [Nat.min_eq_right (by simp_all only [beq_iff_eq]; omega)]; rfl
  have stable := (pair_stable p .eq m h).append (immCmp r 1)
  apply prepend (stable.append _) (test_zero _ hr.2.1)
  intro u z hz keep
  change z.zf = (a == 0) at hz
  apply early stable (ok l (by simp))
  · intro take; change z.zf = true at take; rw [← hz,take]; rfl
  intro skip
  change z.zf = false at skip
  rw [← hz,skip,ite_eq_right (by decide)]
  apply prepend (pair_stable p .eq m h) (eq1 hr)
  intro w g eq _
  have final := pair_block (cc := .eq) (t := w) (f := g) (ok m (by simp)) (ok h (by simp))
  rw [keep.free hr] at eq
  simp only [cond,Insn.Cond.holds,eq] at final
  exact final

theorem jump_eq (arch : ctx.arch = .x86_64) (owner : ctx.f.id = p.fn) (l) :
    NativeLower.jumpTo ctx l = .x (.jmp (p.fn,l)) := by rw [NativeLower.jumpTo,arch,owner]

theorem br_eq (arch : ctx.arch = .x86_64) (owner : ctx.f.id = p.fn) (cc l) :
    NativeLower.branchTo ctx cc l = .x (.jcc cc (p.fn,l)) := by rw [NativeLower.branchTo,arch,owner]

theorem branchN_eq (arch : ctx.arch = .x86_64) (owner : ctx.f.id = p.fn) (r n cc l) :
    NativeLower.branchN ctx (.x86Gpr r) n cc l =
      .ok (immCmp r n ++ [.x (.jcc cc (p.fn,l))]) := by
  simp only [NativeLower.branchN,br_eq arch owner]; rfl

theorem switch_selected (arch : ctx.arch = .x86_64) (owner : ctx.f.id = p.fn)
    (rx : ctx.reg x = .ok (.x86Gpr r)) (hr : Free r) (ok : AllLabels c p (l::ls))
    (lower : NativeLower.dispatch ctx (.switch x last) (l::ls) = .ok xs) :
    Selected c p xs t (l::ls) (min (t.get (reg r)).toNat last) := by
  have ne : (MachCond.switch x last == .always) = false := rfl
  simp only [NativeLower.dispatch,ne,Bool.false_eq_true,↓reduceIte,rx,bind,Except.bind] at lower
  cases hd : (l::ls)[last]? with
  | none => rw [hd] at lower; contradiction
  | some d =>
    obtain ⟨bound,_⟩ := List.getElem?_eq_some_iff.mp hd
    simp only [hd,branchN_eq arch owner,jump_eq arch owner,owner,pure] at lower
    split at lower
    · cases Except.ok.inj lower
      exact table_selected ok hr hd
    rename_i short
    have le : last ≤ 2 := by omega
    match last, ls with
    | 0, _ =>
      cases Option.some.inj hd
      cases Except.ok.inj lower
      rw [Nat.min_zero]
      exact selected_go ok rfl
    | 1, m::rest =>
      cases Option.some.inj hd
      cases Except.ok.inj lower
      have eq : min (t.get (reg r)).toNat 1 =
          MachCond.arm ((t.get (reg r)).toNat == 0) := by
        unfold MachCond.arm; simp only [beq_iff_eq]; split <;> omega
      rw [eq]
      exact by
        refine ⟨if (t.get (reg r)).toNat == 0 then l else d,?_,fun _ => ?_⟩
        · unfold MachCond.arm; split <;> rfl
        apply prepend (pair_stable p .eq l d) (test_zero r hr.2.1)
        intro u z hz _
        have endp := pair_block (cc := .eq) (t := u) (f := z) (ok l (by simp)) (ok d (by simp))
        simp only [cond,Insn.Cond.holds,hz] at endp
        exact endp
    | 2, m::h::rest =>
      cases Option.some.inj hd
      cases Except.ok.inj lower
      exact two_selected ok hr
    | 1, [] | 2, [] | 2, [_] => simp at bound
    | _+3, _ => omega

end Ctrl
end LambekX86Proof.Flat
