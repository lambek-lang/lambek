import LambekX86Proof.ValFlatAnchoredScratch

namespace LambekX86Proof.Flat.Stitch.ScratchAlu
open LambekBackend hiding Flags
open LambekSpec hiding Instr
open _root_.X86 _root_.X86.User _root_.X86.User.Linux RuntimeWP Alu
open LambekBackend.X86 (Atom push pop)

variable {a : List Atom} {t u : FileRegs} {n : Nat}

theorem Saves.wrap {r : X86Reg} (sp : u.get .rsp = t.get .rsp) (keep : u.get (reg r) = t.get (reg r))
    (body : ∀ p : U64, ∃ z : FileRegs, Saves n (atoms a) (t.set .rsp p) z ∧
      z.get .rsp = p ∧ ∀ g, g ≠ .rsp → g ≠ reg r → z.get g = u.get g) :
    Saves (n+8) (atoms ([push r] ++ a ++ [pop r])) t u := by
  rw [atoms_append,atoms_append]
  intro view l m run s fn mem i j v cursor Q f span room next
  obtain ⟨_,front,last⟩ := span.cut
  obtain ⟨_,first,middle⟩ := front.cut
  obtain ⟨pushAt,rfl⟩ := Span.one (n := (push r).bytes.length)
    (ins := .stack (.push .b64 (.reg (.low (reg r))))) first
  obtain ⟨popAt,rfl⟩ := Span.one (n := (pop r).bytes.length)
    (ins := .stack (.pop .b64 (.reg (.low (reg r))))) last
  let top := (t.get .rsp).toNat
  let p := stackAt top 8
  have above := room.above
  have limit := room.limit
  have pad := room.align
  have bound := room.reserve.pages.low
  unfold taskSize pageBytes at bound
  have ptr : p.toNat = top-8 := Nat.mod_eq_of_lt (by unfold top; omega)
  have back : p+8#64 = t.get .rsp := by
    change BitVec.ofNat 64 (top-8) + BitVec.ofNat 64 8 = _
    rw [← BitVec.ofNat_add,Nat.sub_add_cancel (by unfold top; omega)]
    rw [show top = (t.get .rsp).toNat from rfl,BitVec.ofNat_toNat,BitVec.setWidth_eq]
  have low : cursor ≤ p.toNat := by rw [ptr]; unfold top; omega
  have high : p.toNat+8 ≤ run.x.rsp := by rw [ptr]; unfold top; omega
  have al : p.toNat % 8 = 0 := by rw [ptr]; unfold top; omega
  have request := room.reserve.probe low high al
  have attempt := push_or_fault (W := run.W) (src := reg r) request (room.path.abort room.trace)
    (pushAt.fetch room.code (a := ⟨t,pc view run.base i,f⟩) rfl run.ready rfl) back.symm
  refine .step ((LinuxAdvance.ofStackAccess attempt).thenBlock ?_) (fun _ _ h => h)
  intro b y stored
  obtain ⟨rfl,write⟩ := room.reserve.write request low stored
  have writes : WritesTo run cursor top (n+8) v y :=
    .cons (by rw [ptr]; omega) (by rw [ptr]; unfold top; omega) write .refl
  have code := writes.code room.code (by have := room.below; unfold top; omega)
  obtain ⟨z,work,zsp,other⟩ := body p
  apply work middle
  · rw [Table.get_set_self]
    exact ⟨room.path,code,write.reservation,by rw [TraceRel,write.trace]; exact room.trace,
      al,by rw [ptr]; unfold top; omega,by omega,room.below⟩
  intro w flags changes
  rw [Table.get_set_self] at changes
  have held := changes.above (Nat.le_refl _) write.held
  have now := changes.code code (by have := room.below; rw [ptr]; unfold top; omega)
  have eq : (z.set .rsp (p+8#64)).set (reg r) (t.get (reg r)) = u := by
    apply Table.ext; intro g
    rw [Table.get_set',Table.get_set']
    split
    · subst g; exact keep.symm
    split
    · subst g; exact back.trans sp.symm
    exact other g (by assumption) (by assumption)
  have result := next w flags (writes.trans (changes.widen
    (by rw [ptr]; omega) (by rw [ptr]; omega)))
  rw [← eq] at result
  refine .step (.ofStep (.compute (popAt.fetch now rfl run.ready rfl) fun _ _ _ pl rs =>
    .pop pl rs al ?_ zsp held result)) (fun _ _ h => h)
  omega

end LambekX86Proof.Flat.Stitch.ScratchAlu
