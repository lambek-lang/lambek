import LambekX86Proof.ValFlatAnchoredCallee

namespace LambekX86Proof.Flat.Stitch
open LambekBackend RegAlloc LambekSpec
open _root_.X86 _root_.X86.User _root_.X86.User.Linux RuntimeWP Ctrl

variable {view : ElfView} {l : FlatLayout} {m : MSSAProg} {r : Run view l m} {pt : Point}
  {h g : RawHeap} {map updated : HeapMap} {fp : Footprint} {v y : V}
  {ss : MSSASlots} {limit sp top low high i n k cost off addr al : Nat} {b : AllocBlock}
  {s t : MSSAState} {op : MSSAInstr} {e : MSSAExpr} {core dst : MSSACore}
  {fn : MSSAFunc} {fr : NativeLower.Frame} {machine' : MSSAMachine} {log : List UInt64}
variable {cursor first ret next : Nat} {p target : U64}
variable {f : FlatFunc} {mem : f ∈ l.funcs} {a d : IntRegs} {bp : U64}
variable {caller entry : IntRegs} {returnAddr : U64}

/-- The caller snapshot precedes the optional push of RBP. The register
snapshot used by SavedRel follows that push, with the new base pointer. -/
structure Activation (fp : Footprint) (top : Nat) (fr : NativeLower.Frame) (sp : Nat)
    (caller entry : IntRegs) (v : V) : Prop where
  geom : Geometry fr.spec sp (caller.gpr.get .rsp).toNat
  bound : (caller.gpr.get .rsp).toNat+8 ≤ top
  aligned : (caller.gpr.get .rsp).toNat%16 = 8
  calls : fr.link = true → sp%16 = 0
  same : entry = caller.set .rbp (entry.gpr.get .rbp)
  leaf : fr.link = false →
    sp = (caller.gpr.get .rsp).toNat ∧ entry.gpr.get .rbp = caller.gpr.get .rbp
  linked : fr.link = true →
    let bp := entry.gpr.get .rbp
    bp.toNat + 8 = (caller.gpr.get .rsp).toNat ∧ sp+fr.spec.bytes ≤ bp.toNat ∧
    Abi.Word fp v bp.toNat (caller.gpr.get .rbp)

theorem Prologue.activation (p : Prologue (r.context f mem) a v bp d y)
    (spec : f.native.frame = fr.spec) (link : linked f.native = fr.link)
    (old : r.Origin a v) (guarded : StackGuard y) :
    Activation r.fp r.x.rsp fr (d.gpr.get .rsp).toNat a (a.set .rbp (d.gpr.get .rbp)) y := by
  obtain ⟨origin,geom,_⟩ := old.prologue p guarded
  rw [spec] at geom
  have addr := p.addr
  have pad := p.aligned
  have eq : d.gpr = entered fr bp a.gpr := by
    rw [p.regs]
    change entered (entryFrame f.native) bp a.gpr = _
    simp only [entered,entryFrame,link,spec,reserved]
  have frame (on : fr.link = true) :
      (d.gpr.get .rsp).toNat%16 = 0 ∧ (d.gpr.get .rsp).toNat+fr.spec.bytes ≤ bp.toNat := by
    obtain ⟨bytes,power,mult⟩ := checkedAlignment (r.context f mem)
    change f.native.frame.bytes % 16 = 0 at bytes
    change f.native.frame.align.isPowerOfTwo at power
    change 16 ∣ f.native.frame.align at mult
    rw [spec] at bytes power mult
    have low := old.mapped
    have gap := origin.below.gap guarded (by omega)
    rw [p.low] at gap
    have small := (checkFlatX86_page r.valid r.layout mem).2
    unfold stackNeed at small
    rw [spec,link,on] at small
    simp only [↓reduceIte] at small
    obtain ⟨al,n,_,hi⟩ := reserved_bounds (g := fr) (bp := bp) (by omega) pad
      bytes power mult (by unfold pageBytes at *; omega)
    rw [eq,entered,ite_eq_left on,Table.get_set_self]
    exact ⟨Nat.mod_eq_zero_of_dvd (Nat.dvd_trans mult (Nat.dvd_of_mod_eq_zero al)),by omega⟩
  refine ⟨geom,old.bound,by omega,fun h => (frame h).1,rfl,?_,?_⟩
  · intro off
    rw [eq,entered,ite_eq_right (by rw [off]; decide)]
    exact ⟨rfl,rfl⟩
  intro on
  have bpEq : (a.set .rbp (d.gpr.get .rbp)).gpr.get .rbp = bp := by
    rw [eq,entered,ite_eq_left on]; rfl
  dsimp only
  rw [bpEq]
  exact ⟨addr,(frame on).2,p.held (link.trans on)⟩

theorem Activation.hidden (h : Activation fp top fr sp caller entry v) :
    entry.gpr.get .r10 = caller.gpr.get .r10 := by rw [h.same]; rfl

theorem Activation.preserve (h : Activation fp top fr sp caller entry v)
    (keep : Interval fp v y (sp+fr.spec.bytes) (caller.gpr.get .rsp).toNat) :
    Activation fp top fr sp caller entry y := by
  refine {h with linked := ?_}
  intro on
  obtain ⟨addr,hi,read⟩ := h.linked on
  exact ⟨addr,hi,keep hi (by rw [toBytes8,addr]; exact Nat.le_refl _) read⟩

theorem Activation.above (h : Activation fp top fr sp caller entry v)
    (keep : Above fp v y (sp+fr.spec.bytes)) :
    Activation fp top fr sp caller entry y :=
  h.preserve fun lo _ => keep lo

theorem Activation.incoming (h : Activation fp top fr sp caller entry v)
    (on : fr.link = true) (rbp : a.gpr.get .rbp = entry.gpr.get .rbp) :
    Abi.AtBase .incoming a ((caller.gpr.get .rsp).toNat+8) := by
  have addr := (h.linked on).1
  constructor
  change (a.gpr.get .rbp).toNat + 16 = _
  rw [rbp]
  omega

end LambekX86Proof.Flat.Stitch
