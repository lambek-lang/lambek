import LambekX86Proof.ValMachData
import LambekX86Proof.ValMachLine

/-! A discriminator uses the low bytes of the constructor index.
The address is chosen before materializing the temporary. -/
namespace LambekX86Proof.ValMach
open LambekSpec LambekBackend
open LambekBackend.ValMach (Ctx)

variable {r : RawState} {c : Ctx} {x y : Verify.Ctx} {env : Verify.Env}
  {ptr l o d tag tid one cap dst high : Nat} {w : IntWidth} {g : RawHeap}

theorem tagBytes (w : IntWidth) (n : Nat) :
    encodeBytesNat w.byteWidth n = encodeWidth w (.ofNat n) := by
  let bs := encodeBytesNat w.byteWidth n
  have eq := encodeBytesNat_decodeBytesNat bs
  unfold bs at eq
  rw [encodeBytesNat_length,decodeBytesNat_encodeBytesNat] at eq
  have dvd : 256^w.byteWidth ∣ 2^64 := by cases w <;> decide
  have same := Nat.mod_mod_of_dvd n dvd
  exact eq.symm.trans (by rw [← same]; exact (by
    have e := encodeBytesNat_decodeBytesNat (encodeBytesNat w.byteWidth (n % 2^64))
    rw [encodeBytesNat_length,decodeBytesNat_encodeBytesNat] at e
    exact e))

def tagCtx (c : Ctx) (ptr d tag high : Nat) (w : IntWidth) :=
  (c.add (.movImm (.ofNat tag) high)).add (.store w (c.addr ptr d) high (c.info ptr d))

theorem tagStore (b : Base r x c ptr l o)
    (put : r.heap.writeBytes l (o+d) (encodeBytesNat w.byteWidth tag) = some g)
    {machine s low} (old : Local machine r s c x low high) :
    Local machine {r with heap := g} s (tagCtx c ptr d tag high w) x low (high+1) := by
  let m := MSSAInstr.movImm (.ofNat tag) high
  let i := MSSAInstr.store w (c.addr ptr d) high (c.info ptr d)
  have st := (StableContext.add c m (by unfold m; rintro _ _ (eq|eq|⟨_,eq⟩) <;> cases eq)).trans
    (.add _ i (by unfold i; rintro _ _ (eq|eq|⟨_,eq⟩) <;> cases eq))
  have ext := Extends.write put
  obtain ⟨val,env⟩ := old.words
  refine ⟨old.aliases.change st.aliases st.same.ft rfl,old.bound.change st.aliases (Nat.le_refl _),
    ⟨val,fun k a h => (env k a h).imp_left ext.bits⟩,(st.routed old.routed).stay rfl rfl,old.supply.fits,Nat.le_succ_of_le old.supply.room,?_⟩
  intro u sc
  have before := sc.prior old.words ext (Nat.le_refl _) (fun _ _ => rfl)
  have patched : Scoped r x (Patched u high (.ofNat tag)) := by
    intro k lt a get
    have ne := Nat.ne_of_lt (Nat.lt_of_lt_of_le lt (Nat.le_trans old.supply.fits old.supply.room))
    rw [Patched,ite_eq_right ne]
    exact before k lt a get
  obtain ⟨v,fill,real⟩ := old.supply.realize _ patched
  obtain ⟨dst,wide⟩ := patchFills old.supply.room fill
  have prev := wide.scoped old.supply.fits before
  obtain ⟨num,block⟩ := real.equations
  have addr : Addresses c v (shadow s r num).toMSSACore :=
    ⟨(real.tracked.addr block.facts).stack,(real.tracked.addr block.facts).base,
      (real.tracked.addr block.facts).sib,(real.tracked.addr block.facts).rip⟩
  have mv : LocalOp machine s c r v m := (Arithmetic.literal dst).localOp
  rw [tagBytes,← dst] at put
  exact ⟨v,wide,((real.add mv).tracked.noDefs (i := i) rfl).replace rfl rfl rfl ext,
    ⟨num,(block.add (mv.obligation num)).add
      (addr.write b.geometry put (storeBits (b.bits prev old.aliases old.bound) put))⟩,
    fun j get => real.available j (st.ready ▸ get)⟩

end LambekX86Proof.ValMach
