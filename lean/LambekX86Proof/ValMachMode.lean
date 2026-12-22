import LambekX86Proof.ValMachLea

/-! Address selection is closed under constant displacement. For a live
stack slot the stored equation mentions the allocating SSA name, which
continues to denote that address after the colour has been returned. -/
namespace LambekX86Proof.ValMach
open LambekSpec LambekBackend
open LambekBackend.ValMach (Ctx)

inductive Mode (c : Ctx) (v : Values) (r : RawState) : AddrMode → UInt64 → Prop
  | base {x d} : Mode c v r (.baseDisp x d) (v x + mssaImm d)
  | index {x y k d} : [1,2,4,8].contains k = true →
      Mode c v r (.sib x y k d) (v x + v y * UInt64.ofNat k + mssaImm d)
  | rip {id l w d} : r.heap.staticLocs.lookup id = some l → mssaBits r.heap (.ptr l 0) = some w →
      Mode c v r (.ripStatic id d) (w + mssaImm d)
  | slot {k root l n d} : c.frames[k]? = some root → (colours r.hwStack).lookup k = some (l,n) →
      mssaBits r.heap (.ptr l 0) = some (v root) →
      Mode c v r (.stackSlot k d) (v root + mssaImm d)

variable {c : Ctx} {v : Values} {r : RawState} {mode : AddrMode} {w : UInt64}
  {a : MSSAMachine} {s : MSSAState} {p i d : Nat}

theorem Mode.resolves (sel : Mode c v r mode w) : Resolves v r mode w := by
  intro t slots statics bases inp
  cases sel with
  | base => exact evalAddr_baseDisp (inp _ (.head _)) _
  | index ok => exact evalAddr_sib (inp _ (.head _)) (inp _ (.tail _ (.head _))) ok _
  | rip get bits =>
    rw [evalAddr,statics,get]
    simp only [Option.bind_eq_bind,Option.bind_some,bases,bits]
    rfl
  | slot _ get bits =>
    rw [evalAddr,slots,get]
    simp only [Option.bind_eq_bind,Option.bind_some,bases,bits]
    rfl

theorem Mode.shape (sel : Mode c v r mode w) :
    ShapeAt v r.heap w (c.fact (.leaAddr mode d)) := by
  cases sel with
  | base =>
    change ShapeAt _ _ _ (.leaAddr (.baseDisp _ _) _)
    refine ⟨?_,(by intros; rename_i h; cases h),(by intros; rename_i h; cases h),(by intros; rename_i h; cases h),(by intros; rename_i h; cases h)⟩
    intro _ _ _ h; cases h; rfl
  | index ok =>
    change ShapeAt _ _ _ (.leaAddr (.sib _ _ _ _) _)
    refine ⟨(by intros; rename_i h; cases h),?_,(by intros; rename_i h; cases h),(by intros; rename_i h; cases h),(by intros; rename_i h; cases h)⟩
    intro _ _ _ _ _ h; cases h; exact ⟨ok,rfl⟩
  | rip loc bits =>
    change ShapeAt _ _ _ (.leaAddr (.ripStatic _ _) _)
    refine ⟨(by intros; rename_i h; cases h),(by intros; rename_i h; cases h),?_,(by intros; rename_i h; cases h),(by intros; rename_i h; cases h)⟩
    intro _ _ _ h; cases h; exact ⟨_,_,loc,bits,rfl⟩
  | slot live _ _ =>
    rw [Ctx.fact,live,Option.getD_some]
    refine ⟨?_,(by intros; rename_i h; cases h),(by intros; rename_i h; cases h),(by intros; rename_i h; cases h),(by intros; rename_i h; cases h)⟩
    intro _ _ _ h; cases h; rfl

theorem Mode.op (sel : Mode c v r mode w) (dst : v d = w) :
    LocalOp a s c r v (.leaAddr mode d) := by
  rw [← dst] at sel
  exact LocalOp.lea sel.shape sel.resolves

theorem Tracks.base (tr : Tracks c v r) (facts : Facts c v) (x off) :
    Mode c v r (c.base x off) (v x + mssaImm off) := by
  unfold Ctx.base
  split
  · rename_i k n al root get
    split
    · rename_i live
      have eq := beq_iff_eq.mp live
      obtain ⟨l,size,slot,bits⟩ := tr.roots _ _ eq
      rw [facts.copy (d := root) get rfl]
      exact .slot eq slot bits
    exact .base
  exact .base

theorem Tracks.addrMode (tr : Tracks c v r) (facts : Facts c v) :
    Mode c v r (c.addr p i) (v (c.reg p) + UInt64.ofNat i) := by
  rw [← immNat]
  unfold Ctx.addr
  dsimp only
  split
  · exact .base
  split
  · rename_i mode dst get
    cases mode with
    | baseDisp =>
      rw [(tr.shape get).base rfl,UInt64.add_assoc,← immAdd]
      exact tr.base facts _ _
    | sib =>
      obtain ⟨ok,eq⟩ := (tr.shape get).sib rfl
      rw [eq,UInt64.add_assoc _ (mssaImm _),← immAdd]
      exact .index ok
    | ripStatic =>
      obtain ⟨l,w,loc,bits,eq⟩ := (tr.shape get).rip rfl
      rw [eq,UInt64.add_assoc,← immAdd]
      exact .rip loc bits
    | stackSlot => exact .base
  exact tr.base facts _ _

end LambekX86Proof.ValMach
