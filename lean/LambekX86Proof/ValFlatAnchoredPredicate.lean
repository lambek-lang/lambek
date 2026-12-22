import LambekX86Proof.ValFlatAnchoredEffect
import LambekX86Proof.ValFlatTemplatesCtrlDispatch

/-! Flag computations with a reserved scratch interval. Only the division
test needs to probe stack pages. -/
namespace LambekX86Proof.Flat.Stitch.Branch
open LambekBackend hiding Flags
open LambekSpec hiding Instr
open _root_.X86 _root_.X86.User _root_.X86.User.Linux RuntimeWP Alu Ctrl

variable {p : Plan} {t u : FileRegs} {f : Flags} {v : V} {Q : Post}
  {i j n dest : Nat} {a : IntRegs} {r : X86Reg}

variable {xs ys : NativeLower.Code} {P R : Flags → Prop}

abbrev Writes (c : ScratchAlu.Site) (t : FileRegs) :=
  ScratchAlu.WritesTo c.run c.cursor (t.get .rsp).toNat headroom

def Test (p : Plan) (xs : NativeLower.Code) (t : FileRegs) (P : Flags → Prop) : Prop :=
  ∀ ⦃c : ScratchAlu.Site⦄ ⦃i j v Q f⦄, AtCode c.ctx i j (p.map xs) → c.space v t →
    (∀ u g y, P g → Keeps t u → Writes c t v y →
      c.run.block Q ⟨u,c.ctx.pcAt j,g⟩ y) → c.run.block Q ⟨t,c.ctx.pcAt i,f⟩ v

theorem Test.imp (run : Test p xs t P) (h : ∀ f, P f → R f) : Test p xs t R := by
  intro c i j v Q f s room k
  exact run s room fun u g y pr => k u g y (h _ pr)

theorem pureTest (run : ∀ f, Alu.Run (native (p.map xs)) t u f P)
    (keep : Keeps t u) : Test p xs t P := by
  intro c i j v Q f s room k
  exact LinuxBlock.seq (LinuxBlock.ofBlock (run f s room.code (Q := c.run.block Q)
    fun g h => .done (k u g v h keep .refl))) fun _ _ h => h

theorem roomAfter {c : ScratchAlu.Site} {y} (room : c.space v t)
    (writes : Writes c t v y) (same : Keeps t u) : c.space y u := by
  unfold ScratchAlu.Site.space
  rw [same .rsp (by decide) (by decide)]
  clear same
  change c.space y t
  induction writes with
  | refl => exact room
  | cons lo hi step tail ih =>
    apply ih
    refine {room with
      code := ⟨step.below (Nat.le_trans room.below
        (Nat.le_trans (Nat.le_sub_of_add_le room.above) lo)) room.code.text,room.code.low⟩
      reserve := step.reservation
      trace := by rw [TraceRel,step.trace]; exact room.trace}

theorem savedTest (first : ScratchAlu.Saves headroom (native (p.map xs)) t u)
    (keep : Keeps t u) (tail : Test p ys u P) : Test p (xs ++ ys) t P := by
  intro c i j v Q f s room k
  rw [show p.map (xs ++ ys) = p.map xs ++ p.map ys from List.map_append] at s
  obtain ⟨_,pre,post⟩ := cut s
  apply first pre room
  intro y g w
  apply tail (f := g) post (roomAfter room w keep)
  intro z fl a h same m
  unfold Writes at m
  rw [keep .rsp (by decide) (by decide)] at m
  exact k z fl a h (keep.trans same) (w.trans m)

theorem purePre (first : Effect (native (p.map xs)) t u) (keep : Keeps t u)
    (tail : Test p ys u P) : Test p (xs ++ ys) t P :=
  savedTest (ScratchAlu.effect first) keep tail

end LambekX86Proof.Flat.Stitch.Branch
