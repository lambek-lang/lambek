import LambekX86Proof.ValFlatAnchoredPredicate
import LambekX86Proof.ValFlatAnchoredJump

/-! A physical branch has an actual conditional or indirect jump.
Single direct jumps are handled separately by Listing.Spot.jump. -/
namespace LambekX86Proof.Flat.Stitch.Branch
open LambekBackend hiding Flags
open LambekSpec hiding Instr
open _root_.X86 _root_.X86.User _root_.X86.User.Linux RuntimeWP Alu Ctrl

variable {p : Plan} {t u : FileRegs} {f : Flags} {v : V} {Q : Post}
  {i j n dest : Nat} {a : IntRegs} {r : X86Reg}

variable {c : ScratchAlu.Site} {id y z arm : Nat} {cc : CondCode}
  {xs ys : NativeLower.Code} {P : Flags → Prop} {ls : List Nat}
  {active : MSSAState → Post} {s : MSSAState}

def Tables (c : ScratchAlu.Site) (v : V) :=
  ∀ off len ts, FlatSite.mk off len (.rel (.lea .r11) (.jmpTable ts)) ∈ c.fn.sites →
    ∃ base bs, c.layout.tables.lookup off = some base ∧ tableBytes c.view c.fn base ts = some bs ∧
      (c.run.base+base) % 4 = 0 ∧ c.run.base+base+bs.length < 2^47 ∧
      PointsTo v.kernel.space c.run.fp v.mem .read (c.run.base+base) bs

def Travel (c : ScratchAlu.Site) (p : Plan) (xs : NativeLower.Code)
    (t : FileRegs) (f : Flags) (id : Nat) : Prop :=
  ∀ ⦃i j v active s⦄, Layout c.ctx p j → AtCode c.ctx i j (p.finish xs) →
    c.space v t → (∀ y, Writes c t v y → Tables c y) →
    (∀ off u f' y, Target c.ctx (p.dest id) off → Keeps t u → Writes c t v y →
      c.run.block (c.run.resume active s) ⟨u,c.ctx.pcAt off,f'⟩ y) →
    c.run.Fragment active s ⟨t,c.ctx.pcAt i,f⟩ v

structure Tail (p : Plan) (xs : NativeLower.Code) : Prop where
  stable : StableEnd p xs
  more : 2 ≤ xs.length ∨ ∃ r ts, xs = [.x (.jmpTable r ts)]

theorem Tail.append (h : Tail p ys) (xs) : Tail p (xs ++ ys) := by
  refine ⟨h.stable.append _,?_⟩
  cases xs with
  | nil => exact h.more
  | cons a xs =>
    left
    rw [List.length_append,List.length_cons]
    rcases h.more with le|⟨_,_,rfl⟩
    · omega
    simp

theorem pairTail (p cc y z) : Tail p (pair p cc y z) :=
  ⟨pair_stable p cc y z,.inl (by simp [pair])⟩

theorem tableTail (p r ls) : Tail p (table p r ls) :=
  ⟨table_stable p r ls,.inr ⟨_,_,rfl⟩⟩

def Chosen (c : ScratchAlu.Site) (p : Plan) (xs : NativeLower.Code)
    (t : FileRegs) (ls : List Nat) (arm : Nat) : Prop :=
  ∃ id, ls[arm]? = some id ∧
    (xs = [.x (.jmp (p.fn,id))] ∨ Tail p xs ∧ ∀ f, Travel c p xs t f id)

theorem direct (_ok : AllLabels c.ctx p ls) (atId : ls[arm]? = some id) :
    Chosen c p [.x (.jmp (p.fn,id))] t ls arm := by
  exact ⟨_,atId,.inl rfl⟩

theorem before (stable : StableEnd p ys) (run : Test p xs t P)
    (tail : ∀ u f', P f' → Keeps t u → Travel c p ys u f' id) :
    Travel c p (xs ++ ys) t f id := by
  intro i j v active s l span room tables k
  rw [stable] at span
  obtain ⟨_,pre,post⟩ := cut span
  apply Run.Fragment.seq (P := c.run.Fragment active s) _ (fun _ _ h => h)
  apply run pre room
  intro u g y h same writes
  have sp := same .rsp (by decide) (by decide)
  refine .done (tail u g h same l post (roomAfter room writes same) ?_ ?_)
  · intro z w
    unfold Writes at w
    rw [sp] at w
    exact tables z (writes.trans w)
  · intro dest z flags b target keep w
    unfold Writes at w
    rw [sp] at w
    exact k _ _ _ _ target (same.trans keep) (writes.trans w)

end LambekX86Proof.Flat.Stitch.Branch
