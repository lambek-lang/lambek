import LambekX86Proof.ValMachWrite
import LambekX86Proof.ValMachLoad
import LambekX86Proof.ValMachPopEvent

/-! A sequence of stores preserves the register environment and can
extend an arbitrary checked prefix, including its pending effects. -/
namespace LambekX86Proof.ValMach
open LambekSpec LambekBackend
open LambekBackend.ValMach (Ctx)

variable {r : RawState} {c t u : Ctx} {x : Verify.Ctx} {p l o i j : Nat}
  {v : Values} {h g : RawHeap} {a : RawVal} {s : MSSACore}


theorem storeBits {w bs} (bits : mssaBits h (.ptr l o) = some w)
    (put : h.writeBytes l (o+i) bs = some g) :
    mssaBits h (.ptr l (o+i)) = some (w + UInt64.ofNat i) := by
  unfold RawHeap.writeBytes at put
  split at put <;> try contradiction
  rename_i b get
  split at put <;> try contradiction
  rename_i ok
  rw [mssaBits,get] at bits ⊢
  obtain ⟨_,hit,bits⟩ := option_bind_some bits
  cases hit
  obtain ⟨_,_,eq⟩ := option_bind_some bits
  cases eq
  simp only [Option.bind_eq_bind,Option.bind_some,guard,ite_eq_left (show o+i ≤ b.size by omega),
    ← Nat.add_assoc,UInt64.ofNat_add]
  rfl

structure Stores (r : RawState) (x : Verify.Ctx) (c t : Ctx) (g : RawHeap) : Prop where
  same : SameSite c t
  marks : ValMach.marks t = ValMach.marks c
  frames : t.frames = c.frames
  ready : t.ready = c.ready
  more : Extends r.heap g
  run : ∀ {a s low high}, Local a r s c x low high → Local a {r with heap := g} s t x low high

theorem Stores.trans (first : Stores r x c t h) (next : Stores {r with heap := h} x t u g) :
    Stores r x c u g :=
  ⟨⟨next.same.ft.trans first.same.ft,next.same.fid.trans first.same.fid,
    next.same.path.trans first.same.path,next.same.plan.trans first.same.plan,
    next.same.image.trans first.same.image⟩,next.marks.trans first.marks,
   next.frames.trans first.frames,next.ready.trans first.ready,first.more.trans next.more,
   fun old => next.run (first.run old)⟩

def storeAt (c : Ctx) (p i j : Nat) (w : IntWidth) :=
  c.add (.store w (c.addr p i) (c.reg j) (c.info p i))

theorem Base.store {w width} (b : Base r x c p l o)
    (live : j < x.vs.size)
    (hit : r.regs.find? j = some a) (bits : mssaBits r.heap a = some w)
    (put : r.heap.writeBytes l (o+i) (encodeWidth width w) = some g) :
    Stores r x c (storeAt c p i j width) g ∧
      Base {r with heap := g} x (storeAt c p i j width) p l o := by
  let op := MSSAInstr.store width (c.addr p i) (c.reg j) (c.info p i)
  have ext := Extends.write put
  obtain ⟨al,ft,ready,_⟩ := stable c op
  constructor
  · refine ⟨sameAdd c op,addTag c op,addFrames c op,ready,ext,?_⟩
    intro machine s low high old
    obtain ⟨val,env⟩ := old.words
    refine ⟨old.aliases.change al ft rfl,old.bound.change al (Nat.le_refl _),
      ⟨val,fun k a h => (env k a h).imp_left ext.bits⟩,(old.routed.add (op := op) (.noDefs rfl)).stay rfl rfl,old.supply.fits,old.supply.room,?_⟩
    intro w sc
    have before := sc.prior old.words ext (Nat.le_refl _) (fun _ _ => rfl)
    obtain ⟨v,fill,real⟩ := old.supply.realize w before
    have prev := fill.scoped old.supply.fits before
    obtain ⟨num,block⟩ := real.equations
    have addr : Addresses c v (shadow s r num).toMSSACore :=
      ⟨(real.tracked.addr block.facts).stack,(real.tracked.addr block.facts).base,(real.tracked.addr block.facts).sib,(real.tracked.addr block.facts).rip⟩
    rw [← prev.bits old.aliases old.bound hit bits live] at put
    exact ⟨v,fill,(real.tracked.noDefs (i := op) rfl).replace rfl rfl rfl ext,
      ⟨num,block.add (addr.write b.geometry put (storeBits (b.bits prev old.aliases old.bound) put))⟩,
      fun j get => real.available j (ready ▸ get)⟩
  refine ⟨b.live,b.ptr,writeGeometry b.geometry put⟩

end LambekX86Proof.ValMach
