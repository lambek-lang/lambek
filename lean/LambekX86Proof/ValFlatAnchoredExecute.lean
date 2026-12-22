import LambekX86Proof.ValFlatAnchoredClaim

namespace LambekX86Proof.Flat.Stitch.Copy
open LambekBackend NativeLower Mem
open _root_.X86 _root_.X86.User _root_.X86.User.Linux RuntimeWP Ctrl

variable {low stop stage limit captures : Nat} {s d t u : HomeSlot} {live next : Prop}
  {a b : IntRegs} {v y : V} {sp w z : U64} {ρ σ : Values} {fp : Footprint}
  {view : ElfView} {l : FlatLayout} {m : MSSAProg} {r : Run view l m} {state : MSSAState}
  {f : FlatFunc} {mem : f ∈ l.funcs} {i j cursor : Nat} {xs : NativeLower.Code}
  {c : Ctx} {Q : Post} {ms : List HomeMove}

def Budgeted (stage limit : Nat) (ms : List HomeMove) :=
  ∀ x ∈ ms, x.2.1 = .temp → stage+8 ≤ limit

theorem Trace.linear (trace : Trace low stop ρ t live ms σ)
    (arch : c.arch = .x86_64)
    (lower : NativeLower.concat ms (emitHome c captures) = .ok xs) : Listing.Linear xs := by
  induction trace generalizing xs with
  | done => cases lower; rfl
  | move src dst _ _ _ ih =>
    obtain ⟨_,_,op,more,rfl⟩ := concatCons lower
    rw [emitHomeCode arch (physicalCell (Source.physical src)) (physicalCell (.inl dst))] at op
    exact (operationLine op).append (ih more)
  | save src _ _ ih =>
    obtain ⟨_,_,op,more,rfl⟩ := concatCons lower
    rw [emitHomeCode arch (physicalCell (.inl src)) (physicalCell (low := low) (stop := stop) (.inr src.spare.1))] at op
    exact (operationLine op).append (ih more)

theorem Trace.execute (trace : Trace low stop ρ t live ms σ)
    (path : Reached view l m r.base state)
    (room : Space r state a v sp cursor low limit)
    (range : Range low stop c.fr.stage limit)
    (stageRoom : Budgeted c.fr.stage limit ms)
    (arch : c.arch = .x86_64)
    (claim : Claim r.fp sp a v low stop c.fr.stage limit ρ t live)
    (lower : NativeLower.concat ms (emitHome c captures) = .ok xs)
    (span : AtCode (r.context f mem) i j xs)
    (ip : a.rip = pc view r.base i)
    (k : ∀ b y, b.rip = pc view r.base j → b.gpr.get .rsp = sp →
      b.gpr.get .rbp = a.gpr.get .rbp →
      Stores r.fp r.x.frames r.x.rsp cursor (sp.toNat+low) (sp.toNat+limit) v y →
      File r.fp sp b y low stop c.fr.stage σ → r.block Q b y) : r.block Q a v := by
  induction trace generalizing xs i a v with
  | done =>
    cases lower
    exact k _ _ (by rw [span.empty]; exact ip) room.fixed rfl .refl claim.file
  | @move ρ σ s d t live next ms src dst read keep rest ih =>
    obtain ⟨_,_,op,more,rfl⟩ := concatCons lower
    obtain ⟨_,head,tail⟩ := cut span
    rw [emitHomeCode arch (physicalCell (Source.physical src)) (physicalCell (.inl dst))] at op
    obtain ⟨w,hit⟩ := read
    obtain ⟨fit,held⟩ := claim.read range src
    refine room.execute path fit (dst.place range) (held w hit) op head ip ?_
    intro b y back fixed writes result all
    have assigned : ∀ z, ρ s z → Contains r.fp sp b y z (cell c.fr.stage d) :=
      fun z hz => (unique (ctx := r.context f mem) (held w hit) (held z hz)) ▸ result
    have frame := Keeps.bp all (bp (.inl dst))
    exact ih (room.next fixed writes) (fun x hx => stageRoom _ (.tail _ hx))
      (claim.move range dst keep assigned all) more tail back fun u z rip eq rbp after file =>
        k _ _ rip eq (rbp.trans frame) (writes.trans after) file
  | @save ρ σ s t live ms src read rest ih =>
    obtain ⟨_,_,op,more,rfl⟩ := concatCons lower
    obtain ⟨_,head,tail⟩ := cut span
    rw [emitHomeCode arch (physicalCell (.inl src)) (physicalCell (low := low) (stop := stop) (.inr src.spare.1))] at op
    obtain ⟨w,hit⟩ := read
    have held := claim.file s src
    have fit := src.spare.1.place range (stageRoom _ (.head _))
    refine room.execute path (src.place range) fit (held w hit) op head ip ?_
    intro b y back fixed writes result all
    have assigned : ∀ z, ρ s z → Contains r.fp sp b y z (cell c.fr.stage (temp s)) :=
      fun z hz => (unique (ctx := r.context f mem) (held w hit) (held z hz)) ▸ result
    have frame := Keeps.bp all (bp (low := low) (stop := stop) (.inr src.spare.1))
    exact ih (room.next fixed writes) (fun x hx => stageRoom _ (.tail _ hx))
      (claim.save range src fit assigned all) more tail back fun u z rip eq rbp after file =>
        k _ _ rip eq (rbp.trans frame) (writes.trans after) file

end LambekX86Proof.Flat.Stitch.Copy
