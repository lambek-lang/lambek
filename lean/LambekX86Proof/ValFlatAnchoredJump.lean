import LambekX86Proof.ValFlatAnchoredFall

namespace LambekX86Proof.Flat.Stitch.Listing
open LambekBackend Flow Ctrl
open _root_.X86 _root_.X86.User _root_.X86.User.Linux RuntimeWP

variable {bs tail front : List NativeBlock} {c : Alu.Context} {i j k l off rank hops dest : Nat}
  {xs : NativeLower.Code} {v : V} {a : IntRegs} {Q : Post}
  {view : ElfView} {layout : FlatLayout} {m : MSSAProg} {r : Run view layout m}
  {active : MSSAState → Post} {t : MSSAState} {f : FlatFunc} {mem : f ∈ layout.funcs}

theorem jumpStep {id} (span : AtCode c i j [.x (.jmp (c.fn.native.id,id))])
    (code : Code c.view c.base c.fp v) (ip : a.rip = c.pcAt i)
    (target : Target c id dest) (next : Q {a with rip := c.pcAt dest} v) :
    Step c.host.config c.fp c.world c.goal a v Q := by
  obtain ⟨len,ins,rfl,site,res⟩ := relSite (op := .jmp) (target := .pc (c.fn.native.id,id))
    (n := 5) span ip
  simp only [resolve,address,FlatFunc.target,target.1,beq_self_eq_true,bind,pure,
    Option.bind_eq_some_iff,Option.some.injEq,guard,↓reduceIte] at res
  obtain ⟨_,⟨_,⟨_,_,rfl⟩,rfl⟩,_,_,rfl⟩ := res
  refine .compute (site.ins.fetch code site.here c.ready rfl) fun _ _ _ _ _ => .jmp ?_ ?_
  · rw [relocated]; exact target.2
  rw [relocated]; exact next

def Earlier (rank hops r h : Nat) := r < rank ∨ r = rank ∧ h < hops

theorem Spot.jump (here : Spot (r.context f mem) bs l xs off i rank hops)
    (seq : bs = front ++ ⟨l,xs ++ [.x (.jmp (f.native.id,k))]⟩ :: tail)
    (member : k ∈ bs.map NativeBlock.id)
    (code : Code view r.base r.fp v) (ip : a.rip = pc view r.base i)
    (paid : ∀ dest n h, Trail (r.context f mem) bs k dest n h →
      r.block (r.resume active t) {a with rip := pc view r.base dest} v)
    (silent : ∀ dest n h, Trail (r.context f mem) bs k dest n h → Earlier rank hops n h →
      r.Fragment active t {a with rip := pc view r.base dest} v) :
    r.Fragment active t a v := by
  let c := r.context f mem
  let p := planFor f.native.id bs tail
  cases hops with
  | succ h =>
    obtain ⟨_,rfl,op,id,eq,jump,later⟩ := here.skipped seq
    cases eq
    change (if f.native.id == f.native.id then some k else none) = some id at jump
    simp only [beq_self_eq_true,↓reduceIte,Option.some.injEq] at jump
    subst id
    simpa only [← ip] using silent _ _ _ later (.inr ⟨rfl,Nat.lt_succ_self _⟩)
  | zero =>
    obtain ⟨rfl,j,span,layout⟩ := here.path.kept here.book seq
    change AtCode c off j (p.finish (xs ++ [.x (.jmp (p.fn,k))])) at span
    rw [here.plain.finishJump] at span
    obtain ⟨start,prior,last⟩ := cut span
    cases uniqueEnd here.span prior
    obtain ⟨dest,n,h,target,path⟩ := here.book.entry code member
    split at last
    · rename_i next
      obtain ⟨n,h,lt,trail⟩ := fallTrail (c := c) (k := k) seq next target
      obtain ⟨count,pad,eq⟩ := layout.pad _ _ next target
      cases last.empty
      subst dest
      have tail := silent _ _ _ trail (.inl lt)
      exact Run.Fragment.seq (LinuxBlock.ofBlock (pad_block (c := c) (a := a) pad code ip
        (Q := r.Fragment active t) (.done tail))) (fun _ _ h => h)
    exact LinuxAttempt.ofStep (jumpStep (c := c) last code ip target (paid _ _ _ path))

end LambekX86Proof.Flat.Stitch.Listing
