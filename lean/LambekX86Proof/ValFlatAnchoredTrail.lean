import LambekX86Proof.ValFlatAnchoredClosed
import LambekX86Proof.ValFlatAnchoredHeader

/-! A redirected PC represents a finite path of singleton jumps followed
by one retained block. The two counts distinguish a forward fallthrough
from consuming one virtual jump at the same physical address. -/
namespace LambekX86Proof.Flat.Stitch.Listing
open LambekBackend Flow Ctrl
open _root_.X86 _root_.X86.User _root_.X86.User.Linux RuntimeWP

structure Book (c : Alu.Context) (bs : List NativeBlock) : Prop where
  listing : c.fn.native.blocks = NativeLower.forwardJumps c.fn.native.id bs
  unique : (bs.map NativeBlock.id).Nodup
  closed : ∀ i j x, NativeBlock.mk i [x] ∈ bs → localJump c.fn.native.id x = some j →
    j ∈ bs.map NativeBlock.id

inductive Trail (c : Alu.Context) (bs : List NativeBlock) : Nat → Nat → Nat → Nat → Prop
  | here {b : NativeBlock} {pre tail off}
      (seq : bs = pre ++ b :: tail)
      (stop : (links c.fn.native.id bs).get b.id = none)
      (address : c.fn.labels.lookup b.id = some off) :
      Trail c bs b.id off tail.length 0
  | skip {i k off remaining count op}
      (mem : NativeBlock.mk i [op] ∈ bs) (jump : localJump c.fn.native.id op = some k)
      (later : Trail c bs k off remaining count) :
      Trail c bs i off remaining (count+1)

variable {c : Alu.Context} {bs pre tail : List NativeBlock} {b : NativeBlock}
  {i j k off remaining count : Nat} {s : NativeLower.Out} {v : V}

theorem Book.ofLower {ctx : NativeLower.Ctx} {out : NativeLower.Out} {e : MSSAExpr}
    (arch : ctx.arch = .x86_64) (scalar : checkScalarExpr c.prog e = true)
    (start : s.blocks = #[] ∧ s.label = 0 ∧ s.fresh = 1)
    (ok : NativeLower.expr ctx {} s e = .ok out)
    (listing : c.fn.native.blocks = NativeLower.forwardJumps c.fn.native.id (completed out)) :
    Book c (completed out) := by
  obtain ⟨empty,zero,one⟩ := start
  have supply : Supply s [] := by rw [Supply,empty,zero,one]; exact List.Perm.refl _
  have initial : Sealed s := by simp [Sealed,empty]
  have known : Known s {} := by
    refine ⟨?_,fun _ _ h => nomatch h⟩
    intro j k ps hit
    change (LambekSpec.Verify.Table.nil : LambekSpec.Verify.Table (Nat × MPorts)).get j =
      some (k,ps) at hit
    unfold LambekSpec.Verify.Table.get at hit
    generalize (j+1).log2 = depth at hit
    cases depth <;> contradiction
  have all := supply.expression scalar ok
  have done := (initial.expression known arch scalar ok).1
  exact ⟨listing,all.complete.symm.nodup List.nodup_range,
    fun _ _ _ mem hit => done.targets all mem hit⟩

theorem Book.entry (book : Book c bs) (code : Code c.view c.base c.fp v)
    (member : i ∈ bs.map NativeBlock.id) :
    ∃ off remaining count, Target c (follow (links c.fn.native.id bs) bs.length i) off ∧
      Trail c bs i off remaining count := by
  obtain ⟨_,_,placed,_⟩ := flatLayout_placed c.placed
  obtain ⟨chain,stop,off,hit,_⟩ :=
    forwardJumps_target book.closed member book.listing (placed.lookup c.member).2
  have enter {i j} (chain : Chain c.fn.native.id bs i j)
      (stop : (links c.fn.native.id bs).get j = none)
      (hit : c.fn.labels.lookup j = some off) (within : i ∈ bs.map NativeBlock.id) :
      ∃ remaining count, Trail c bs i off remaining count := by
    induction chain with
    | refl =>
      obtain ⟨b,mem,rfl⟩ := List.mem_map.mp within
      obtain ⟨before,after,seq⟩ := List.append_of_mem mem
      exact ⟨_,_,.here seq stop hit⟩
    | step mem jump _ ih =>
      obtain ⟨_,_,more⟩ := ih stop hit (book.closed _ _ _ mem jump)
      exact ⟨_,_,.skip mem jump more⟩
  obtain ⟨_,_,trail⟩ := enter chain stop hit member
  exact ⟨_,_,_,⟨hit,label_low code hit⟩,trail⟩

private theorem sameSplit {bs xs ys : List NativeBlock} {a b : NativeBlock}
    (nd : (bs.map NativeBlock.id).Nodup)
    (left : bs = pre ++ a :: xs) (right : bs = tail ++ b :: ys) (eq : a.id = b.id) :
    a = b ∧ xs = ys := by
  subst bs
  induction pre generalizing tail with
  | nil =>
    cases tail with
    | nil => exact List.cons.inj right
    | cons hd tail =>
      obtain ⟨_,rest⟩ := List.cons.inj right
      exact ((List.nodup_cons.mp nd).1 (by rw [rest,eq]; simp)).elim
  | cons hd pre ih =>
    cases tail with
    | nil =>
      obtain ⟨rfl,_⟩ := List.cons.inj right
      exact ((List.nodup_cons.mp nd).1 (by rw [← eq]; simp)).elim
    | cons _ tail => exact ih (List.nodup_cons.mp nd).2 (List.cons.inj right).2

theorem Trail.kept (here : Trail c bs b.id off remaining 0)
    (book : Book c bs) (seq : bs = pre ++ b::tail) :
    remaining = tail.length ∧
    ∃ j, AtCode c off j ((planFor c.fn.native.id bs tail).finish b.code) ∧
      Layout c (planFor c.fn.native.id bs tail) j := by
  generalize eq : b.id = id at here
  cases here with
  | here prior stop addr =>
    obtain ⟨rfl,rfl⟩ := sameSplit book.unique seq prior eq
    obtain ⟨_,_,hit,span,layout⟩ := forward_layout seq book.listing stop
    cases Option.some.inj (hit.symm.trans addr)
    exact ⟨rfl,_,span,layout⟩

theorem Trail.skipped (here : Trail c bs b.id off remaining (count+1))
    (book : Book c bs) (seq : bs = pre ++ b::tail) :
    ∃ op k, b.code = [op] ∧ localJump c.fn.native.id op = some k ∧
      Trail c bs k off remaining count := by
  generalize eq : b.id = id at here
  cases here with
  | skip mem jump later =>
    obtain ⟨_,_,other⟩ := List.append_of_mem mem
    have same := (sameSplit book.unique seq other eq).1
    exact ⟨_,_,congrArg NativeBlock.code same,jump,later⟩

end LambekX86Proof.Flat.Stitch.Listing
