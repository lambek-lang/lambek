import LambekX86Proof.ValMachLoad

/-! Relate the fold in the validator to the source access at any
byte offset. Pack elements are assigned consecutive SSA names. -/
namespace LambekX86Proof.ValMach
open LambekSpec LambekBackend RawMachine
open LambekBackend.ValMach (Ctx)

variable {r out : RawState} {c t : Ctx} {x y : Verify.Ctx} {p k l o i : Nat}
  {ds : List Nat} {ws : List IntWidth} {vs : List RawVal}

def loads (c : Ctx) (p k i : Nat) (ds : List Nat) (ws : List IntWidth) :=
  ((ds.zip ws).zipIdx i).foldl (fun u ((d,w),j) => u.load p k (8*j) d w) c

theorem Base.loads {regs} (b : Base r x c p l o)
    (rs : WordReads r.heap l (o+8*i) ws vs)
    (names : ds = List.range' x.vs.size ds.length)
    (size : y.vs.size = x.vs.size + ds.length)
    (bind : bindVals r.regs ds vs = some regs) :
    Batch x c r y (ValMach.loads c p k i ds ws) {r with regs} := by
  induction ds generalizing r x c ws vs i with
  | nil =>
    cases vs <;> cases bind
    cases rs
    exact .grow _ _ (Nat.le_of_eq size.symm)
  | cons d ds ih =>
    cases rs with
    | nil => cases bind
    | @cons _ w ws a vs _ _ get decode bits tail =>
      rw [List.length_cons,List.range'_succ,List.cons.injEq] at names
      obtain ⟨fresh,ids⟩ := names
      let z := frontier (d+1)
      have sz : z.vs.size = d+1 := frontier_size _
      have lt : d < z.vs.size := by rw [sz]; exact Nat.lt_succ_self _
      rw [List.length_cons] at size
      rw [← fresh,← sz] at ids
      have more : y.vs.size = z.vs.size + ds.length := by omega
      rw [show o+8*i+8 = o+8*(i+1) by omega] at tail
      apply (b.load (k := k) fresh lt get decode bits).trans
      exact ih (b.next (off := 8*i) (w := w) (a := a) fresh lt) tail ids more bind

theorem readTransfer (live : p < x.vs.size)
    (wf : r.heap.wellFormed .w64 = true)
    (names : Segment x y ds)
    (act : access .w64 c.ft r p ds false = some out)
    (ok : c.transfer false p k ds = some t) : Batch x c r y t out := by
  obtain ⟨ty,table,act⟩ := option_bind_some act
  cases ty <;> try contradiction
  case ptr ty a lo hi =>
    rw [Ctx.transfer,table] at ok
    dsimp only [Option.bind_eq_bind,Option.bind_some] at ok act
    obtain ⟨⟨l,o⟩,ptr,act⟩ := option_bind_some act
    have base : Base r x c p l o := by
      obtain ⟨val,get,eq⟩ := option_bind_some ptr
      cases val <;> cases eq
      exact ⟨live,get,wf⟩
    obtain ⟨_,count,act⟩ := option_bind_some act
    obtain ⟨bs,read,act⟩ := option_bind_some act
    obtain ⟨vs,dec,bind⟩ := option_bind_some act
    obtain ⟨_,inst,eq⟩ := option_bind_some bind
    cases eq
    cases ty with
    | data => contradiction
    | bits rep _ =>
      cases rep with
      | vec | float => contradiction
      | int w =>
        obtain ⟨_,_,eq⟩ := option_bind_some ok
        cases eq
        apply base.loads (i := 0) (k := k) (ws := [w]) _ names.names names.size inst
        cases count
        rw [decodeElem] at dec
        case x => intros; contradiction
        split at dec <;> try contradiction
        rename_i len
        cases dec
        refine .cons read ?_ rfl .nil
        simp [decodeWidth,show bs.length = w.byteWidth from len]
    | pack _ _ reps =>
      obtain ⟨_,_,eq⟩ := option_bind_some ok
      cases eq
      cases count
      exact base.loads (i := 0) (k := k) (ws := List.replicate reps.length .u64)
        (readSlots wf read dec) names.names names.size inst

end LambekX86Proof.ValMach
