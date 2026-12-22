import LambekX86Proof.ValFlatAnchoredDirectory

/-! Extract the exact byte interval of every static declaration. Tables
appended to the read-only segment preserve all earlier intervals. -/
namespace LambekX86Proof.Flat.Stitch.Statics
open LambekBackend LambekSpec Ctrl.Link
open _root_.X86 (Byte)

variable {view : ElfView} {fn : FlatFunc} {s z : Acc} {h : RawHeap}
  {ro limit : Nat} {ss : List StaticDecl} {bytes : List Byte}

private theorem tableSites {xs : List FlatSite} (run : forIn xs s (step view fn) = some z) :
    Ctrl.Link.Extends s z := by
  induction xs generalizing s with
  | nil => rw [List.forIn_nil] at run; cases run; exact .refl _
  | cons x xs ih =>
    rw [List.forIn_cons] at run
    obtain ⟨q,hit,rest⟩ := Option.bind_eq_some_iff.mp run
    unfold step at hit
    split at hit
    · obtain ⟨ws,_,eq⟩ := Option.bind_eq_some_iff.mp hit
      cases eq
      apply Ctrl.Link.Extends.trans _ (ih rest)
      refine ⟨fun _ h => .tail _ h,(List.replicate (align s.1 4 - s.1) (0 : Byte)).reverse ++ ws,?_⟩
      simp only [List.reverseAux_eq,List.reverse_append,List.reverse_reverse,List.append_assoc]
    cases hit; exact ih rest

private theorem tables {fs : List FlatFunc} (run : forIn fs s (scan view) = some z) :
    Ctrl.Link.Extends s z := by
  induction fs generalizing s with
  | nil => rw [List.forIn_nil] at run; cases run; exact .refl _
  | cons f fs ih =>
    rw [List.forIn_cons] at run
    simp only [scan,bind,pure,Option.bind_eq_some_iff,Option.some.injEq] at run
    obtain ⟨_,⟨_,first,rfl⟩,rest⟩ := run
    exact (tableSites first).trans (ih rest)

theorem dataPrefix {m fs ts} (run : linkData view m fs ro h = some (ts,bytes)) :
    ∃ limit data more, staticBytes h ro limit m.statics = some data ∧ bytes = data ++ more := by
  let limit := (view.roRange.map fun r => r.2.2.length).getD 0
  change (do
    let data ← staticBytes h ro limit m.statics
    let out ← forIn fs (ro+data.length,data.reverse,[]) (scan view)
    pure (out.2.2,out.2.1.reverse)) = some (ts,bytes) at run
  simp only [bind,pure,Option.bind_eq_some_iff,Option.some.injEq,Prod.mk.injEq] at run
  obtain ⟨data,hit,out,scanOk,rfl,rfl⟩ := run
  obtain ⟨_,more,eq⟩ := tables scanOk
  exact ⟨limit,data,more,hit,by simpa only [List.reverse_reverse] using eq⟩

abbrev Buffer := List Byte × Nat

def emit (h : RawHeap) (ro limit : Nat) (d : StaticDecl) (s : Buffer) :
    Option (ForInStep Buffer) := do
  let b ← h.getBlock (← h.staticLocs.lookup d.id)
  guard (s.2 ≤ b.baseAddr && b.baseAddr + b.size ≤ ro + limit)
  let bs ← b.bytes.mapM (fun x => x.map UInt8.toBitVec)
  return .yield (bs.reverseAux (List.replicate (b.baseAddr-s.2) 0 ++ s.1),b.baseAddr + b.size)

private theorem known {xs : List (Option UInt8)}
    (ok : xs.mapM (fun x => x.map UInt8.toBitVec) = some bytes) : BytesRel xs bytes := by
  induction xs generalizing bytes with
  | nil => cases ok; exact .nil
  | cons x xs ih =>
    simp only [List.mapM_cons,bind,pure,Option.bind_eq_some_iff,Option.some.injEq,
      Option.map_eq_some_iff] at ok
    obtain ⟨_,⟨_,rfl,rfl⟩,_,tail,rfl⟩ := ok
    exact .cons (fun _ eq => by cases eq; rfl) (ih tail)

def Contains (h : RawHeap) (ro : Nat) (bytes : List Byte) (d : StaticDecl) :=
  ∃ l b pre bs post, h.staticLocs.lookup d.id = some l ∧ h.getBlock l = some b ∧
    b.baseAddr = ro + pre.length ∧ BytesRel b.bytes bs ∧ bytes = pre ++ bs ++ post

variable {buf out : Buffer}

theorem contents (size : ∀ l b, h.getBlock l = some b → b.bytes.length = b.size)
    (pos : buf.2 = ro + buf.1.length) (run : forIn ss buf (emit h ro limit) = some out) :
    (∃ extra, out.1.reverse = buf.1.reverse ++ extra) ∧
    ∀ d ∈ ss, Contains h ro out.1.reverse d := by
  induction ss generalizing buf with
  | nil =>
    rw [List.forIn_nil] at run
    cases run
    exact ⟨⟨[],by simp⟩,by simp⟩
  | cons d ss ih =>
    rw [List.forIn_cons] at run
    obtain ⟨q,head,tail⟩ := Option.bind_eq_some_iff.mp run
    simp only [emit,bind,pure,Option.bind_eq_some_iff,Option.some.injEq] at head
    obtain ⟨l,hit,b,get,_,fits,bs,seq,rfl⟩ := head
    simp [guard] at fits
    let gap := List.replicate (b.baseAddr-buf.2) (0 : Byte)
    let pre := buf.1.reverse ++ gap.reverse
    let mid : Buffer := (bs.reverseAux (gap ++ buf.1),b.baseAddr+b.size)
    have cat : mid.1.reverse = pre ++ bs := by simp [mid,pre,List.reverseAux_eq]
    have addr : b.baseAddr = ro + pre.length := by
      simp only [pre,gap,List.length_append,List.length_reverse,List.length_replicate,← Nat.add_assoc,← pos]
      exact (Nat.add_sub_of_le fits.1).symm
    have rel := known seq
    have next : mid.2 = ro + mid.1.length := by
      rw [← List.length_reverse,cat,List.length_append,rel.length,size _ _ get,
        ← Nat.add_assoc,← addr]
    obtain ⟨⟨more,eq⟩,all⟩ := ih next tail
    rw [cat] at eq
    refine ⟨⟨gap.reverse ++ bs ++ more,by rw [eq]; simp [pre]⟩,?_⟩
    intro x mem
    rcases List.mem_cons.mp mem with rfl|later
    · exact ⟨l,b,pre,bs,more,hit,get,addr,rel,eq⟩
    exact all x later

theorem data {m fs ts} (run : linkData view m fs ro h = some (ts,bytes))
    (size : ∀ l b, h.getBlock l = some b → b.bytes.length = b.size) :
    ∀ d ∈ m.statics, Contains h ro bytes d := by
  obtain ⟨cap,bs,more,emitOk,rfl⟩ := dataPrefix run
  unfold staticBytes at emitOk
  change (do
    let out ← forIn m.statics ([],ro) (emit h ro cap)
    pure out.1.reverse) = some bs at emitOk
  obtain ⟨out,loop,eq⟩ := Option.bind_eq_some_iff.mp emitOk
  cases eq
  intro d mem
  obtain ⟨l,b,pre,xs,post,get,loc,addr,rel,cat⟩ := (contents size rfl loop).2 d mem
  exact ⟨l,b,pre,xs,post ++ more,get,loc,addr,rel,by rw [cat,List.append_assoc]⟩

end LambekX86Proof.Flat.Stitch.Statics
