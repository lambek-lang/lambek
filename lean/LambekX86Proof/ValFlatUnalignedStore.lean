import LambekX86Proof.ValFlatUnalignedLoad

/-! A store to distinct physical bytes is invariant under permutation.
The same proof works when the model repeats the list of requests. -/
namespace X86.User.WpEnv
open Insn
variable {s : WpEnv} {x : InstrState} {la d : U64} {seg : Seg}
  {a : IntRegs} {origin : AddrOrigin} {Q : IntRegs → Contents → Prop} {w : Size}

namespace Unaligned
variable {n : Nat} {v : Bits n} {loc : Loc} {ps : List Piece}

private theorem distinct {sp : AddressSpace} {fp m start old}
    (apart : sp.Apart) (held : PointsTo sp fp m .write start old) :
    (sp.loc .write start old.length).Nodup := by
  induction old generalizing start with
  | nil => exact List.nodup_nil
  | cons b old ih =>
    obtain ⟨p,found,_⟩ := held.head
    rw [List.length_cons,AddressSpace.loc_succ found,List.nodup_cons]
    refine ⟨fun inside => ?_,ih held.tail⟩
    obtain ⟨i,_,hit⟩ := AddressSpace.mem_loc inside
    have := apart _ _ _ _ p found hit
    omega

private def placed (v : Bits n) (p : Piece) := p.loc.place (v >>> (8*p.offset))

private theorem placement (cover : Covers loc ps) (v : Bits n) :
    (ps.flatMap (placed v)).Perm (loc.place v) := by
  have perm := cover.map (fun z => (z.1, v.lane 8 z.2))
  rw [List.map_flatMap] at perm
  unfold placed
  simp only [piecePlace]
  exact perm

/-- Agreement outside the target suffices for identical results. In
particular, the initial memory may already have seen a complete pass. -/
private theorem writePerm {bs cs : Bytes} {m m' : Contents}
    (perm : bs.Perm cs) (nd : cs.loc.Nodup)
    (same : ∀ a, a ∉ cs.loc → m.get a = m'.get a) :
    m.write bs = m'.write cs := by
  have keys : bs.loc.Perm cs.loc := perm.map Prod.fst
  apply Table.ext
  intro a
  by_cases hit : a ∈ cs.loc
  · obtain ⟨y,mem,rfl⟩ := List.mem_map.mp hit
    exact (Contents.holds_iff.mp (m.holds_write (keys.symm.nodup nd)) y
      (perm.mem_iff.mpr mem)).trans (Contents.holds_iff.mp (m'.holds_write nd) y mem).symm
  rw [Contents.get_write,Contents.get_write,written_outside (mt keys.mem_iff.mp hit),
    written_outside hit,same a hit]

private theorem appendWrite (x : InstrState) (bs cs : Bytes) :
    x.write (bs ++ cs) = (x.write bs).write cs := by
  simp [InstrState.write,Contents.write,List.foldl_append]

private theorem writeParts {P}
    (allowed : ∀ p ∈ ps, s.space.Permits .write p.loc)
    (rights : ∀ p ∈ ps, s.footprint.Writes p.loc)
    (next : P () (x.write (ps.flatMap (placed v)))) :
    s.Wp (Prog.forM (Physical.storePiece .plain v) ps) x P := by
  induction ps generalizing x with
  | nil => exact next
  | cons p ps ih =>
    rw [List.flatMap_cons,appendWrite] at next
    have eq : (placed v p).loc = p.loc := Loc.place_loc _ _
    refine ⟨?_,?_,ih (fun q h => allowed q (.tail _ h)) (fun q h => rights q (.tail _ h)) next⟩
    · change s.space.Permits .write (placed v p).loc
      rw [eq]; exact allowed p (.head _)
    · change s.footprint.Writes (placed v p).loc
      rw [eq]; exact rights p (.head _)

private theorem pieces {P} (cover : Covers loc ps) (nd : loc.Nodup)
    (allowed : s.space.Permits .write loc) (rights : s.footprint.Writes loc)
    (next : P () (x.write (loc.place v))) :
    s.Wp (Physical.storePieces .plain v ps) x P := by
  have perm := placement cover v
  have keys : (loc.place v).loc.Nodup := by rw [Loc.place_loc]; exact nd
  have pass : x.write (ps.flatMap (placed v)) = x.write (loc.place v) :=
    congrArg (fun m => {x with mem := m}) (writePerm perm keys (fun _ _ => rfl))
  have twice : (x.write (loc.place v)).write (ps.flatMap (placed v)) = x.write (loc.place v) := by
    refine congrArg (fun m => {x with mem := m}) (writePerm perm keys ?_)
    intro a outside
    change (x.mem.write (loc.place v)).get a = _
    rw [Contents.get_write, written_outside outside]
  have run (again : Bool) :
      s.Wp (Prog.forM (Physical.storePiece .plain v) (if again then ps ++ ps else ps)) x P := by
    have sub : ∀ p ∈ (if again then ps ++ ps else ps), p.loc ⊆ loc := by
      intro p mem
      apply cover.subset
      cases again <;> simpa using mem
    refine writeParts (fun p h a ha => allowed a (sub p h ha))
      (fun p h a ha => rights a (sub p h ha)) ?_
    cases again
    · rwa [ite_eq_right (by decide), pass]
    rwa [ite_eq_left rfl, List.flatMap_append, appendWrite, pass, twice]
  rw [Physical.storePieces,Physical.mayRepeat,Prog.showsIf]
  split
  · exact .bind (.bind (choice run))
  exact run false

theorem store {cpu P old} (v : Bits w.bits) (apart : s.space.Apart)
    (held : PointsTo s.space s.footprint x.mem .write la.toNat old)
    (size : old.length = w.bytes)
    (next : P () {x with mem := s.space.store x.mem la.toNat v.toBytes}) :
    s.Wp (Physical.store cpu .ordinary .plain (s.space.loc .write la.toNat w.bytes) v) x P := by
  have nd := distinct apart held
  have rights := held.writes
  have len := congrArg List.length held.values
  rw [List.length_map] at len
  rw [size] at nd rights len
  let loc := s.space.loc .write la.toNat w.bytes
  have zip : loc.place v = loc.zip v.toBytes := by
    have length : loc.length = w.bytes := len
    apply List.ext_getElem <;> simp [Loc.place,Bits.toBytes,length,Size.bytes]
  rw [AddressSpace.store,show v.toBytes.length = w.bytes from Encode.length_toBytes v,← zip] at next
  exact .bind (splitCovers fun _ cover => pieces cover nd permits_loc rights next)

end Unaligned

theorem Computes.storeMemAny (plain : Plain x.saved.user) (restarts : s.Restarts x)
    (flat : seg = .ds ∨ seg = .ss) (addr : scalarAddr a origin d = la)
    (w : Size) (b : RegImm w) {old} (low : la.toNat + w.bytes ≤ 2^47) (apart : s.space.Apart)
    (held : PointsTo s.space s.footprint x.mem .write la.toNat old) (size : old.length = w.bytes)
    (k : Q a (s.space.store x.mem la.toNat (operand a.gpr b).toBytes)) :
    s.Computes (.move (.mov w (.mem ⟨seg, origin, d, .b64⟩ b))) a x Q := by
  rintro r o rfl
  have read : b.read s.env r = .ret (operand r.gpr b, r) := by
    cases b with
    | imm => rfl
    | reg b => cases b <;> rfl
  refine .bind (.done rfl (.bind (.done read (.bind (.bind (.done (Unaligned.address addr) ?_))))))
  refine Runs.mono (.locateAny o plain restarts flat held size
    (by cases w <;> decide) (by cases w <;> decide) low) ?_
  rintro loc r2 x2 ⟨eq,eqx,here,_⟩
  subst r2 x2 loc
  exact .bind (.done rfl (.lift (Unaligned.store (w := w) (operand r.gpr b) apart held size
    ⟨rfl, _, rfl, k⟩)))

end X86.User.WpEnv
