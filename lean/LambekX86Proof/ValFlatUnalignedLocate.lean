import LambekX86Proof.ValFlatUnalignedPages

/-! Locating a scalar in the low canonical half. The page split is on
linear addresses. Physical frames need not be consecutive. -/
namespace X86.User.WpEnv
variable {s : WpEnv} {x : InstrState} {r : Regs} {la : U64} {seg : Seg}
  {kind : AccessKind} {bytes : List Byte} {n : Nat}

namespace Unaligned

private theorem contiguous {sp : AddressSpace} {p a : Nat}
    (found : sp.lookup kind a = some p) (inside : a % pageBytes + n ≤ pageBytes) :
    List.range' p n = sp.loc kind a n := by
  induction n generalizing p a with
  | zero => rfl
  | succ n ih =>
    rw [AddressSpace.loc_succ found, List.range'_succ]
    cases n with
    | zero => rfl
    | succ n =>
      obtain ⟨m, mapped, rfl⟩ := Option.map_eq_some_iff.mp found
      unfold pageBytes at *
      apply congrArg (List.cons _)
      apply ih _ (by omega)
      rw [AddressSpace.lookup, show (a+1) / pageBytes = a / pageBytes by unfold pageBytes; omega,
        mapped, Option.map_some]
      exact congrArg some (by unfold PAddr pageBytes; omega)

private theorem locAdd {sp : AddressSpace} {a i j : Nat} :
    sp.loc kind a i ++ sp.loc kind (a+i) j = sp.loc kind a (i+j) := by
  rw [AddressSpace.loc, AddressSpace.loc, ← List.filterMap_append, List.range'_append_1]
  rfl

private theorem page (plain : Plain x.saved.user)
    (held : PointsTo s.space s.footprint x.mem kind la.toNat bytes)
    (low : la.toNat < 2^47) (pos : 0 < bytes.length)
    (inside : la.toNat % pageBytes + n ≤ pageBytes) :
    Page s x (s.space.loc kind la.toNat n)
      (Physical.locateInPage la n ⟨kind,.user,.b64⟩) := by
  obtain ⟨p, (found : s.space.lookup kind la.toNat = some p), _⟩ := held.at (k := 0) pos
  have shadow : Access.isShadow ⟨kind,.user,.b64⟩ = false := by
    cases kind <;> simp_all [AddressSpace.lookup, Mapping.allows, Access.isShadow]
  rw [← contiguous found inside, Physical.locateInPage, Physical.translate, wrap64]
  refine .ask ?_ found rfl (fun _ => rfl)
  simp [Req.Modelled, shadow, plain.keys, canonical_low low, Access.isUser]

private theorem pagesAt {Q} (plain : Plain x.saved.user) (rs : s.Restarts x)
    (held : PointsTo s.space s.footprint x.mem kind la.toNat bytes)
    (size : bytes.length = n) (pos : 0 < n) (small : n ≤ 8) (low : la.toNat + n ≤ 2^47)
    (k : Q (s.space.loc kind la.toNat n) x) :
    s.Wp (Physical.locate la n ⟨kind,.user,.b64⟩) x Q := by
  have start {n} := page (n := n) plain held (by omega) (by omega)
  have tail (i : Nat) (lt : i < n) (inside : (la.toNat+i) % pageBytes + (n-i) ≤ pageBytes) :
      Page s x (s.space.loc kind (la.toNat+i) (n-i))
        (Physical.locateInPage (la + Bits.ofNat 64 i) (n-i) ⟨kind,.user,.b64⟩) := by
    have eq := toNat_add (la := la) (k := i) (by omega)
    rw [← eq]
    apply page (bytes := bytes.drop i) plain
    · rw [eq]; exact held.drop i
    · omega
    · rw [List.length_drop]; omega
    rwa [eq]
  have join (i : Nat) (lt : i < n) :
      Q (s.space.loc kind la.toNat i ++ s.space.loc kind (la.toNat+i) (n-i)) x := by
    rw [locAdd, Nat.add_sub_of_le (Nat.le_of_lt lt)]
    exact k
  rw [Physical.locate]
  by_cases fits : n ≤ pageBytes - la.toNat % pageBytes
  · rw [Nat.min_eq_left fits, ite_eq_left (by simp), Physical.locateLines]
    have whole := start (n := n) (by unfold pageBytes at *; omega)
    dsimp only
    split
    · exact whole.wp rs k
    next crosses =>
      let i := lineBytes - la.toNat % lineBytes
      have lt : i < n := Nat.lt_of_not_ge (fun le => crosses (leb_iff.mpr le))
      refine .bind (choice fun apart => ?_)
      cases apart
      · exact whole.wp rs k
      have head := start (n := i) (by unfold pageBytes at *; omega)
      have rest := tail i lt (by unfold pageBytes at *; omega)
      exact .bind (head.wp rs (.bind (rest.wp rs (join i lt))))
  let i := pageBytes - la.toNat % pageBytes
  have lt : i < n := Nat.lt_of_not_ge fits
  have one : (n-i-1) / pageBytes + 1 = 1 := by unfold pageBytes; omega
  rw [Nat.min_eq_right (Nat.le_of_lt lt), ite_eq_right (by simp; omega), one]
  have head := start (n := i) (by dsimp [i,pageBytes]; omega)
  have rest := tail i lt (by dsimp [i,pageBytes]; omega)
  have last : min pageBytes (n-i) = n-i := Nat.min_eq_right (by unfold pageBytes; omega)
  change s.Wp ((Physical.retried (Prog.parAll _
    [Physical.locateInPage la i _, Physical.locateInPage (la + Bits.ofNat 64 i)
      (min pageBytes (n-i)) _])).bind fun ls => .ret ls.flatten) x Q
  rw [last]
  refine .bind (pages head rest rs ?_)
  change Q [_,_].flatten x
  simpa using join i lt

end Unaligned

theorem Runs.locateAny (o : Ordinary s.config r) (plain : Plain x.saved.user)
    (restarts : s.Restarts x) (flat : seg = .ds ∨ seg = .ss)
    (held : PointsTo s.space s.footprint x.mem kind la.toNat bytes)
    (size : bytes.length = n) (pos : 0 < n) (small : n ≤ 8) (low : la.toNat + n ≤ 2^47) :
    s.Runs (Sem.locate seg la n kind) r x fun loc r' x' =>
      r' = r ∧ x' = x ∧ loc = s.space.loc kind la.toNat n ∧ loc.length = n := by
  have span : Span la n := ⟨low,pos⟩
  have zero : Segmentation.longModeBase r seg = 0#64 := by rcases flat with rfl | rfl <;> rfl
  refine .bind (.done (o.linearAligned (.flat zero span) span) ?_)
  refine .bind (.done (o.programAccess _) (.lift ?_))
  refine Unaligned.pagesAt plain restarts held size pos small low ⟨rfl,rfl,rfl,?_⟩
  have len := congrArg List.length held.values
  rwa [List.length_map, size] at len

end X86.User.WpEnv
