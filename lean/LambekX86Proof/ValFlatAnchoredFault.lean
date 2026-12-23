import LambekX86Proof.ValFlatAnchoredStack

/-! A scalar write starting in the gap faults before any store request.
For a straddling operand the upper page may be translated first. -/
namespace LambekX86Proof.Flat.Stitch.FirstWrite
open X86 X86.User X86.User.Linux RuntimeWP StackFault Prog

variable {cfg : UserConfig} {S : Scope} {v : V} {fp : Footprint}
  {α β : Type} {x : InstrState} {sp hi : U64} {E : Exception → InstrState → Prop}
  {Q : α → InstrState → Prop}

private theorem pick {d P} (both : ∀ b, P b x) :
    LinuxWp cfg S.linux v.kernel fp P E (shows d) x :=
  ⟨trivial,fun b _ => both b⟩

private theorem either {P} (both : ∀ b, P b x) :
    LinuxWp cfg S.linux v.kernel fp P E anyBool x :=
  ⟨trivial,fun _ _ => both _⟩

private theorem missing {k : Translation → Prog α} (plain : Plain x.saved.user)
    (low : sp.toNat < 2^47) (gap : Gap v sp)
    (bad : ∀ d c, (x.delayed = true → d = true) → LinuxWp cfg S.linux v.kernel fp Q E (k (.pageFault c))
      {x with delayed := d}) :
    LinuxWp cfg S.linux v.kernel fp Q E (.ask (.translate sp write64) k) x := by
  refine ⟨?_,?_,fun c => bad true c (fun _ => rfl)⟩
  · simp [Req.Modelled,Access.isShadow,Access.isUser,plain.keys,canonical_low low]
  intro s j a eq ans
  rw [gap.answer eq ans]
  exact bad x.delayed _ id

private theorem mapped {k : Translation → Prog α} (plain : Plain x.saved.user)
    (low : hi.toNat < 2^47) (hit : (v.kernel.space.lookup .write hi.toNat).isSome)
    (good : ∀ p, LinuxWp cfg S.linux v.kernel fp Q E (k (.ok p)) x)
    (bad : ∀ c, LinuxWp cfg S.linux v.kernel fp Q E (k (.pageFault c))
      {x with delayed := true}) :
    LinuxWp cfg S.linux v.kernel fp Q E (.ask (.translate hi write64) k) x := by
  refine ⟨?_,?_,bad⟩
  · simp [Req.Modelled,Access.isShadow,Access.isUser,plain.keys,canonical_low low]
  intro s j a eq ans
  cases ans with
  | translate =>
    obtain ⟨p,hp⟩ := Option.isSome_iff_exists.mp hit
    change LinuxWp _ _ _ _ _ _ (k (s.kernel.space.translate hi write64)) _
    rw [eq,AddressSpace.translate,show write64.kind = .write from rfl,hp]
    exact good _
  | unpromised => exact good _

private theorem lowerFirst {k : Translation → Prog β} {ex}
    (plain : Plain x.saved.user) (low : hi.toNat < 2^47)
    (hit : (v.kernel.space.lookup .write hi.toNat).isSome)
    (ok : ∀ p, ∃ b, k (.ok p) = .ret b)
    (fault : ∀ c, k (.pageFault c) = .exit (.raise (.pageFault hi write64 c)))
    (retry : ∀ c, E (.pageFault hi write64 c) {x with delayed := true})
    (fail : ∀ d, E ex {x with delayed := d}) {P : α × β → InstrState → Prop} :
    LinuxWp cfg S.linux v.kernel fp P E
      (interleave (.exit (.raise ex)) (.ask (.translate hi write64) k)) x := by
  rw [interleave,overtake]
  refine .bind (either fun b => ?_)
  cases b
  · exact fail _
  refine mapped plain low hit ?_ ?_
  · intro p
    obtain ⟨_,eq⟩ := ok p
    rw [eq,overtake]
    exact fail _
  intro c
  rw [fault,overtake]
  refine .bind (either fun b => ?_)
  cases b
  · exact fail _
  exact retry _

private theorem straddle {t : Translation → Prog α} {u : Translation → Prog β}
    (plain : Plain x.saved.user) (low : sp.toNat < 2^47) (gap : Gap v sp)
    (upper : hi.toNat < 2^47) (hit : (v.kernel.space.lookup .write hi.toNat).isSome)
    (left : ∀ c, t (.pageFault c) = .exit (.raise (.pageFault sp write64 c)))
    (ok : ∀ p, ∃ b, u (.ok p) = .ret b)
    (right : ∀ c, u (.pageFault c) = .exit (.raise (.pageFault hi write64 c)))
    (retry : ∀ c, E (.pageFault hi write64 c) {x with delayed := true})
    (fail : ∀ d c, E (.pageFault sp write64 c) {x with delayed := d})
    {P : α × β → InstrState → Prop} :
    LinuxWp cfg S.linux v.kernel fp P E
      (interleave (.ask (.translate sp write64) t) (.ask (.translate hi write64) u)) x := by
  rw [interleave,overtake]
  refine .bind (either fun b => ?_)
  cases b
  · refine missing plain low gap fun d c _ => ?_
    rw [left]
    exact lowerFirst (x := {x with delayed := d}) plain upper hit ok right retry (fun _ => fail _ _)
  refine mapped plain upper hit ?_ ?_
  · intro p
    obtain ⟨_,eq⟩ := ok p
    rw [eq,overtake]
    refine missing plain low gap fun _ c _ => ?_
    rw [left,interleave,overtake]
    exact fail _ _
  intro c
  rw [right,overtake]
  refine .bind (either fun b => ?_)
  cases b
  · refine missing plain low gap fun d e keep => ?_
    have eq : d = true := keep rfl
    subst d
    rw [left,interleave,overtake]
    refine .bind (either fun b => ?_)
    cases b
    · exact fail _ _
    exact retry _
  exact retry _

theorem locate {n top : Nat} {P : Loc → InstrState → Prop}
    (plain : Plain x.saved.user) (low : sp.toNat+n ≤ 2^47) (small : n ≤ 8)
    (gap : Gap v sp) (adj : pageOf sp + 1 = v.kernel.stack.low)
    (room : Scratch fp v (v.kernel.stack.low * pageBytes) top) (fits : sp.toNat+n ≤ top)
    (retry : ∀ hi : U64, (v.kernel.space.lookup .write hi.toNat).isSome →
      ∀ c, E (.pageFault hi write64 c) {x with delayed := true})
    (fail : ∀ d c, E (.pageFault sp write64 c) {x with delayed := d})
    (pos : 0 < n) :
    LinuxWp cfg S.linux v.kernel fp P E (Physical.locate sp n write64) x := by
  have bound : sp.toNat < 2^47 := by omega
  have first {k R} : LinuxWp cfg S.linux v.kernel fp R E
      (Physical.locateInPage sp k write64) x := by
    rw [Physical.locateInPage,Physical.translate,write64,wrap64]
    exact missing plain bound gap (fun d c _ => fail d c)
  rw [Physical.locate]
  by_cases same : n ≤ pageBytes - sp.toNat % pageBytes
  · rw [Nat.min_eq_left same,ite_eq_left (by simp),Physical.locateLines]
    dsimp only
    split
    · exact first
    refine .bind (pick fun b => ?_)
    cases b
    · exact first
    exact .bind first
  let i := pageBytes - sp.toNat % pageBytes
  have lt : i < n := Nat.lt_of_not_ge same
  have one : (n-i-1) / pageBytes + 1 = 1 := by unfold pageBytes; omega
  rw [Nat.min_eq_right (Nat.le_of_lt lt), ite_eq_right (by simp; omega), one]
  let hi := sp + Bits.ofNat 64 i
  have add : hi.toNat = sp.toNat + i := toNat_add (by omega)
  have base : hi.toNat = v.kernel.stack.low * pageBytes := by
    rw [add,← adj]
    unfold pageOf i pageBytes
    omega
  obtain ⟨_,_,wr⟩ := room hi.toNat (Nat.le_of_eq base.symm) (by omega)
  obtain ⟨_,found,_⟩ := wr.head
  have hit := Option.isSome_of_eq_some found
  have upper : hi.toNat < 2^47 := by omega
  change LinuxWp _ _ _ _ _ _ ((Physical.retried (parAll _
    [Physical.locateInPage sp i write64, Physical.locateInPage hi
      (min pageBytes (n-i)) write64])).bind fun ls => .ret ls.flatten) _
  refine .bind (.bind (.bind (pick fun b => ?_)))
  cases b
  · exact .bind first
  refine .bind ?_
  rw [interleaveAll, Physical.locateInPage,Physical.locateInPage,Physical.translate,
    Physical.translate,write64,wrap64,wrap64]
  refine straddle (α := Loc) (β := List Loc) plain bound gap upper hit ?_ ?_ ?_ (retry hi hit) fail
  · intro; rfl
  · intro; exact ⟨_,rfl⟩
  · intro; rfl

end LambekX86Proof.Flat.Stitch.FirstWrite
