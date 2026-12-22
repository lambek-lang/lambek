import LambekX86Proof.ValFlatUnalignedSplit

/-! Each load request can see a different memory. Stability identifies
the bytes of that request with the corresponding slice of the operand.
Bitwise OR needs coverage but does not depend on issue order. -/
namespace X86.User.WpEnv
open Insn
variable {s : WpEnv} {x : InstrState} {r : Regs} {la d : U64} {seg : Seg}
  {a : IntRegs} {origin : AddrOrigin} {Q : IntRegs → Contents → Prop} {g : Gpr} {w : Size}

namespace Unaligned
variable {n : Nat} {v : Bits n} {loc : Loc} {ps : List Piece}

private theorem pieceRead {m : Contents} (whole : m.holds (loc.place v) = true)
    (cover : Covers loc ps) {p : Piece} (mem : p ∈ ps) :
    m.read (8*p.loc.length) p.loc = v.slice (8*p.offset) (8*p.loc.length) := by
  have digits : ∀ y ∈ indexed p, (m.get y.1).toNat = v.toNat / 2^(8*y.2) % 256 := by
    intro y hy
    have inside := cover.mem_iff.mp (List.mem_flatMap.mpr ⟨p,mem,hy⟩)
    have val := Contents.holds_iff.mp whole _ (List.mem_map_of_mem inside)
    exact (congrArg BitVec.toNat val).trans (Bits.toNat_lane v y.2)
  have eq := (digits_iff m.get v.toNat p.loc p.offset).mp digits
  rw [Contents.read,Bits.ofBytes,Bits.ofList,BitVec.toNat_eq,BitVec.toNat_ofNat,← eq,
    Nat.mod_mod,Bits.slice,Bits.zext,BitVec.toNat_setWidth,BitVec.toNat_ushiftRight,
    Nat.shiftRight_eq_div_pow]

private def part (v : Bits n) (p : Piece) : Bits n :=
  (v.slice (8*p.offset) (8*p.loc.length)).zext n <<< (8*p.offset)

private theorem orBit (xs : List Piece) (acc : Bits n) (i : Nat) :
    ((xs.map (part v)).foldl (· ||| ·) acc).getLsbD i = true ↔
      acc.getLsbD i = true ∨ ∃ p ∈ xs, (part v p).getLsbD i = true := by
  induction xs generalizing acc with
  | nil => simp
  | cons p xs ih =>
    rw [List.map_cons,List.foldl_cons,ih,BitVec.getLsbD_or,Bool.or_eq_true]
    simp [or_assoc]

private theorem partBit {i : Nat} (hi : i < n) (p : Piece) :
    (part v p).getLsbD i = true ↔
      (p.offset ≤ i / 8 ∧ i / 8 < p.offset + p.loc.length) ∧ v.getLsbD i = true := by
  by_cases le : 8*p.offset ≤ i
  · have eq : 8*p.offset + (i-8*p.offset) = i := by omega
    have lt : i-8*p.offset < n := by omega
    have within : i-8*p.offset < 8*p.loc.length ↔ i / 8 < p.offset + p.loc.length := by omega
    simp [part,Bits.slice,Bits.zext,
      hi,lt,eq,within,show p.offset ≤ i / 8 by omega,show ¬i < 8*p.offset by omega]
  simp [part,BitVec.getLsbD_shiftLeft,show i < 8*p.offset by omega,show ¬p.offset ≤ i / 8 by omega]

private theorem combine (v : Bits n) (len : n = 8*loc.length) (cover : Covers loc ps) :
    (ps.map (part v)).foldl (· ||| ·) 0#n = v := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [Bool.eq_iff_iff,orBit]
  constructor
  · rintro (bad | ⟨p,_,h⟩)
    · simp at bad
    exact ((partBit hi p).mp h).2
  intro value
  obtain ⟨p,mem,range⟩ := cover.offset (i := i/8) (by omega)
  exact .inr ⟨p,mem,(partBit hi p).mpr ⟨range,value⟩⟩

private theorem readParts {P}
    (allowed : ∀ p ∈ ps, s.space.Permits .read p.loc)
    (value : ∀ p ∈ ps, ∀ m, s.footprint.Same x.mem m →
      m.read (8*p.loc.length) p.loc = v.slice (8*p.offset) (8*p.loc.length))
    (next : P (ps.map (part v)) x) :
    s.Wp (Prog.mapM (Physical.loadPiece n) ps) x P := by
  induction ps generalizing P with
  | nil => exact next
  | cons p ps ih =>
    rw [Prog.mapM]
    refine .bind ⟨trivial,.inl ⟨allowed p (.head _),fun m same => ?_⟩⟩
    change s.Wp ((Prog.mapM (Physical.loadPiece n) ps).bind fun vs =>
      .ret ((Bits.zext n (m.read (8*p.loc.length) p.loc) <<< (8*p.offset)) :: vs)) x P
    rw [value p (.head _) m same]
    exact .bind (ih (fun q h => allowed q (.tail _ h)) (fun q h => value q (.tail _ h)) next)

theorem load {cpu P} {v : Bits w.bits}
    (held : PointsTo s.space s.footprint x.mem .read la.toNat v.toBytes)
    (next : P v x) :
    s.Wp (Physical.load cpu .ordinary w.bits (s.space.loc .read la.toNat w.bytes)) x P := by
  let loc := s.space.loc .read la.toNat w.bytes
  have size : v.toBytes.length = w.bytes := Encode.length_toBytes v
  have len : w.bits = 8*loc.length := by
    have h := congrArg List.length held.values
    rw [List.length_map,size] at h
    rw [show loc.length = w.bytes from h]
    cases w <;> rfl
  refine .bind (splitCovers fun ps cover => ?_)
  refine .bind (readParts (v := v) (fun p mem a ha => permits_loc a (cover.subset mem ha)) ?_ ?_)
  · intro p mem m same
    apply pieceRead (loc := loc) _ cover mem
    rw [Contents.holds_place len, Contents.read]
    have seen := held.seen same
    rw [size] at seen
    rw [seen,Encode.ofBytes_toBytes (by cases w <;> decide),Encode.zext_self]
  change P ((ps.map (part v)).foldl (· ||| ·) 0#w.bits) x
  rwa [combine v len cover]

theorem address {env} (addr : scalarAddr (intRegs r.user) origin d = la) :
    effectiveAddress ⟨seg, origin, d, .b64⟩ env r = .ret (la, r) := by
  subst la
  cases origin <;> rfl

end Unaligned

variable (plain : Plain x.saved.user) (restarts : s.Restarts x)
    (flat : seg = .ds ∨ seg = .ss) (addr : scalarAddr a origin d = la)
include plain restarts flat addr

private theorem Runs.readScalarAny {v : Bits w.bits} {P} (o : Ordinary s.config r)
    (now : intRegs r.user = a) (low : la.toNat + w.bytes ≤ 2^47)
    (held : PointsTo s.space s.footprint x.mem .read la.toNat v.toBytes) (k : P v r x) :
    s.Runs (readMem w ⟨seg, origin, d, .b64⟩) r x P := by
  subst a
  refine .bind (.bind (.done (Unaligned.address addr) ?_))
  refine Runs.mono (.locateAny o plain restarts flat held (Encode.length_toBytes v)
    (by cases w <;> decide) (by cases w <;> decide) low) ?_
  rintro _ _ _ ⟨rfl,rfl,rfl,_⟩
  exact .bind (.done rfl (.lift (Unaligned.load (w := w) held k)))

theorem Computes.loadMemAny (w : Size) {v : Bits w.bits} (low : la.toNat + w.bytes ≤ 2^47)
    (held : PointsTo s.space s.footprint x.mem .read la.toNat v.toBytes)
    (k : Q (a.set g (writeback w (a.gpr.get g) v)) x.mem) :
    s.Computes (.move (.mov w (.reg (.low g) (.mem ⟨seg, origin, d, .b64⟩)))) a x Q := by
  rintro r o rfl
  exact .bind (.done rfl (.bind (.readScalarAny plain restarts flat addr o rfl low held
    ⟨rfl, _, rfl, k⟩)))

theorem Computes.loadExtendAny (sign : Sign) (dst : Size16Up) (width : Size32Down)
    {v : Bits width.size.bits} (low : la.toNat + width.size.bytes ≤ 2^47)
    (held : PointsTo s.space s.footprint x.mem .read la.toNat v.toBytes)
    (k : Q (a.set g (writeback dst.size (a.gpr.get g) (sign.extend dst.bits v))) x.mem) :
    s.Computes (.move (.extend sign dst g width (.mem ⟨seg, origin, d, .b64⟩))) a x Q := by
  rintro r o rfl
  exact .bind (.done rfl (.bind (.readScalarAny plain restarts flat addr o rfl low held
    ⟨rfl, _, rfl, k⟩)))

end X86.User.WpEnv
