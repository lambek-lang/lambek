import LambekSpec.PCM

/-! Computational checks and applications of the LambekIR separation laws. -/

namespace LambekSpec.PCMTests

private def half := PosDyadic.halfOne
private def quarter := half.half
private def threeQuarters : PosDyadic := ⟨3, 2, rfl, by decide⟩
private def tiny : PosDyadic := ⟨1, 100, rfl, two_pow_pos 100⟩

theorem rejoin :
    (half.add? quarter >>= fun d => d.add? quarter) = some .one := rfl

theorem rejoinOutOfOrder :
    (quarter.add? half >>= fun d => quarter.add? d) = some .one := rfl

theorem subtract : threeQuarters.sub? quarter = some half := rfl

theorem rejectNonpositive :
    quarter.sub? half = none ∧ half.sub? half = none := ⟨rfl, rfl⟩

theorem rejectOverflow : threeQuarters.add? half = none := rfl

theorem tinyRejoin : tiny.half.add? tiny.half = some tiny := rfl

theorem tinyOverflow : PosDyadic.one.add? tiny = none := rfl

theorem cancelQuarter {d : PosDyadic} (h : d.add? quarter = some threeQuarters) :
    d = half :=
  PosDyadic.add?_cancel h rfl

private def x := ShareExpr.varExpr 2
private def y := ShareExpr.varExpr 7

theorem symbolicMerge :
    ((y.add? x).map ShareExpr.terms) =
      some [(2, PosDyadicCoeff.one), (7, PosDyadicCoeff.one)] := rfl

theorem symbolicSplit : (x.scale half).add? (x.scale half) = some x := rfl

theorem symbolicSubstitution :
    ((y.add? x) >>= fun e => (e.scale half).subst (fun _ => x)) = some x := rfl

theorem symbolicEval :
    ((x.add? y) >>= fun e => (e.scale half).eval (fun _ => half)) = some half := rfl

theorem symbolicOverflow :
    ((x.add? x) >>= fun e => e.subst (fun _ => .one)) = none := rfl

theorem immIdempotent : PCM.op Perm.imm .imm = some .imm := rfl

theorem immNoncancellative :
    ∃ a b : Perm, a ≠ b ∧ PCM.op a .imm = some .imm ∧ PCM.op b .imm = some .imm :=
  ⟨.empty, .imm, by decide, rfl, rfl⟩

theorem immDisjoint (d : PosDyadic) :
    PCM.op Perm.imm (.share d) = none ∧ PCM.op Perm.imm (.atomic d) = none :=
  ⟨rfl, rfl⟩

theorem fullShareExclusive : PCM.Exclusive (Perm.share .one) :=
  Perm.exclusive_share_one

theorem changeMode (k : Nat × Nat) :
    PCM.FPU (Perm.share .one) (.atomic .one k) ∧ PCM.FPU (Perm.atomic .one k) (.share .one) :=
  ⟨Perm.fpu_share_one_to_atomic_one, Perm.fpu_atomic_one_to_share_one⟩

theorem atomicVsOrdinary (d : PosDyadic) (k : Nat × Nat) :
    ObservablePerm (.atomic d k) ∧ ¬ ProtectedPerm (.atomic d k) ∧
    ProtectedPerm (.share d) ∧ PCM.op (Perm.atomic d k) (.share d) = none :=
  ⟨observable_atomic d, not_protected_atomic d, rfl, rfl⟩

theorem atomicRejoin :
    PCM.op (Perm.atomic half) (.atomic half) = some (.atomic .one) := rfl

theorem atomicSameObject :
    PCM.op (Perm.atomic half (0, 8)) (.atomic half (0, 8)) = some (.atomic .one (0, 8)) := rfl

theorem atomicMixedWidth :
    PCM.op (Perm.atomic half (0, 8)) (.atomic half (0, 16)) = none := rfl

theorem atomicMismatchedOffset :
    PCM.op (Perm.atomic half (0, 8)) (.atomic half (4, 8)) = none := rfl

theorem atomicCancel {p : Perm} (h : PCM.op p (.atomic half) = some (.atomic .one)) :
    p = .atomic half :=
  Perm.atomic_cancel h atomicRejoin

/-! All constructor pairs are compared with equal numeric payloads. -/

private def keys : List Key :=
  [.slot 0 0, .baseOwn 0, .poolCap 0, .poolDead 0, .reclaim 0 0 0, .brand 0,
   .effect .io, .feat .cx16, .opaqueCap 0 0, .stackTop 0 0, .stackFrame 0, .threadHandle 0]

theorem strictOrder : keys.Pairwise LinOrd.lt := by decide

theorem disjointConstructors : keys.Nodup := by decide

theorem effectIndices :
    [EffectKind.io, .exit, .mmio, .tau, .sync].map (fun e => (Key.effect e).toTuple.2.1) =
      [0, 1, 2, 3, 4] := rfl

theorem featureIndices :
    [IsaFeat.cx16, .avx2, .fma3, .avx512, .neon].map (fun f => (Key.feat f).toTuple.2.1) =
      [0, 1, 2, 3, 4] := rfl

theorem differentFrames (t a b : Nat) (h : a ≠ b) : Key.stackTop t a ≠ .stackTop t b :=
  Key.stackTop_disjoint (fun e => h (congrArg Prod.snd e))

theorem differentThreads (t u f : Nat) (h : t ≠ u) : Key.stackTop t f ≠ .stackTop u f :=
  Key.stackTop_disjoint (fun e => h (congrArg Prod.fst e))

theorem distinctEffects (t : Nat) : Key.effect .io t ≠ .effect .exit t :=
  Key.effect_disjoint (fun e => nomatch congrArg Prod.fst e)

theorem distinctSync (t u : Nat) (h : t ≠ u) : Key.effect .sync t ≠ .effect .sync u :=
  Key.effect_disjoint (fun e => h (congrArg Prod.snd e))

theorem distinctFeatures : Key.feat .avx2 ≠ .feat .fma3 :=
  Key.feat_disjoint (by decide)

theorem withinKindOrder :
    LinOrd.lt (Key.stackTop 1 4) (.stackTop 1 5) ∧
    LinOrd.lt (Key.stackTop 1 5) (.stackTop 2 0) ∧
    LinOrd.lt (Key.effect .io 5) (.effect .exit 0) ∧
    LinOrd.lt (Key.effect .sync 4) (.effect .sync 5) ∧
    LinOrd.lt (Key.feat .avx512) (.feat .neon) := by decide

open WorldPerm

theorem stackActivation :
    PCM.Compat (stackTopPerm 1 2) (stackTopPerm 1 3) ∧
    PCM.Compat (stackTopPerm 1 2) (stackTopPerm 2 2) ∧
    PCM.op (stackTopPerm 1 2) (stackTopPerm 1 2) = none :=
  ⟨rfl, rfl, rfl⟩

theorem effectsAndFeatures :
    PCM.Compat (effectPerm .sync 0) (effectPerm .sync 1) ∧
    PCM.op (effectPerm .io) (effectPerm .io 0) = none ∧
    PCM.Compat (featPerm .cx16) (featPerm .neon) ∧
    PCM.op (featPerm .cx16) (featPerm .cx16) = some (featPerm .cx16) :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem splitRange (ℓ lo mid hi : Nat) (p : Perm) (hl : lo ≤ mid) (hr : mid ≤ hi) :
    PCM.op (slotRange ℓ lo mid p) (slotRange ℓ mid hi p) = some (slotRange ℓ lo hi p) :=
  SortedFinMap.range_split (Key.slot ℓ) (Key.slot_strictMono ℓ) hl hr p

theorem joinShares (ℓ lo hi : Nat) (d : PosDyadic) :
    PCM.op (slotRange ℓ lo hi (.share d.half)) (slotRange ℓ lo hi (.share d.half)) =
      some (slotRange ℓ lo hi (.share d)) :=
  SortedFinMap.range_op (Key.slot ℓ) (Key.slot_strictMono ℓ) lo hi (Perm.share_split_op d)

theorem rangeUpdate (ℓ lo hi : Nat) :
    PCM.FPU (slotRange ℓ lo hi (.share .one)) (slotRange ℓ lo hi (.atomic .one (lo, hi - lo))) :=
  SortedFinMap.range_fpu (Key.slot ℓ) (Key.slot_strictMono ℓ) lo hi Perm.fpu_share_one_to_atomic_one

theorem rangeBoundary :
    (slotRange 1 3 6 .uninit).lookup (.slot 1 3) = .uninit ∧
    (slotRange 1 3 6 .uninit).lookup (.slot 1 6) = .empty ∧
    PCM.op (reclaimRange 0 1 4 6) (reclaimRange 0 1 3 4) = some (reclaimRange 0 1 3 6) :=
  ⟨rfl, rfl, rfl⟩

theorem preservesZero :
    ((SortedMap.empty : SortedMap Key Nat).insert (.baseOwn 0) 0).find? (.baseOwn 0) = some 0 :=
  rfl

end LambekSpec.PCMTests
