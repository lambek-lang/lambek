import LambekSpec.PackSemantics

namespace LambekSpec.PackSemanticsTests

private def program : Prog := ⟨[], [], [], [], [], [], 0, false, false, false, none, .w64⟩
private def byte {P : Type} : ElemTy P := .bits (.int .u8)
private def start : PosExpr := .var 0
private def stop (n : Nat) : PosExpr := .offset 0 n

-- The second relocation points forward to an interior byte of the next static.
private def image : Prog := { program with statics := [
  ⟨5, 8, .bits (.int .u64), List.replicate 16 0, [.fnPtr 0 42, .staticPtr 8 6 1]⟩,
  ⟨6, 8, byte, [7,8], []⟩] }

private def loaded := RawHeap.initStaticHeap image [(42, 0x1122334455667788)] 4096

theorem relocated :
    (loaded >>= fun h => h.readBytes 0 0 16) =
      some [0x88,0x77,0x66,0x55,0x44,0x33,0x22,0x11, 0x11,0x10,0,0,0,0,0,0] := rfl

private def badImage (rs : List StaticReloc) : Prog :=
  { program with statics := [⟨1,8,byte,List.replicate 16 0,rs⟩] }

theorem invalidRelocations :
    RawHeap.initStaticHeap (badImage [.staticPtr 0 1 16]) = none ∧
    RawHeap.initStaticHeap (badImage [.staticPtr 9 1 0]) = none ∧
    RawHeap.initStaticHeap (badImage [.staticPtr 0 1 0,.staticPtr 7 1 1]) = none :=
  ⟨rfl,rfl,rfl⟩

theorem missingFunction : RawHeap.initStaticHeap image = none := rfl

theorem readOnly :
    (loaded >>= fun h => h.writeBytes 1 0 [0]) = none ∧
    (loaded >>= fun h => h.freeBlock 0) = none := ⟨rfl,rfl⟩

theorem initialState : ∃ h, loaded = some h ∧ StateWf image h [] 0 0 {} .empty [] [] .empty :=
  ⟨_, rfl, StateWf.initStatics (p := image) (code := [(42,0x1122334455667788)]) (start := 4096) rfl⟩

private def memory : RawHeap := {
  blocks := [
    ⟨0, 4096, 24, 8, (encodeBytesNat 8 0 ++ encodeBytesNat 8 8192 ++
      encodeBytesNat 8 12288).map some, false, false, true⟩,
    ⟨1, 8192, 1, 1, [some 37], true, false, true⟩,
    ⟨2, 12288, 1, 1, [some 44], false, false, true⟩]
  nextLoc := 3
  staticLocs := [(0,1)] }

theorem partialWrite :
    (memory.writeBytes 0 7 [4,5] >>= fun h => h.readBytes 0 6 4) = some [0,4,5,32] := rfl

theorem freed :
    (memory.freeBlock 2 >>= fun h => h.readBytes 2 0 1) = none := rfl

theorem freshBytes :
    (({} : RawHeap).allocBlock .w64 64 8 8 >>= fun x => x.2.readBytes x.1 0 1) = none := rfl

private def atCell (loc : Nat) : Inst :=
  ({ pos := SortedMap.empty.insert 0 0 } : Inst).setNom .cell 0 loc

private def emptyArm : PackArm := { valTypes := [] }
private def ptrArm : PackArm := {
  existsQuant := { pos := [0] }
  valTypes := [.ptr byte (.pool .static) start (stop 1)]
  zeroValWits := [.isOne 1 start (stop 1)] }
private def optionDecl : PackDecl := {
  disc := .nicheNull 0, slotCount := 1, arms := [emptyArm, ptrArm] }
private def boxArm : PackArm := {
  existsQuant := { cells := [0], pos := [0] }
  valTypes := [.ptr byte (.cell 0) start (stop 1)]
  hiddenCaps := [.base 0 start (stop 1), .mem byte 0 start (stop 1) (.read (.share .one))] }
private def boxDecl : PackDecl := { disc := .unit, slotCount := 1, arms := [boxArm] }
private def nzArm : PackArm := { valTypes := [.nz] }
private def nzDecl : PackDecl := {
  disc := .nicheZero 0, slotCount := 1, arms := [emptyArm, nzArm] }
private def prog : Prog := { program with packs := [(0,optionDecl), (1,boxDecl), (2,nzDecl)] }

private def absent : PackEntry := ⟨0,[],0,[.word 0],{},.empty⟩
private def present : PackEntry := ⟨0,[],1,[.ptr 1 0],atCell 1,.empty⟩
private def inside := (PCM.op (WorldPerm.basePerm 2)
  (slotRange 2 0 1 (.share .one))).getD WorldPerm.empty
private def box : PackEntry := ⟨1,[],0,[.ptr 2 0],atCell 2,inside⟩
private def log : PackLog := [absent,present,box]

theorem grows : PackLogExt [absent] log :=
  packLogExt_trans (packLogExt_append [absent] [present]) (packLogExt_append [absent,present] [box])

theorem stableIndex : listGet log 0 = some absent :=
  grows.lookup rfl

private theorem absentSat {l : PackLog} : EntrySat prog memory l absent optionDecl emptyArm :=
  ⟨⟨rfl,rfl,rfl,rfl,Or.inl ⟨rfl,rfl⟩,fun _ => rfl⟩,
   [],listPrefix_nil _,.pad .nil,fun _ h => nomatch h⟩

private theorem presentSat {l : PackLog} : EntrySat prog memory l present optionDecl ptrArm := by
  refine ⟨⟨rfl,rfl,rfl,rfl,Or.inr ⟨rfl,1,0,rfl⟩,fun _ => rfl⟩,
    [],listPrefix_nil _,.cons ?_ .nil,?_⟩
  · exact ⟨_,1,1,1,rfl,rfl,rfl,rfl,by decide,by decide,rfl,rfl,rfl,by decide,rfl⟩
  · intro t ht
    cases ht with
    | head => exact ⟨0,rfl,rfl,by decide,by decide⟩
    | tail _ h => cases h

private theorem one {l : PackLog} {off : Nat} {u w}
    (elem : ElemSat prog memory l 0 0 0 off u w) (stride : u.byteSize? .w64 prog.schema = some 8) :
    ElemRangeSat prog memory l 0 0 ⟨0,off,off+8⟩ u w :=
  .cons stride (by decide) elem .nil (PCM.op_unit_right _)

private def opt : ElemTy PoolRef := .pack 0 [] [.optPtr]

theorem noneImm :
    CapDenote prog memory [absent] 0 0 (atCell 0) (.mem opt 0 start (stop 8) (.read .imm))
      (slotRange 0 0 8 .imm) := by
  refine .copy (r := ⟨0,0,8⟩) (u := .pack 0 [] [.optPtr]) ?_ rfl rfl ?_
  · exact ⟨rfl,rfl,⟨_,rfl,fun _ => rfl,by decide,by decide⟩,8,8,rfl,⟨_,rfl,by decide,rfl⟩,rfl,by decide,rfl⟩
  · exact one (.pack (k := 0) rfl absentSat rfl rfl rfl rfl .nil) rfl

theorem someHalf :
    CapDenote prog memory log 0 0 (atCell 0) (.mem opt 0 (stop 8) (stop 16) (.read (.share .half)))
      (slotRange 0 8 16 (.share .halfOne)) := by
  refine .copy (r := ⟨0,8,16⟩) (u := .pack 0 [] [.optPtr]) ?_ rfl rfl ?_
  · exact ⟨rfl,rfl,⟨_,rfl,fun _ => rfl,by decide,by decide⟩,8,8,rfl,⟨_,rfl,by decide,rfl⟩,rfl,by decide,rfl⟩
  · exact one (.pack (k := 1) rfl presentSat rfl rfl rfl rfl .nil) rfl

theorem noneAfterAppend :
    CapDenote prog memory log 0 0 (atCell 0) (.mem opt 0 start (stop 8) (.read .imm))
      (slotRange 0 0 8 .imm) :=
  noneImm.mono_log grows

private theorem boxSat {l : PackLog} : EntrySat prog memory l box boxDecl boxArm := by
  refine ⟨⟨rfl,rfl,rfl,rfl,rfl,by intro bad; cases bad⟩,
    [],listPrefix_nil _,.cons ?_ .nil,fun _ h => nomatch h⟩
  exact ⟨_,1,1,1,rfl,rfl,rfl,rfl,by decide,by decide,rfl,rfl,rfl,by decide,rfl⟩

private theorem contents {l : PackLog} : CapListDenote prog memory l 0 0 box.armInst (box.caps boxArm) inside := by
  refine .cons (x := WorldPerm.basePerm 2) (y := slotRange 2 0 1 (.share .one))
    (.flat rfl ?_) (.cons ?_ .nil (PCM.op_unit_right _)) rfl
  · exact ⟨⟨2,0,1⟩,_,rfl,rfl,rfl,rfl,rfl,by decide,rfl,rfl⟩
  · refine .copy (r := ⟨2,0,1⟩) (u := byte) ?_ rfl rfl ?_
    · exact ⟨rfl,rfl,⟨_,rfl,fun _ => rfl,by decide,by decide⟩,1,1,rfl,⟨_,rfl,by decide,rfl⟩,rfl,by decide,rfl⟩
    · exact .cons (s := 1) rfl (by decide) (.bits rfl) .nil (PCM.op_unit_right _)

theorem history : PackLogWf prog log := by
  have a : PackLogWf prog [absent] :=
    .append (tid := 0) (frameId := 0) .nil absentSat .nil
  have b : PackLogWf prog [absent,present] :=
    .append (tid := 0) (frameId := 0) a presentSat .nil
  exact .append b boxSat contents

theorem hiddenAfterAppend :
    CapListDenote prog memory log 0 0 box.armInst (box.caps boxArm) inside :=
  (contents (l := [absent])).mono_log grows

theorem registerUnderFrame :
    StepWorld inside [] inside log :=
  (StepWorld.refl inside []).trans ⟨PCM.fpu_refl _, listPrefix_nil _⟩

theorem registered :
    CapDenote prog memory log 0 0 ((atCell 0).setNom .pack 7 2) (.packCap 1 [] 7) inside :=
  .packCap ⟨2,rfl,rfl,rfl,rfl⟩ boxSat rfl contents

private def boxTy : ElemTy PoolRef := .pack 1 [] [.ptr]
private def full := (PCM.op (slotRange 0 16 24 (.share .one)) inside).getD WorldPerm.empty

theorem boxOwned :
    CapDenote prog memory log 0 0 (atCell 0)
      (.mem boxTy 0 (stop 16) (stop 24) (.read (.share .one))) full := by
  refine .own (r := ⟨0,16,24⟩) (u := .pack 1 [] [.ptr]) (inner := inside) ?_ rfl ?_ rfl
  · exact ⟨rfl,rfl,⟨_,rfl,fun _ => rfl,by decide,by decide⟩,8,8,rfl,⟨_,rfl,by decide,rfl⟩,rfl,by decide,rfl⟩
  · exact one (.pack (k := 2) rfl boxSat trivial rfl rfl rfl contents) rfl

theorem hiddenOwnership :
    full.lookup (.baseOwn 2) = .share .one ∧ full.lookup (.slot 2 0) = .share .one := ⟨rfl,rfl⟩

theorem poolRoSplit :
    let i := ({} : Inst).setNom .pool 1 1
    ∃ left right,
      CapDenote prog memory log 0 0 i (.poolCap (.var 1) (.share .half) (.ro true)) left ∧
      CapDenote prog memory log 0 0 i (.poolCap (.var 1) (.share .half) (.ro true)) right ∧
      PCM.op left right = some (.poolCapPerm 1 (.share .one)) :=
  poolCap_share_split (s := .one) (d := .one) (x := .halfOne) (y := .halfOne)
    (.flat rfl (fun h => by cases h)) rfl rfl rfl rfl

theorem ltPosWitness :
    ValSat prog memory log (atCell 0) (.ltPos start (stop 8)) .zeroSlot :=
  ⟨0, 8, rfl, rfl, by decide⟩

private def zero : PackEntry := ⟨2,[],0,[.word 0],{},.empty⟩
private def nonzero : PackEntry := ⟨2,[],1,[.word 8192],{},.empty⟩

theorem zeroNiche :
    ElemSat prog memory [zero] 0 0 0 0 (.pack 2 [] [.word false]) .empty := by
  have entry : EntrySat prog memory [zero] zero nzDecl emptyArm :=
    ⟨⟨rfl,rfl,rfl,rfl,Or.inl ⟨rfl,rfl⟩,fun _ => rfl⟩,
      [],listPrefix_nil _,.pad .nil,fun _ h => nomatch h⟩
  exact .pack (k := 0) rfl entry rfl rfl rfl rfl .nil

theorem activeNiche :
    ElemSat prog memory [nonzero] 0 0 0 8 (.pack 2 [] [.word false]) .empty := by
  have entry : EntrySat prog memory [nonzero] nonzero nzDecl nzArm :=
    ⟨⟨rfl,rfl,rfl,rfl,Or.inr ⟨rfl,8192,rfl,by decide⟩,fun _ => rfl⟩,
      [],listPrefix_nil _,.cons ⟨by decide,by decide⟩ .nil,fun _ h => nomatch h⟩
  exact .pack (k := 0) rfl entry rfl rfl rfl rfl .nil

theorem badPadding :
    memory.slotWord .w64 .ptr (.word 0) = none ∧ memory.slotWord .w64 (.word true) (.word 0) = none ∧
    memory.slotWord .w64 .optPtr (.word 1) = none ∧ memory.ptrWord .w64 1 1 = none := ⟨rfl,rfl,rfl,rfl⟩

theorem distinctPools :
    let i := (({} : Inst).setNom .pool 1 1).setNom .pool 2 0
    denoteFlatCap .w64 i 0 0 (.poolCap .static .imm (.ro true)) = some (.poolCapPerm 0 .imm) ∧
    denoteFlatCap .w64 i 0 0 (.poolCap (.var 1) .imm (.ro true)) = some (.poolCapPerm 1 .imm) ∧
    denoteFlatCap .w64 i 0 0 (.poolCap (.var 2) .imm (.ro true)) = some (.poolCapPerm 0 .imm) :=
  ⟨rfl,rfl,rfl⟩

theorem activation :
    denoteFlatCap .w64 {} 4 7 (.stackTop 0 1) = some (.stackTopPerm 4 7) ∧
    PCM.Compat (WorldPerm.stackTopPerm 4 7) (WorldPerm.stackTopPerm 4 8) ∧
    denoteFlatCap .w64 (atCell 2) 4 8 (.stackFrame 0 start (stop 1) 0 8 8 0 1) =
      some (.stackFramePerm 2) :=
  ⟨rfl, stackTop_disjoint_frame (by decide), rfl⟩

theorem atomicObject :
    CapDenote prog memory log 0 0 (atCell 0)
      (.atomic (.scalar .u32) 0 (stop 4) (stop 8) .half)
      (slotRange 0 4 8 (.atomic .halfOne (4,4))) :=
  .flat rfl ⟨⟨0,4,8⟩,_,rfl,⟨_,rfl,fun _ => rfl,by decide,by decide⟩,⟨_,rfl,by decide,rfl⟩,rfl⟩

theorem atomicMismatch :
    PCM.op (slotRange 0 4 8 (.atomic .halfOne (4,4)))
      (slotRange 0 0 8 (.atomic .halfOne (0,8))) = none ∧
    denoteFlatCap .w64 (atCell 0) 0 0 (.atomic (.scalar .u32) 0 start (stop 8) .half) = none :=
  ⟨rfl,rfl⟩

end LambekSpec.PackSemanticsTests
