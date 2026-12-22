import LambekX86Proof.ValMachCompareType
import LambekX86Proof.ValMachMatchType
import LambekX86Proof.ValMachAlignType
import LambekX86Proof.ValMachFreeType
import LambekX86Proof.ValMachAllocType
import LambekX86Proof.ValMachTagType
import LambekX86Proof.ValMachAdjType
import LambekX86Proof.ValMachIdxTypes
import LambekX86Proof.ValMachPartition
import LambekX86Proof.ValMachAccessType
import LambekX86Proof.ValMachFrontier
import LambekX86Proof.ValMachPushType

/-! Source constructors with a local replay rule. The verifier allocates
SSA names monotonically over this syntax, including the sibling arms. -/
namespace LambekX86Proof.ValMach
open LambekSpec LambekBackend

theorem staticSegment {env : Verify.Env} {x y : Verify.Ctx} {ptr len lo hi id}
    (ok : Verify.memory env x (.staticPtr ptr len lo hi id) = some y) :
    Segment x y [ptr,len] := by
  rw [Verify.memory] at ok
  obtain ⟨_,_,ok⟩ := option_bind_some ok
  obtain ⟨_,fresh,ok⟩ := option_bind_some ok
  obtain ⟨_,_,ok⟩ := option_bind_some ok
  exact (Segment.bind ok).before (.fresh fresh)

inductive DataOp : MemOp → Prop
  | load {p o c ts f ds pk} : DataOp (.load p o c ts f ds pk)
  | take {p o c j ts f ds pk} : DataOp (.take p o c j ts f ds pk)
  | store {p o c ts f vs} : DataOp (.store p o c ts f vs)
  | put {p o c j ts f vs tok} : DataOp (.put p o c j ts f vs tok)

inductive ScalarTree : Expr → Prop where
  | call {k xs cs ds es σ q e} : ScalarTree e → ScalarTree (.call k xs cs ds es σ q e)
  | tail {k xs cs σ w} : ScalarTree (.tailCall k xs cs σ w)
  | jump {j xs cs w} : ScalarTree (.jmp j xs cs w)
  | join {j ps cs q b e} : ScalarTree b → ScalarTree e → ScalarTree (.jp j ps cs q b e)
  | cont {xs cs w} : ScalarTree (.contLoop xs cs w)
  | loop {xs cs w ps ks q e} : ScalarTree e → ScalarTree (.loop xs cs w ps ks q e)
  | exit {j cap} : ScalarTree (.exit j cap)
  | trap {cap} : ScalarTree (.trap cap)
  | ret {xs cs ws} : ScalarTree (.ret xs cs ws)
  | ghost {op e} : ScalarTree e → ScalarTree (.step (.ghost op) e)
  | mmioRead {e d w r c} : ScalarTree e → ScalarTree (.step (.effect (.mmioLoad d w r c)) e)
  | mmioWrite {e w r v c} : ScalarTree e → ScalarTree (.step (.effect (.mmioStore w r v c)) e)
  | output {e j cap} : ScalarTree e → ScalarTree (.step (.effect (.ioEmit j cap)) e)
  | push {e n a c l h s len ptr al i j frame mem} :
      ScalarTree e → ScalarTree (.step (.mem (.pushStack n a c l h s len ptr al i j frame mem)) e)
  | free {e j base mem} : ScalarTree e → ScalarTree (.step (.mem (.freeCell j base mem)) e)
  | pop {e j i f m d} : ScalarTree e → ScalarTree (.step (.mem (.popStack j i f m d)) e)
  | openPack {e k ps pv q xs tok ds zs cs} :
      ScalarTree e → ScalarTree (.step (.mem (.openPack k ps pv q xs tok ds zs cs)) e)
  | make {e k ps i pv w tag ds tok xs zs cs} :
      ScalarTree e → ScalarTree (.step (.mem (.mkPack k ps i pv w tag ds tok xs zs cs)) e)
  | cut {e j b m i n} : ScalarTree e → ScalarTree (.step (.mem (.splitCut j b m i n)) e)
  | part {e n lo hi stride ptr k} : ScalarTree e →
      ScalarTree (.step (.mem (.ptrSplit lo hi stride ptr n k)) e)
  | index {e a b d m k i n} : ScalarTree e →
      ScalarTree (.step (.mem (.splitIdxPos a b d m k i n)) e)
  | field {e d u k i j ptr one} : ScalarTree e → ScalarTree (.step (.mem (.ptrField d u k i j ptr one)) e)
  | staticPtr {e ptr len lo hi id} : ScalarTree e → ScalarTree (.step (.mem (.staticPtr ptr len lo hi id)) e)
  | tag {e t a p o c j} : ScalarTree e → ScalarTree (.step (.mem (.putTag t a p o c j)) e)
  | data {e op} : DataOp op → ScalarTree e → ScalarTree (.step (.mem op) e)
  | single {e op d} : Single op d → ScalarTree e → ScalarTree (.step (.mem op) e)
  | openArms {pid ps pv tag xs tok ss es} :
      (∀ e ∈ es, ScalarTree e) → ScalarTree (.branch (.brOpenPack pid ps pv tag xs tok ss) es)
  | measure {q j es} : Measure q j → (∀ e ∈ es, ScalarTree e) → ScalarTree (.branch q es)
  | step {e op args d} : ScalarTree e → ScalarTree (.step (.pure op args d) e)
  | refine {q j d es} : Refine q j d → (∀ e ∈ es, ScalarTree e) → ScalarTree (.branch q es)
  | cell {n a m c l h len ptr al mem base es} : (∀ e ∈ es, ScalarTree e) →
      ScalarTree (.branch (.brAllocCell n a m c l h len ptr al mem base) es)
  | feature {feat d es} : (∀ e ∈ es, ScalarTree e) → ScalarTree (.branch (.brHasFeat feat d) es)
  | aligned {j a d es} : (∀ e ∈ es, ScalarTree e) → ScalarTree (.branch (.brAligned j a d) es)
  | pod {t j n d dl es} : (∀ e ∈ es, ScalarTree e) → ScalarTree (.branch (.brPoolCastPod t j n d dl) es)
  | discr {tid ptr one cap ss es} : (∀ e ∈ es, ScalarTree e) →
      ScalarTree (.branch (.brMatch tid ptr one cap ss) es)
  | compare {i j n a b pre one post rem es} : (∀ e ∈ es, ScalarTree e) →
      ScalarTree (.branch (.brLtIdx i j n a b pre one post rem) es)
  | adj {a n b d es} : (∀ e ∈ es, ScalarTree e) → ScalarTree (.branch (.brAdj a n b d) es)
  | switch {j n es} : (∀ e ∈ es, ScalarTree e) → ScalarTree (.branch (.brSwitch j n) es)

open LambekSpec.Verify
variable {env : Env} {f : Func} {x y : Ctx} {e : Expr} {es : List Expr} {arms : List Arm}

theorem ScalarTree.grows (shape : ScalarTree e) : Grows env f e := by
  induction shape with
  | call _ ih =>
    intro x y ok
    rw [verifyExpr] at ok
    obtain ⟨_,act,body⟩ := option_bind_some ok
    obtain ⟨_,_,_,_,_,_,_,_,_,left,right,fold,_⟩ := callerPorts act
    have le := (portBounds fold).1
    rw [left,right] at le
    exact Nat.le_trans le (ih body)
  | tail =>
    intro x y ok
    rw [verifyExpr,Verify.tail] at ok
    case x_2 => rintro id rfl; cases ok
    obtain ⟨⟨_,_⟩,_,ok⟩ := option_bind_some ok
    iterate 2 obtain ⟨_,_,ok⟩ := option_bind_some ok
    obtain ⟨_,inputs,ok⟩ := option_bind_some ok
    iterate 2 obtain ⟨_,_,inputs⟩ := option_bind_some inputs
    have same := (SoundnessControl.Transfer.splitEdit inputs).1
    iterate 8 obtain ⟨_,_,ok⟩ := option_bind_some ok
    cases ok
    exact Nat.le_of_eq (congrArg Array.size same.symm)
  | join _ _ body cont =>
    intro x y ok
    rw [verifyExpr] at ok
    obtain ⟨_,_,ok⟩ := option_bind_some ok
    obtain ⟨_,bind,ok⟩ := option_bind_some ok
    obtain ⟨_,run,ok⟩ := option_bind_some ok
    have le := cont ok
    rw [unwindSize] at le
    exact Nat.le_trans (bindLoop bind).1 (Nat.le_trans (body run) le)
  | jump | cont =>
    intro x y ok
    rw [verifyExpr] at ok
    obtain ⟨_,_,ok⟩ := option_bind_some ok
    rw [(completeSize ok).1]
    exact Nat.le_refl _
  | loop _ ih =>
    intro x y ok
    rw [verifyExpr] at ok
    obtain ⟨_,act,ok⟩ := option_bind_some ok
    obtain ⟨_,bind,body⟩ := option_bind_some ok
    rw [← (completeSize act).1]
    exact Nat.le_trans (bindLoop bind).1 (ih body)
  | exit | trap =>
    intro x y ok
    rw [verifyExpr] at ok
    obtain ⟨_,_,ok⟩ := option_bind_some ok
    rw [Ctx.take_preserves_vs (Ctx.useC_iff.mp ok)]
    exact Nat.le_refl _
  | ret =>
    intro x y ok
    rw [verifyExpr] at ok
    obtain ⟨_,act,ok⟩ := option_bind_some ok
    obtain ⟨_,_,ok⟩ := option_bind_some ok
    cases ok
    iterate 3 obtain ⟨_,_,act⟩ := option_bind_some act
    have same {a b : Ctx} {ps : CapPorts}
        (fold : ps.foldlM (fun t i => t.useC i.1 i.2) a = some b) : b.vs = a.vs := by
      induction ps generalizing a with
      | nil => cases fold; rfl
      | cons i ps ih =>
        rw [List.foldlM_cons] at fold
        obtain ⟨_,use,fold⟩ := option_bind_some fold
        exact (ih fold).trans (Ctx.take_preserves_vs (Ctx.useC_iff.mp use))
    rw [same act]
    exact Nat.le_refl _
  | ghost _ ih =>
    intro x y ok
    rw [verifyExpr] at ok
    obtain ⟨_,act,body⟩ := option_bind_some ok
    rw [Verify.step] at act
    exact Nat.le_trans (ghostOK act).grows.1 (ih body)
  | mmioRead _ ih =>
    intro x y ok
    rw [verifyExpr] at ok
    obtain ⟨_,act,ok⟩ := option_bind_some ok
    rw [Verify.step,effects] at act
    obtain ⟨_,_,act⟩ := option_bind_some act
    exact Nat.le_trans (Defines.bind act).grow (ih ok)
  | mmioWrite _ ih | output _ ih =>
    intro x y ok
    rw [verifyExpr] at ok
    obtain ⟨_,act,ok⟩ := option_bind_some ok
    rw [Verify.step,effects] at act
    obtain ⟨_,_,act⟩ := option_bind_some act
    cases act
    exact ih ok
  | push _ ih =>
    intro x y ok
    rw [verifyExpr] at ok
    obtain ⟨_,act,body⟩ := option_bind_some ok
    rw [Verify.step] at act
    exact Nat.le_trans (pushTypes act).1.grow (ih body)
  | free _ ih =>
    intro x y ok
    rw [verifyExpr] at ok
    obtain ⟨_,act,body⟩ := option_bind_some ok
    rw [Verify.step] at act
    have le := ih body
    rw [(freeFrame act).vs] at le
    exact le
  | pop _ ih =>
    intro x y ok
    rw [verifyExpr] at ok
    obtain ⟨_,act,body⟩ := option_bind_some ok
    rw [Verify.step] at act
    have le := ih body
    rw [(popFrame act).vs] at le
    exact le
  | openPack _ ih =>
    intro x y ok
    rw [verifyExpr] at ok
    obtain ⟨_,act,body⟩ := option_bind_some ok
    rw [Verify.step] at act
    obtain ⟨_,_,_,_,_,slots,proofs,_⟩ := openTypes act
    exact Nat.le_trans slots.grow (Nat.le_trans proofs.grow (ih body))
  | make _ ih =>
    intro x y ok
    rw [verifyExpr] at ok
    obtain ⟨_,act,body⟩ := option_bind_some ok
    rw [Verify.step] at act
    obtain ⟨_,_,_,_,_,_,_,_,_,_,tags,slots⟩ := packTypes act
    exact Nat.le_trans tags.grow (Nat.le_trans slots.grow (ih body))
  | cut _ ih =>
    intro x y ok
    rw [verifyExpr] at ok
    obtain ⟨_,act,body⟩ := option_bind_some ok
    rw [Verify.step] at act
    obtain ⟨_,_,_,_,_,_,head,last,_⟩ := splitTypes act
    exact Nat.le_trans head.grow (Nat.le_trans last.grow (ih body))
  | part _ ih =>
    intro x y ok
    rw [verifyExpr] at ok
    obtain ⟨_,act,body⟩ := option_bind_some ok
    rw [Verify.step] at act
    exact Nat.le_trans (partitionTypes act).1.grow (ih body)
  | index _ ih =>
    intro x y ok
    rw [verifyExpr] at ok
    obtain ⟨_,act,body⟩ := option_bind_some ok
    rw [Verify.step] at act
    obtain ⟨_,_,_,_,_,seg,_⟩ := idxTypes act
    exact Nat.le_trans seg.grow (ih body)
  | field _ ih =>
    intro x y ok
    rw [verifyExpr] at ok
    obtain ⟨_,act,body⟩ := option_bind_some ok
    rw [Verify.step] at act
    exact Nat.le_trans (fieldTypes act).1.grow (ih body)
  | staticPtr _ ih =>
    intro x y ok
    rw [verifyExpr] at ok
    obtain ⟨_,act,body⟩ := option_bind_some ok
    rw [Verify.step] at act
    exact Nat.le_trans (staticSegment act).grow (ih body)
  | tag _ ih =>
    intro x y ok
    rw [verifyExpr] at ok
    obtain ⟨_,act,body⟩ := option_bind_some ok
    rw [Verify.step] at act
    apply Nat.le_trans _ (ih body)
    rw [(tagType act).1.vs]
    exact Nat.le_refl _
  | data sh _ ih =>
    intro x y ok
    rw [verifyExpr] at ok
    obtain ⟨_,act,body⟩ := option_bind_some ok
    apply Nat.le_trans _ (ih body)
    cases sh <;> rw [Verify.step,memory] at act <;>
      (obtain ⟨⟨_,_,_,ctx⟩,acc,rest⟩ := option_bind_some act
       rw [← (addressFrame acc).1.vs])
    case load | take => exact (dataOutSegment rest).grow
    case store | put => rw [(dataInFrame rest).1.vs]; exact Nat.le_refl _
  | single sh _ ih =>
    intro x y ok
    rw [verifyExpr] at ok
    obtain ⟨_,act,body⟩ := option_bind_some ok
    rw [Verify.step] at act
    exact Nat.le_trans (sh.grows act) (ih body)
  | openArms _ ih =>
    intro x y ok
    rw [verifyExpr] at ok
    obtain ⟨⟨_,_⟩,nar,ok⟩ := option_bind_some ok
    obtain ⟨_,fold,arms⟩ := option_bind_some ok
    have le := Nat.le_trans (reserveSize fold) (armsSize arms ih).1
    rw [(openFrame nar).1.vs] at le
    exact le
  | measure sh _ ih =>
    intro x y ok
    rw [verifyExpr] at ok
    obtain ⟨⟨_,_⟩,nar,ok⟩ := option_bind_some ok
    obtain ⟨_,fold,arms⟩ := option_bind_some ok
    obtain ⟨rfl,_⟩ := sh.types nar
    exact Nat.le_trans (reserveSize fold) (armsSize arms ih).1
  | step _ ih =>
    intro x y ok
    rw [verifyExpr] at ok
    obtain ⟨_,act,ok⟩ := option_bind_some ok
    rw [Verify.step] at act
    obtain ⟨_,_,act⟩ := option_bind_some act
    have le := ih ok
    rw [Ctx.bindV_size act] at le
    exact Nat.le_of_succ_le le
  | refine sh _ ih =>
    intro x y ok
    obtain ⟨_,_,fresh,sz,arms,_⟩ := refineCheck sh ok
    have le := (armsSize arms ih).1
    rw [sz,fresh] at le
    exact Nat.le_of_succ_le le
  | cell _ ih =>
    intro x y ok
    rw [verifyExpr] at ok
    obtain ⟨⟨_,_⟩,nar,ok⟩ := option_bind_some ok
    obtain ⟨_,_,rfl,rfl⟩ := cellTypes nar
    obtain ⟨_,fold,arms⟩ := option_bind_some ok
    exact Nat.le_trans (reserveSize fold) (armsSize arms ih).1
  | feature _ ih =>
    intro x y ok
    rw [verifyExpr] at ok
    obtain ⟨_,nar,ok⟩ := option_bind_some ok
    cases nar
    obtain ⟨_,fold,arms⟩ := option_bind_some ok
    exact Nat.le_trans (reserveSize fold) (armsSize arms ih).1
  | adj _ ih =>
    intro x y ok
    rw [verifyExpr] at ok
    obtain ⟨⟨_,_⟩,nar,ok⟩ := option_bind_some ok
    obtain ⟨_,_,_,_,_,_,_,_,_,_,rfl,rfl⟩ := adjType nar
    obtain ⟨_,fold,arms⟩ := option_bind_some ok
    exact Nat.le_trans (reserveSize fold) (armsSize arms ih).1
  | compare _ ih =>
    intro x y ok
    rw [verifyExpr] at ok
    obtain ⟨⟨_,_⟩,nar,ok⟩ := option_bind_some ok
    obtain ⟨_,_,_,_,_,_,seg,_⟩ := compareType nar
    obtain ⟨_,fold,arms⟩ := option_bind_some ok
    exact Nat.le_trans seg.grow (Nat.le_trans (reserveSize fold) (armsSize arms ih).1)
  | discr _ ih =>
    intro x y ok
    rw [verifyExpr] at ok
    obtain ⟨⟨_,_⟩,nar,ok⟩ := option_bind_some ok
    have same := (matchType nar).1.vs
    obtain ⟨_,fold,arms⟩ := option_bind_some ok
    rw [← same]
    exact Nat.le_trans (reserveSize fold) (armsSize arms ih).1
  | aligned _ ih =>
    intro x y ok
    rw [verifyExpr] at ok
    obtain ⟨⟨_,_⟩,nar,ok⟩ := option_bind_some ok
    obtain ⟨_,_,rfl,rfl⟩ := alignType nar
    obtain ⟨_,fold,arms⟩ := option_bind_some ok
    exact Nat.le_trans (reserveSize fold) (armsSize arms ih).1
  | pod _ ih =>
    intro x y ok
    rw [verifyExpr] at ok
    obtain ⟨⟨_,_⟩,nar,ok⟩ := option_bind_some ok
    have eq := (podType nar).1
    rw [eq] at ok
    obtain ⟨_,fold,arms⟩ := option_bind_some ok
    exact Nat.le_trans (reserveSize fold) (armsSize arms ih).1
  | switch _ ih =>
    intro x y ok
    obtain ⟨_,_,le,arms,_⟩ := switchCheck ok
    exact Nat.le_trans le (armsSize arms ih).1

end LambekX86Proof.ValMach
