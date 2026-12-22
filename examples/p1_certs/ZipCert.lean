import LambekProof.MultiReplay
import LambekProof.VCGen

/-! Closed specialization of LambekZip.Checksum's adlerTail, function 0 in
the optimized extraction. For seven bytes the wide arm never fires. Fuse the
byte join with its continuation and rotate the remaining-count test to the
back edge (i + 1 < 7). The getByte bounds check stays inside the loop.
The harness supplies seven 'a' bytes, so neither the input nor a length
contract comes from the environment. -/
namespace ZipCert
open LambekSpec LambekProof Verify

def wordTy : V := .bits (.int .u64)
def sumTy : V := .bits (.int .u32)
def top : C := .stackTop 0 0
def base : C := .base 0 (.var 0) (.var 1)
def mem (a b : Nat) (init := true) : C :=
  .mem byte 0 (.var a) (.var b) (if init then full else .uninit)
def len (a b : Nat) : V := .len 1 (.var a) (.var b)
def ptr (a b : Nat) : V := .ptr byte (.cell 0) (.var a) (.var b)

def emptyResult := Expr.ret [3,4] [] {}
def finish (cap a b : Nat) : Expr :=
  .step (.ghost (.dropMem cap (cap+1))) <|
  .step (.mem (.freeCell 8 15 (cap+1))) (.ret [a,b] [] {})

def advance : Expr :=
  .step (.pure .toWord [29] 30) <|
  .step (.pure (.unop (.trunc .u32)) [30] 31) <|
  .step (.pure (.alu .add) [17,31] 32) <|
  .step (.pure (.alu .add) [18,32] 33) <|
  .step (.pure (.alu .add) [16,1] 34) <|
  .step (.pure (.alu .lt) [34,2] 35) <|
  .branch (.brSwitch 35 1) [finish 22 32 33,.contLoop [34,32,33] [22,15,16] {}]

def getByte : Expr :=
  .step (.mem (.splitIdxPos 20 21 22 4 5 19 7)) <|
  .step (.mem (.oneLen 23 21)) <|
  .step (.mem (.lenJoin 24 23 22)) <|
  .step (.mem (.ptrSplit 25 26 1 8 20 24)) <|
  .step (.mem (.ptrSplit 27 28 1 26 23 22)) <|
  .step (.ghost (.memSplit 14 17 18 20 24)) <|
  .step (.ghost (.memSplit 18 19 20 23 22)) <|
  .step (.mem (.load 27 21 19 [] none [29] none)) <|
  .step (.ghost (.joinMem 19 20 21)) <|
  .step (.ghost (.joinMem 17 21 22)) advance

def bounds := NarrowCond.brLt 16 7 19

def checksum : Expr :=
  .step (.ghost (.castPosCap 13 true 8 10)) <|
  .step (.ghost (.emptyMem true 10 11)) <|
  .step (.ghost (.joinMem 7 11 12)) <|
  .step (.ghost (.castPosCap 13 false 12 13)) <|
  .loop [0,3,4] [13,9,6] {} [(16,wordTy),(17,sumTy),(18,sumTy)]
    [(14,mem 0 1),(15,base),(16,top)] {} <|
  .branch bounds [getByte,
    .step (.ghost (.dropMem 14 24)) <| .step (.mem (.freeCell 8 15 24)) emptyResult]

def writeByte : Expr :=
  .step (.mem (.oneLen 36 14)) <|
  .step (.mem (.ptrSplit 37 38 1 8 11 12)) <|
  .step (.mem (.ptrSplit 39 40 1 38 36 15)) <|
  .step (.ghost (.memSplit 8 25 26 36 15)) <|
  .step (.mem (.put 39 14 25 27 [] none [5] none)) <|
  .step (.ghost (.joinMem 7 27 28)) <|
  .step (.mem (.lenJoin 41 11 36)) <|
  .contLoop [41,15] [6,28,26,9] {pos := [(2,.var 3)]}

def fill : Expr :=
  .step (.mem (.zeroLen 10 1 7 false)) <|
  .step (.ghost (.memSplit 1 3 4 10 7)) <|
  .step (.ghost (.emptyMem true 3 5)) <|
  .loop [10,7] [0,5,4,2] {pos := [(2,.var 0)]}
    [(11,len 0 2),(12,len 2 1)]
    [(6,top),(7,mem 0 2),(8,mem 2 1 false),(9,base)] {pos := [2]} <|
  .branch (.brUnconsLen 12 3 13 14 15) [checksum,writeByte]

def main : Func where
  id := 0
  paramVals := []
  paramCaps := []
  retVals := [sumTy,sumTy]
  retCaps := []
  numVals := 42
  numCaps := 29
  numPacks := 0
  body := .step (.pure (.const .u64 0) [] 0) <|
    .step (.pure (.const .u64 1) [] 1) <|
    .step (.pure (.const .u64 7) [] 2) <|
    .step (.pure (.const .u32 1) [] 3) <|
    .step (.pure (.const .u32 0) [] 4) <|
    .step (.pure (.const .u8 97) [] 5) <|
    .branch (.brNz 2 6) [
      .branch (.brAllocCell 6 1 1 0 0 1 7 8 9 1 2) [fill,emptyResult],emptyResult]

def zipHotProg : Prog :=
  {schema := [],packs := [],sigs := [],statics := [],externs := [],main := 0,
   funcs := [main],wordWidth := .w64}

def checkPath : BranchPath := List.replicate 18 0
def zipHotSites : List (Nat × List Nat × Nat) := [(0,checkPath,0)]
def plan : DeadArmPlan := [⟨0,checkPath,bounds,0⟩]

def env : Env := ⟨zipHotProg,.nil,.nil,.nil,.nil,Table.nil.put 0 main,.nil,.nil⟩
def slots : RawFuncTypes :=
  ⟨#[wordTy,wordTy,wordTy,sumTy,sumTy,.bits (.int .u8),.nz,len 0 1,ptr 0 1,
     .align 0 (.var 0) 1,len 0 0,len 0 2,len 2 1,.eqPos (.var 2) (.var 1),
     .isOne 1 (.var 2) (.var 3),len 3 1,wordTy,sumTy,sumTy,.idx 1 (.var 0) (.var 1),
     len 0 4,.isOne 1 (.var 4) (.var 5),len 5 1,len 4 5,len 4 1,
     ptr 0 4,ptr 4 1,ptr 4 5,ptr 5 1,.bits (.int .u8),wordTy,sumTy,sumTy,sumTy,
     wordTy,wordTy,len 2 3,ptr 0 2,ptr 2 1,ptr 2 3,ptr 3 1,len 0 3],
   #[top,mem 0 1 false,base,mem 0 0 false,mem 0 1 false,mem 0 0,top,mem 0 2,
     mem 2 1 false,base,mem 2 2 false,mem 2 2,mem 0 2,mem 0 1,mem 0 1,base,top,
     mem 0 4,mem 4 1,mem 4 5,mem 5 1,mem 4 1,mem 0 1,mem 0 1 false,mem 0 1 false,
     mem 2 3 false,mem 3 1 false,mem 2 3,mem 0 3]⟩

def types : RawProgTypes := Table.nil.put 0 slots
def seven := AExpr.const 7
def fillInv (n size i left front : AExpr) : APred :=
  .and (.eq n seven) (.and (.eq size seven)
    (.and (.eq (.add i left) seven) (.eq front i)))
def readInv (n i front : AExpr) : APred :=
  .and (.eq n seven) (.and (.eq front seven) (.lt i seven))
def filling := fillInv (.var 7) (.bufLen 0) (.var 11) (.var 12) (.bufLen 1)
def reading := readInv (.var 7) (.var 16) (.bufLen 1)
def anns : LoopAnns :=
  {loopInvs := [⟨0,List.replicate 11 0,filling,[]⟩,⟨0,List.replicate 17 0,reading,[]⟩]}

def z := AExpr.const 0
def one := AExpr.const 1
def u := AExpr.u64Trunc
def trunc (x : AExpr) := AExpr.modConst x (2^64)
def off (r : Nat) := AExpr.add z (u (.var r))
def incr := trunc (.add (trunc (u (.var 16))) (trunc (u one)))
def flag := u (trunc (.ite (.lt (trunc (u incr)) (trunc (u seven))) one z))
def again := APred.eq (.ite (.le flag one) flag one) one
def test := APred.lt (u (.var 16)) (u (.var 7))
def more := [APred.ne (u (.var 12)) z,filling]
def vcs : List ArithVC := [
  ⟨[.tt,.ne (u seven) z],fillInv (u (u seven)) (u seven) (u z) (u (u seven)) z⟩,
  ⟨[.eq (u (.var 12)) z,filling],readInv (u (.var 7)) (u z) (.bufLen 1)⟩,
  ⟨[test,reading],.lt (.add z (u (u (.var 16)))) (.bufLen 1)⟩,
  ⟨[again,test,reading],readInv (u (.var 7)) (u incr) (.bufLen 1)⟩,
  ⟨[reading],.not (.not test)⟩,
  ⟨more,.and (.eq (off 11) (.bufLen 1)) (.lt (off 11) (.bufLen 0))⟩,
  ⟨more,fillInv (u (.var 7)) (.bufLen 0) (u (.add (u (.var 11)) (u one)))
    (u (.sub (u (.var 12)) one)) (.add (off 11) one)⟩]

theorem generated : checkDeadArmVCs zipHotProg types plan anns = some vcs := rfl

def FillOK (e : AbsEnv) :=
  e.vals 7 = 7 ∧ (e.bufs 0).len = 7 ∧ e.vals 11 + e.vals 12 = 7 ∧
    (e.bufs 1).len = e.vals 11

def ReadOK (e : AbsEnv) := e.vals 7 = 7 ∧ (e.bufs 1).len = 7 ∧ e.vals 16 < 7

theorem small {x : Nat} (h : x ≤ 7) : x % (2^64) = x :=
  Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt h (by decide))

theorem progressVC {e : AbsEnv} (h : FillOK e) (nz : e.vals 12 % (2^64) ≠ 0) :
    (off 11).eval e = (e.bufs 1).len ∧ (off 11).eval e < (e.bufs 0).len ∧
    (u (.add (u (.var 11)) (u one))).eval e +
      (u (.sub (u (.var 12)) one)).eval e = 7 ∧
    (off 11).eval e + 1 = (u (.add (u (.var 11)) (u one))).eval e := by
  obtain ⟨_,size,sum,front⟩ := h
  rw [small (show e.vals 12 ≤ 7 by omega)] at nz
  change 0 + e.vals 11 % (2^64) = _ ∧ 0 + e.vals 11 % (2^64) < _ ∧
    (e.vals 11 % (2^64) + 1) % (2^64) + (e.vals 12 % (2^64) - 1) % (2^64) = 7 ∧
    0 + e.vals 11 % (2^64) + 1 = (e.vals 11 % (2^64) + 1) % (2^64)
  rw [small (show e.vals 11 ≤ 7 by omega),small (show e.vals 12 ≤ 7 by omega),
    small (show e.vals 11 + 1 ≤ 7 by omega),small (show e.vals 12 - 1 ≤ 7 by omega)]
  omega

theorem continueVC {e : AbsEnv} (yes : again.eval e) : (u incr).eval e < 7 := by
  change (AExpr.ite (.le flag one) flag one).eval e = 1 at yes
  apply Decidable.byContradiction
  intro no
  have neg : ¬(APred.lt (trunc (u incr)) (trunc (u seven))).eval e := by
    change ¬ ((incr.eval e % (2^64)) % (2^64) < 7)
    rw [Nat.mod_mod]
    exact no
  have zero : flag.eval e = 0 := by
    unfold flag u trunc
    unfold u trunc at neg
    rw [AExpr.eval,AExpr.eval,AExpr.eval_ite,ite_eq_right neg]
    rfl
  have le : (APred.le flag one).eval e := show flag.eval e ≤ 1 by rw [zero]; decide
  rw [AExpr.eval_ite,ite_eq_left le,zero] at yes
  contradiction

theorem obligations : ArithVC.allHold vcs := by
  simp only [vcs,ArithVC.cons_allHold]
  refine ⟨?_,?_,?_,?_,?_,?_,?_,ArithVC.nil_allHold⟩
  · exact fun _ _ => ⟨rfl,rfl,rfl,rfl⟩
  · intro e hs
    obtain ⟨n,_,sum,front⟩ : FillOK e := hs _ (.tail _ (.head _))
    have done : e.vals 12 % (2^64) = 0 := hs _ (.head _)
    rw [small (show e.vals 12 ≤ 7 by omega)] at done
    exact ⟨(small (Nat.le_of_eq n)).trans n,show (e.bufs 1).len = 7 by omega,show 0 < 7 by decide⟩
  · intro e hs
    obtain ⟨_,front,bound⟩ : ReadOK e := hs _ (.tail _ (.head _))
    change 0 + e.vals 16 % (2^64) % (2^64) < (e.bufs 1).len
    rw [Nat.zero_add,Nat.mod_mod,small (Nat.le_of_lt bound),front]
    exact bound
  · intro e hs
    have h : ReadOK e := hs _ (.tail _ (.tail _ (.head _)))
    exact ⟨(small (Nat.le_of_eq h.1)).trans h.1,h.2.1,continueVC (e := e) (hs _ (.head _))⟩
  · intro e hs
    have h : ReadOK e := hs _ (.head _)
    change ¬¬ (e.vals 16 % (2^64) < e.vals 7 % (2^64))
    rw [small (Nat.le_of_lt h.2.2),small (Nat.le_of_eq h.1),h.1]
    exact fun no => no h.2.2
  · intro e hs
    have h := progressVC (e := e) (hs _ (.tail _ (.head _))) (hs _ (.head _))
    exact ⟨h.1,h.2.1⟩
  · intro e hs
    have h : FillOK e := hs _ (.tail _ (.head _))
    exact ⟨(small (Nat.le_of_eq h.1)).trans h.1,h.2.1,(progressVC h (hs _ (.head _))).2.2⟩

theorem checked : checkFunc env main = some (0,[]) := by decide +kernel

theorem layout :
    (RawFuncTypes.build env main).map (fun t => (t.vs,t.cs)) =
      some (slots.vs,slots.cs) := by decide +kernel

theorem replay : verifyProg zipHotProg = .ok () ∧ RawProgTypes.build zipHotProg = some types := by
  have built : RawFuncTypes.build env main = some slots := by
    have h := layout
    cases t : RawFuncTypes.build env main with
    | none => rw [t] at h; contradiction
    | some v =>
      rw [t] at h
      obtain ⟨a,b⟩ := Prod.mk.inj (Option.some.inj h)
      cases v
      exact congrArg some (congr (congrArg RawFuncTypes.mk a) b)
  exact MultiReplay.replayProg (env := env) rfl rfl rfl rfl rfl rfl rfl rfl
    (.cons (show MultiReplay.Checked env main [] slots from ⟨checked,built⟩) .nil) rfl

theorem zip_hot_cert : ClosedDeadArmBundle zipHotProg zipHotSites :=
  vcgen_sound zipHotProg types plan anns vcs ⟨rfl,rfl⟩ rfl replay.1 replay.2 generated obligations

end ZipCert
