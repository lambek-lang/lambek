import LambekSpec.ProvInv
import LambekSpec.GhostStep

namespace LambekSpec
open Verify

namespace SoundnessPureGhost

variable {ww : WordWidth}

private theorem passed {P : Prop} [Decidable P] {u : Unit}
    (h : (guard P : Option Unit) = some u) : P := by
  unfold guard at h
  split at h
  · assumption
  · contradiction

private theorem single {α β : Type} {f : α → Option β} {xs : List α} {v}
    (h : xs.mapM f = some [v]) : ∃ a, xs = [a] ∧ f a = some v := by
  cases xs with
  | nil => cases h
  | cons a xs =>
    rw [Verify.mapM_cons] at h
    obtain ⟨_,ha,h⟩ := option_bind_some h
    obtain ⟨_,hx,h⟩ := option_bind_some h
    cases h
    cases xs with
    | nil => exact ⟨a,rfl,ha⟩
    | cons b ys =>
      rw [Verify.mapM_cons] at hx
      obtain ⟨_,_,hx⟩ := option_bind_some hx
      obtain ⟨_,_,hx⟩ := option_bind_some hx
      cases hx

private theorem pair {α β : Type} {f : α → Option β} {xs : List α} {v w}
    (h : xs.mapM f = some [v,w]) : ∃ a b, xs = [a,b] ∧ f a = some v ∧ f b = some w := by
  cases xs with
  | nil => cases h
  | cons a xs =>
    rw [Verify.mapM_cons] at h
    obtain ⟨_,ha,h⟩ := option_bind_some h
    obtain ⟨_,hx,h⟩ := option_bind_some h
    cases h
    obtain ⟨b,rfl,hb⟩ := single hx
    exact ⟨a,b,rfl,ha,hb⟩

private theorem triple {α β : Type} {f : α → Option β} {xs : List α} {u v w}
    (h : xs.mapM f = some [u,v,w]) :
    ∃ a b c, xs = [a,b,c] ∧ f a = some u ∧ f b = some v ∧ f c = some w := by
  cases xs with
  | nil => cases h
  | cons a xs =>
    rw [Verify.mapM_cons] at h
    obtain ⟨_,ha,h⟩ := option_bind_some h
    obtain ⟨_,hx,h⟩ := option_bind_some h
    cases h
    obtain ⟨b,c,rfl,hb,hc⟩ := pair hx
    exact ⟨a,b,c,rfl,ha,hb,hc⟩

private theorem args_map {x : Ctx} {rs ts} (ok : x.args rs ts = true) :
    rs.mapM x.val = some ts := by
  induction rs generalizing ts with
  | nil => cases ts <;> first | rfl | cases ok
  | cons r rs ih =>
    cases ts with
    | nil => cases ok
    | cons t ts =>
      obtain ⟨len,all⟩ := (Bool.and_eq_true _ _).mp ok
      rw [List.zip_cons_cons,List.all_cons,Bool.and_eq_true] at all
      have head : x.val r = some t := of_decide_eq_true all.1
      have tail := ih (ts := ts) ((Bool.and_eq_true _ _).mpr
        ⟨Nat.beq_eq.mpr (Nat.succ.inj (Nat.beq_eq.mp len)),all.2⟩)
      rw [Verify.mapM_cons,head]
      rw [Option.bind_eq_bind,Option.bind_some,tail]; rfl

private theorem mod_bound (w : IntWidth) (n : Nat) :
    (UInt64.ofNat (n % 256 ^ w.byteWidth)).toNat < 2 ^ w.bitWidth := by
  have lt := Nat.mod_lt n (show 0 < 256 ^ w.byteWidth by cases w <;> decide)
  rw [uint64_toNat_ofNat_lt (Nat.lt_of_lt_of_le lt (by cases w <;> decide))]
  exact Nat.lt_of_lt_of_eq lt (by cases w <;> rfl)

private theorem trunc_iff (w : IntWidth) (n : UInt64) :
    w.trunc64 n = n ↔ n.toNat < 2 ^ w.bitWidth := by
  constructor
  · intro e
    exact e ▸ (show (w.trunc64 n).toNat < 2 ^ w.bitWidth from mod_bound w n.toNat)
  · intro h
    have lt : n.toNat < 256 ^ w.byteWidth := Nat.lt_of_lt_of_eq h (by cases w <;> rfl)
    rw [IntWidth.trunc64,Nat.mod_eq_of_lt lt,UInt64.ofNat_toNat]

private inductive BitsOk : V → RawVal → Prop where
  | int {w n} : n.toNat < 2 ^ w.bitWidth → BitsOk (.bits (.int w)) (.word n)
  | vec {sh xs} : SimdValWf sh xs → BitsOk (.bits (.vec sh)) (.vec sh xs)

private theorem BitsOk.word {env : Env} {n : UInt64} (lt : n.toNat < env.wordWidth.maxAddr) :
    BitsOk env.word (.word n) := by
  apply BitsOk.int
  exact Nat.lt_of_lt_of_eq lt (by cases env.wordWidth <;> rfl)

private theorem divBound {x : UInt64} (small : x.toNat < ww.maxAddr)
    (rem sign : Bool) (y : UInt64) : (evalDivNz ww rem sign x y).toNat < ww.maxAddr := by
  have bounded {n} (lt : n < ww.maxAddr) : (UInt64.ofNat n).toNat < ww.maxAddr := by
    rw [uint64_toNat_ofNat_lt (Nat.lt_of_lt_of_le lt ww.maxAddr_le_u64)]
    exact lt
  have pos : 0 < ww.maxAddr := by cases ww <;> decide
  unfold evalDivNz
  dsimp only
  split
  · apply bounded
    split
    · exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) small
    exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) small
  split
  · apply bounded
    split
    · exact pos
    cases ww <;> decide
  exact bounded (Nat.mod_lt _ pos)

private theorem BitsOk.sat {p h pools log i v x} (b : BitsOk v x) :
    ConcValSat p h pools log i v x := by
  cases b with
  | int h => exact h
  | vec wf => exact ⟨rfl,wf.1,fun n m => (trunc_iff _ _).mp (wf.2 n m)⟩

private theorem BitsOk.visible {p h pools atoms log i cur eff v x} (b : BitsOk v x) :
    ValVisible p h pools atoms log i cur eff v x := by
  cases b <;> trivial

private theorem BitsOk.closed {v x} (b : BitsOk v x) (s) : v.closedIn s = true := by
  cases b <;> rfl

variable {p : Prog} {h : RawHeap} {pools : PoolTable} {log : PackLog} {i : Inst}
    {x : Ctx} {t : ThreadState} {ft : FuncTypes}

private def Inputs (p : Prog) (h : RawHeap) (pools : PoolTable) (log : PackLog) (i : Inst)
    (x : Ctx) (t : ThreadState) :=
  ∀ r v, x.val r = some v → ∃ z, t.regs.find? r = some z ∧ ConcValSat p h pools log i v z

private theorem Inputs.vec (inp : Inputs p h pools log i x t) {r sh}
    (a : x.val r = some (.bits (.vec sh))) :
    ∃ xs, t.regs.find? r = some (.vec sh xs) ∧ wfVec sh xs = true := by
  obtain ⟨z,get,sat⟩ := inp _ _ a
  cases z with
  | vec s xs =>
    obtain ⟨rfl,len,lt⟩ := sat
    exact ⟨_,get,wfVec_iff.mpr ⟨len,fun n m => (trunc_iff _ _).mpr (lt n m)⟩⟩
  | _ => cases sat

private theorem Inputs.int (inp : Inputs p h pools log i x t) {r w}
    (a : x.val r = some (.bits (.int w))) :
    ∃ n, t.regs.find? r = some (.word n) := by
  obtain ⟨z,get,sat⟩ := inp _ _ a
  cases z with
  | word n => exact ⟨_,get⟩
  | _ => cases sat

private theorem word_get {r n} (a : t.regs.find? r = some (.word n)) : t.word r = some n := by
  rw [ThreadState.word,a]; rfl

private theorem Inputs.ptr (inp : Inputs p h pools log i x t) {r ty own l u}
    (a : x.val r = some (.ptr ty own l u)) :
    ∃ k o b, t.ptr r = some (k,o) ∧ h.getBlock k = some b ∧ o ≤ b.size := by
  obtain ⟨z,get,sat⟩ := inp _ _ a
  cases z with
  | ptr k o =>
    obtain ⟨b,_,_,_,blk,_,_,_,lo,hi,_⟩ := sat
    exact ⟨k,o,b,by rw [ThreadState.ptr,get]; rfl,blk,Nat.le_trans lo hi⟩
  | _ => cases sat

private theorem regs1 {r v} (a : t.regs.find? r = some v) :
    [r].mapM t.regs.find? = some [v] := by
  rw [Verify.mapM_cons,a]; rfl

private theorem regs2 {r s v w} (a : t.regs.find? r = some v) (b : t.regs.find? s = some w) :
    [r,s].mapM t.regs.find? = some [v,w] := by
  rw [Verify.mapM_cons,a]
  rw [Option.bind_eq_bind,Option.bind_some,regs1 b]; rfl

private theorem regs3 {r s u a b c} (x : t.regs.find? r = some a)
    (y : t.regs.find? s = some b) (z : t.regs.find? u = some c) :
    [r,s,u].mapM t.regs.find? = some [a,b,c] := by
  rw [Verify.mapM_cons,x,Option.bind_eq_bind,Option.bind_some,regs2 y z]; rfl

private def Computes (ww : WordWidth) (ft : FuncTypes) (h : RawHeap) (t : ThreadState) (rs : List Nat)
    (op : PureOp) (v : V) :=
  ∃ z, Conc.evalPure ww ft h t rs op = some z ∧ BitsOk v z

private theorem simd_eval (inp : Inputs p h pools log i x t) {rs op f v}
    {env : Env} (wide : env.wordWidth = .w64) (chk : simd env x rs op f = some v) : Computes p.wordWidth ft h t rs (.simd op f) v := by
  cases op <;> rw [simd] at chk
  all_goals
    obtain ⟨_,_,chk⟩ := option_bind_some chk
    obtain ⟨_,ok,chk⟩ := option_bind_some chk
    cases chk
    have args := passed ok
    dsimp only [SimdOp.inputShape] at args
  case bin op sh _ _ _ _ =>
    obtain ⟨a,b,rfl,ha,hb⟩ := pair (args_map args)
    obtain ⟨xs,gx,wx⟩ := inp.vec ha
    obtain ⟨ys,gy,wy⟩ := inp.vec hb
    have ex : ∃ zs, simdBinOp op sh xs ys = some zs := by
      unfold simdBinOp
      rw [ite_eq_left ((Bool.and_eq_true _ _).mpr ⟨wx,wy⟩)]
      by_cases eq : op = .hadd
      · rw [ite_eq_left eq]; exact ⟨_,rfl⟩
      · rw [ite_eq_right eq]; exact ⟨_,rfl⟩
    obtain ⟨zs,run⟩ := ex
    refine ⟨_,?_,.vec (simdBinOp_wf run)⟩
    rw [Conc.evalPure,regs2 gx gy,Option.bind_eq_bind,Option.bind_some,Conc.evalSimdOp,run]; rfl
  case shift op sh _ _ _ _ =>
    obtain ⟨a,b,rfl,ha,hb⟩ := pair (args_map args)
    obtain ⟨xs,gx,wx⟩ := inp.vec ha
    obtain ⟨n,gn⟩ := inp.int hb
    have ex : ∃ zs, simdShift op sh xs n = some zs := by
      rw [simdShift,ite_eq_left wx]; exact ⟨_,rfl⟩
    obtain ⟨zs,run⟩ := ex
    refine ⟨_,?_,.vec (simdShift_wf run)⟩
    rw [Conc.evalPure,regs2 gx gn,Option.bind_eq_bind,Option.bind_some,Conc.evalSimdOp,run]; rfl
  case splat sh _ _ _ _ =>
    obtain ⟨a,rfl,ha⟩ := single (args_map args)
    obtain ⟨n,gn⟩ := inp.int ha
    exact ⟨_,by rw [Conc.evalPure,regs1 gn]; rfl,.vec (simdSplat_wf sh n)⟩
  case extract sh j _ _ _ _ =>
    obtain ⟨hj,as⟩ := (Bool.and_eq_true _ _).mp args
    obtain ⟨a,rfl,ha⟩ := single (args_map as)
    obtain ⟨xs,gx,wx⟩ := inp.vec ha
    have lt := of_decide_eq_true hj
    have idx : j < xs.length := ((wfVec_iff.mp wx).1).symm ▸ lt
    have run : simdExtractLane sh xs j = some xs[j] := by
      rw [simdExtractLane,ite_eq_left ⟨wx,lt⟩,List.getElem?_eq_getElem idx]
    refine ⟨_,?_,.int ((trunc_iff _ _).mp (simdExtractLane_trunc run))⟩
    rw [Conc.evalPure,regs1 gx,Option.bind_eq_bind,Option.bind_some,Conc.evalSimdOp,run]; rfl
  case insert sh j _ _ _ _ =>
    obtain ⟨hj,as⟩ := (Bool.and_eq_true _ _).mp args
    obtain ⟨a,b,rfl,ha,hb⟩ := pair (args_map as)
    obtain ⟨xs,gx,wx⟩ := inp.vec ha
    obtain ⟨n,gn⟩ := inp.int hb
    have ex : ∃ zs, simdInsertLane sh xs j n = some zs := by
      rw [simdInsertLane,ite_eq_left ⟨wx,of_decide_eq_true hj⟩]; exact ⟨_,rfl⟩
    obtain ⟨zs,run⟩ := ex
    refine ⟨_,?_,.vec (simdInsertLane_wf run)⟩
    rw [Conc.evalPure,regs2 gx gn,Option.bind_eq_bind,Option.bind_some,Conc.evalSimdOp,run]; rfl
  case hsum sh _ _ _ _ =>
    obtain ⟨a,rfl,ha⟩ := single (args_map args)
    obtain ⟨xs,gx,wx⟩ := inp.vec ha
    have ex : ∃ n, simdHsum sh xs = some n := by
      rw [simdHsum,ite_eq_left wx]; exact ⟨_,rfl⟩
    obtain ⟨n,run⟩ := ex
    refine ⟨_,?_,.int ((trunc_iff _ _).mp (simdHsum_trunc run))⟩
    rw [Conc.evalPure,regs1 gx,Option.bind_eq_bind,Option.bind_some,Conc.evalSimdOp,run]; rfl
  case bitcast src dst _ _ _ _ =>
    obtain ⟨valid,args⟩ := Bool.and_eq_true_iff.mp args
    obtain ⟨a,rfl,ha⟩ := single (args_map args)
    obtain ⟨xs,gx,wx⟩ := inp.vec ha
    have ex : ∃ zs, simdBitcast src dst xs = some zs := by
      rw [simdBitcast,ite_eq_left wx]
      apply decodeSimdBytes_some_iff.mpr
      rw [encodeSimdBytes_length (wfVec_iff.mp wx)]
      exact congrArg SimdWidth.byteSize (of_decide_eq_true valid)
    obtain ⟨zs,run⟩ := ex
    refine ⟨_,?_,.vec (simdBitcast_wf run)⟩
    rw [Conc.evalPure,regs1 gx,Option.bind_eq_bind,Option.bind_some,Conc.evalSimdOp,run]; rfl
  case permute w _ _ _ _ =>
    obtain ⟨a,b,rfl,ha,hb⟩ := pair (args_map args)
    obtain ⟨xs,gx,wx⟩ := inp.vec ha
    obtain ⟨ys,gy,wy⟩ := inp.vec hb
    have ex : ∃ zs, simdPermute w xs ys = some zs := by
      rw [simdPermute,ite_eq_left (Bool.and_eq_true_iff.mpr ⟨wx,wy⟩)]
      exact ⟨_,rfl⟩
    obtain ⟨zs,run⟩ := ex
    refine ⟨_,?_,.vec (simdPermute_wf run)⟩
    rw [Conc.evalPure,regs2 gx gy,Option.bind_eq_bind,Option.bind_some,Conc.evalSimdOp,run]; rfl
  case alignr w j _ _ _ _ =>
    obtain ⟨valid,args⟩ := Bool.and_eq_true_iff.mp args
    obtain ⟨a,b,rfl,ha,hb⟩ := pair (args_map args)
    obtain ⟨xs,gx,wx⟩ := inp.vec ha
    obtain ⟨ys,gy,wy⟩ := inp.vec hb
    have ex : ∃ zs, simdAlignr w j xs ys = some zs := by
      rw [simdAlignr,ite_eq_left (Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨valid,wx⟩),wy⟩)]
      exact ⟨_,rfl⟩
    obtain ⟨zs,run⟩ := ex
    refine ⟨_,?_,.vec (simdAlignr_wf run)⟩
    rw [Conc.evalPure,regs2 gx gy,Option.bind_eq_bind,Option.bind_some,Conc.evalSimdOp,run]; rfl
  case clmul w j _ _ _ _ =>
    obtain ⟨a,b,rfl,ha,hb⟩ := pair (args_map args)
    obtain ⟨xs,gx,wx⟩ := inp.vec ha
    obtain ⟨ys,gy,wy⟩ := inp.vec hb
    have ex : ∃ zs, simdClmul w j xs ys = some zs := by
      rw [simdClmul,ite_eq_left (Bool.and_eq_true_iff.mpr ⟨wx,wy⟩)]
      exact ⟨_,rfl⟩
    obtain ⟨zs,run⟩ := ex
    refine ⟨_,?_,.vec (simdClmul_wf run)⟩
    rw [Conc.evalPure,regs2 gx gy,Option.bind_eq_bind,Option.bind_some,Conc.evalSimdOp,run]; rfl
  case bitmask sh _ _ _ _ =>
    obtain ⟨a,rfl,ha⟩ := single (args_map args)
    obtain ⟨xs,gx,wx⟩ := inp.vec ha
    have ex : ∃ zs, simdBitmask sh xs = some zs := by
      rw [simdBitmask,ite_eq_left wx]
      exact ⟨_,rfl⟩
    obtain ⟨zs,run⟩ := ex
    refine ⟨_,?_,.word (by rw [wide]; exact zs.toNat_lt)⟩
    rw [Conc.evalPure,regs1 gx,Option.bind_eq_bind,Option.bind_some,Conc.evalSimdOp,run]; rfl
  case widen w l sign hi _ _ _ _ =>
    obtain ⟨valid,args⟩ := Bool.and_eq_true_iff.mp args
    obtain ⟨a,rfl,ha⟩ := single (args_map args)
    obtain ⟨xs,gx,wx⟩ := inp.vec ha
    have ex : ∃ zs, simdWiden w l sign hi xs = some zs := by
      rw [simdWiden,ite_eq_left (Bool.and_eq_true_iff.mpr ⟨valid,wx⟩)]
      exact ⟨_,rfl⟩
    obtain ⟨zs,run⟩ := ex
    refine ⟨_,?_,.vec (simdWiden_wf run)⟩
    rw [Conc.evalPure,regs1 gx,Option.bind_eq_bind,Option.bind_some,Conc.evalSimdOp,run]; rfl
  case narrow w l sat _ _ _ _ =>
    obtain ⟨valid,args⟩ := Bool.and_eq_true_iff.mp args
    obtain ⟨a,b,rfl,ha,hb⟩ := pair (args_map args)
    obtain ⟨xs,gx,wx⟩ := inp.vec ha
    obtain ⟨ys,gy,wy⟩ := inp.vec hb
    have ex : ∃ zs, simdNarrow w l sat xs ys = some zs := by
      rw [simdNarrow,ite_eq_left (Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨valid,wx⟩),wy⟩)]
      exact ⟨_,rfl⟩
    obtain ⟨zs,run⟩ := ex
    refine ⟨_,?_,.vec (simdNarrow_wf run)⟩
    rw [Conc.evalPure,regs2 gx gy,Option.bind_eq_bind,Option.bind_some,Conc.evalSimdOp,run]; rfl
  case dot4 w sign _ _ _ _ =>
    obtain ⟨a,b,rfl,ha,hb⟩ := pair (args_map args)
    obtain ⟨xs,gx,wx⟩ := inp.vec ha
    obtain ⟨ys,gy,wy⟩ := inp.vec hb
    have ex : ∃ zs, simdDot4 w sign xs ys = some zs := by
      rw [simdDot4,ite_eq_left (Bool.and_eq_true_iff.mpr ⟨wx,wy⟩)]
      exact ⟨_,rfl⟩
    obtain ⟨zs,run⟩ := ex
    refine ⟨_,?_,.vec (simdDot4_wf run)⟩
    rw [Conc.evalPure,regs2 gx gy,Option.bind_eq_bind,Option.bind_some,Conc.evalSimdOp,run]; rfl
  case select w _ _ _ _ =>
    obtain ⟨c,a,b,rfl,hc,ha,hb⟩ := triple (args_map args)
    obtain ⟨ms,gm,wm⟩ := inp.vec hc
    obtain ⟨xs,gx,wx⟩ := inp.vec ha
    obtain ⟨ys,gy,wy⟩ := inp.vec hb
    have ex : ∃ zs, simdSelect w ms xs ys = some zs := by
      rw [simdSelect,ite_eq_left (Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨wm,wx⟩),wy⟩)]
      exact ⟨_,rfl⟩
    obtain ⟨zs,run⟩ := ex
    refine ⟨_,?_,.vec (simdSelect_wf run)⟩
    rw [Conc.evalPure,regs3 gm gx gy,Option.bind_eq_bind,Option.bind_some,Conc.evalSimdOp,run]; rfl

private theorem pure_eval (inp : Inputs p h pools log i x t) (agree : ft.Agrees x) {rs op v}
    {env : Env} (idx : index p = some env) (wf : h.wellFormed p.wordWidth = true)
    (chk : pureType env x op rs = some v) : Computes p.wordWidth ft h t rs op v := by
  have same := (index_sound idx).prog
  subst p
  let p := env.toProg
  rw [pureType.eq_def] at chk
  split at chk
  · rename_i w n
    obtain ⟨_,empty,out⟩ := option_bind_some chk
    cases out
    have := List.isEmpty_iff.mp (Bool.and_eq_true_iff.mp (passed empty)).1
    subst rs
    exact ⟨.word (w.trunc64 n),rfl,.int (mod_bound w n.toNat)⟩
  · obtain ⟨_,ad,run⟩ := option_bind_some chk
    exact simd_eval inp (of_decide_eq_true (passed ad)) run
  · rename_i rem sign
    obtain ⟨_,args,out⟩ := option_bind_some chk
    cases out
    obtain ⟨a,b,rfl,ha,hb⟩ := pair (args_map (passed args))
    obtain ⟨n,gn⟩ := inp.int ha
    obtain ⟨z,gz,fits⟩ := inp _ _ ha
    cases gn.symm.trans gz
    have small : n.toNat < env.wordWidth.maxAddr :=
      Nat.lt_of_lt_of_eq (show n.toNat < 2 ^ env.wordWidth.bitWidth from fits)
        (by cases env.wordWidth <;> rfl)
    obtain ⟨v,gv,sat⟩ := inp _ _ hb
    cases v with
    | word m =>
      have nz : (m.toNat != 0) = true := by
        change (!(m.toNat == 0)) = true
        cases e : m.toNat == 0 with
        | false => rfl
        | true => exact False.elim (sat.1 (Nat.beq_eq.mp e))
      refine ⟨_,?_,.word (divBound small rem sign m)⟩
      rw [Conc.evalPure,word_get gv,Option.bind_eq_bind,Option.bind_some,nz]
      change (t.word a >>= fun z => some (RawVal.word (evalDivNz p.wordWidth rem sign z m))) = _
      rw [word_get gn]; rfl
    | _ => cases sat
  obtain ⟨vs,get,hv⟩ := option_bind_some chk
  clear chk
  split at hv
  case h_1 =>
    obtain ⟨_,ad,out⟩ := option_bind_some hv
    cases out
    obtain ⟨r,rfl,hr⟩ := single get
    obtain ⟨z,gz,sat⟩ := inp _ _ hr
    cases z with
    | word n =>
      refine ⟨_,by rw [Conc.evalPure,word_get gz]; rfl,.word ?_⟩
      have bound {wd : IntWidth} (valid : env.wordWidth.admitsBits (.int wd) = true)
          (fits : n.toNat < 2 ^ wd.bitWidth) : n.toNat < env.wordWidth.maxAddr := by
        apply Nat.lt_of_lt_of_le fits
        revert valid; cases env.wordWidth <;> cases wd <;> decide
      exact bound (passed ad) sat
    | _ => cases sat
  case h_2 | h_3 | h_4 | h_5 =>
    cases hv
    obtain ⟨r,rfl,hr⟩ := single get
    obtain ⟨z,gz,sat⟩ := inp _ _ hr
    cases z with
    | word n =>
      refine ⟨_,by rw [Conc.evalPure,word_get gz]; rfl,.word ?_⟩
      first
      | exact sat.2
      | obtain ⟨_,_,_,pos,lt⟩ := sat
        exact Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_mul_of_pos_left _ pos) (Nat.le_add_left _ _)) lt
      | obtain ⟨_,⟨_,_,_,pos,lt⟩,le⟩ := sat
        apply Nat.lt_of_le_of_lt _ lt
        apply Nat.le_trans _ (Nat.le_trans (Nat.le_mul_of_pos_left _ pos) (Nat.le_add_left _ _))
        first | exact le | exact Nat.le_of_lt le
    | _ => cases sat
  · rename_i u w _ _ _
    have ty : v = .bits (.int (u.resultWidth p.wordWidth)) := by
      cases u <;> obtain ⟨_,_,out⟩ := option_bind_some hv <;> cases out <;> rfl
    subst v
    obtain ⟨a,rfl,ha⟩ := single get
    obtain ⟨n,gn⟩ := inp.int ha
    exact ⟨_,by rw [Conc.evalPure,word_get gn]; rfl,
      .int ((trunc_iff _ _).mp (evalUnOp_truncated p.wordWidth u n))⟩
  · rename_i u w _ _ _ _
    obtain ⟨_,_,out⟩ := option_bind_some hv
    cases out
    obtain ⟨a,b,rfl,ha,hb⟩ := pair get
    obtain ⟨n,gn⟩ := inp.int ha
    obtain ⟨m,gm⟩ := inp.int hb
    refine ⟨.word (evalAluOp u w n m),?_,.int ?_⟩
    · rw [Conc.evalPure,agree.values _ _ ha,Option.bind_eq_bind,Option.bind_some]
      dsimp only
      rw [word_get gn,Option.bind_eq_bind,Option.bind_some,word_get gm]; rfl
    · unfold evalAluOp
      exact mod_bound w _
  · obtain ⟨_,_,out⟩ := option_bind_some hv
    cases out
    obtain ⟨c,a,b,rfl,hc,ha,hb⟩ := triple get
    obtain ⟨q,gq⟩ := inp.int hc
    obtain ⟨n,gn⟩ := inp.int ha
    obtain ⟨m,gm⟩ := inp.int hb
    refine ⟨.word (evalSelect _ q n m),?_,.int (mod_bound _ _)⟩
    rw [Conc.evalPure,word_get gq,Option.bind_eq_bind,Option.bind_some,word_get gn,
      Option.bind_some,word_get gm]; rfl
  · cases hv
    obtain ⟨a,rfl,ha⟩ := single get
    obtain ⟨l,o,b,ptr,blk,le⟩ := inp.ptr ha
    have bound := Nat.lt_of_le_of_lt (Nat.add_le_add_left le _) (block_geometry wf blk).2.2.1
    refine ⟨.word (UInt64.ofNat (b.baseAddr + o)),?_,.word ?_⟩
    case refine_2 =>
      rw [uint64_toNat_ofNat_lt (Nat.lt_of_lt_of_le bound env.wordWidth.maxAddr_le_u64)]
      exact bound
    rw [Conc.evalPure,ptr,Option.bind_eq_bind,Option.bind_some]
    dsimp only
    rw [blk,Option.bind_eq_bind,Option.bind_some,guard,ite_eq_left le]; rfl
  · cases hv
    obtain ⟨a,b,rfl,ha,hb⟩ := pair get
    obtain ⟨l,o,ba,pa,ga,la⟩ := inp.ptr ha
    obtain ⟨k,j,bb,pb,gb,lb⟩ := inp.ptr hb
    have ok := (Bool.and_eq_true _ _).mpr ⟨decide_eq_true la,decide_eq_true lb⟩
    unfold Computes
    rw [Conc.evalPure,pa,Option.bind_eq_bind,Option.bind_some]
    dsimp only
    rw [pb,Option.bind_eq_bind,Option.bind_some]
    dsimp only
    rw [ga,Option.bind_eq_bind,Option.bind_some,gb,Option.bind_some,ok]
    refine ⟨_,rfl,.word ?_⟩
    split <;> cases env.wordWidth <;> decide
  · contradiction

/-! An instruction that only changes the current SSA environment preserves
the order and all factors of the two world products. -/

variable {types : ProgTypes} {s : ConcState} {g : ConcGhost} {env : Env} {tid : Nat}
    {a : ThreadGhost} {y : Ctx} {next : Expr}

private def resume (t : ThreadState) (next : Expr) (regs : RegEnv) (deps : RegDep t.acqView) :=
  {t with expr := next, regs, deps}

private def put (s : ConcState) (tid : Nat) (u : ThreadState) :=
  {s with threads := s.threads.insert tid u}

private def rebind (tid : Nat) (y : Ctx) (k : Nat) (b : ThreadGhost) :=
  {b with ctx := if k = tid then y else b.ctx}

private def putCtx (g : ConcGhost) (tid : Nat) (y : Ctx) :=
  {g with threads := g.threads.mapWithKey (rebind tid y)}

private theorem components (tid : Nat) (y : Ctx) (xs : List (Nat × ThreadGhost)) :
    (SortedMap.mapWithKeyList (rebind tid y) xs).map (fun b => b.2.threadWorld) =
    xs.map (fun b => b.2.threadWorld) := by
  induction xs with
  | nil => rfl
  | cons b xs ih => exact congrArg (b.2.threadWorld :: ·) ih

private theorem ctx_same (look : g.threads.find? tid = some a) (y : Ctx) :
    (putCtx g tid y).threads.find? tid = some {a with ctx := y} := by
  unfold putCtx
  dsimp only
  rw [SortedMap.find?_mapWithKey,look,Option.map_some,rebind,ite_eq_left rfl]

private theorem ctx_ne {k} (ne : k ≠ tid) (g : ConcGhost) (y : Ctx) :
    (putCtx g tid y).threads.find? k = g.threads.find? k := by
  change (g.threads.mapWithKey _).find? _ = _
  rw [SortedMap.find?_mapWithKey]
  cases g.threads.find? k with
  | none => rfl
  | some b => rw [Option.map_some,rebind,ite_eq_right ne]

private theorem thread_at (old : ConcGhost.Valid p types s env g) (le : PackLogExt g.log log)
    (get : s.threads.find? tid = some t) (look : g.threads.find? tid = some a) :
    t.tid = tid ∧ tid < s.nextTid ∧ ThreadWf p types env s log g.pools g.atoms t a ∧
    (t.completed = none → HandleMatches env s g.threads a.toActivation ∧
      ∀ f ∈ a.saved, HandleMatches env s g.threads f.toActivation) := by
  have rel := old.threads log le tid
  unfold ConcGhost.ThreadAt at rel
  rw [get,look] at rel
  cases rel with | some pair => exact pair

private theorem handles {u : ThreadState} {b : Activation}
    (get : s.threads.find? tid = some t)
    (_active : u.completed = none) (joined : u.joined = false)
    (prior : HandleMatches env s g.threads b) :
    HandleMatches env (put s tid u) (putCtx g tid y).threads b := by
  intro k v fn σ cap
  obtain ⟨j,child,bg,sig,nom,hj,hg,live,childSig,ret⟩ := prior k v fn σ cap
  by_cases eq : j = tid
  · subst j
    rw [get] at hj
    cases hj
    exact ⟨tid,u,{bg with ctx := y},sig,nom,SortedMap.find?_insert_same _ _ _,
      ctx_same hg y,joined,childSig,ret⟩
  exact ⟨j,child,bg,sig,nom,(SortedMap.find?_insert_ne _ _ eq).trans hj,
    (ctx_ne eq g y).trans hg,live,childSig,ret⟩

private theorem witness {u : ThreadState} (get : s.threads.find? tid = some t)
    (cur : u.curView = t.curView) (prior : g.AtomicWitness s) :
    (putCtx g tid y).AtomicWitness (put s tid u) := by
  intro k obj msg look mem matchesObj
  rcases prior k obj msg look mem matchesObj with ⟨j,v,b,d,hv,hb,slot,ts,rel⟩ | loan
  · left
    by_cases eq : j = tid
    · subst j
      rw [get] at hv
      cases hv
      exact ⟨tid,u,{b with ctx := y},d,SortedMap.find?_insert_same _ _ _,ctx_same hb y,slot,
        cur.symm ▸ ts,cur.symm ▸ rel⟩
    exact ⟨j,v,b,d,(SortedMap.find?_insert_ne _ _ eq).trans hv,(ctx_ne eq g y).trans hb,slot,ts,rel⟩
  · exact .inr loan

theorem unchanged_valid {g' : ConcGhost} {u : ThreadState}
    (old : ConcGhost.Valid p types s env g)
    (same : ∀ k, k ≠ tid → g'.threads.find? k = g.threads.find? k)
    (transport : ∀ d, HandleMatches env s g.threads d →
      HandleMatches env (put s tid u) g'.threads d)
    (here : ∀ l, PackLogExt g.log l → g'.ThreadAt p types env (put s tid u) l tid)
    (pools : g'.pools = g.pools) (atoms : g'.atoms = g.atoms) :
    ∀ l, PackLogExt g.log l → ∀ k, g'.ThreadAt p types env (put s tid u) l k := by
  intro l le k
  by_cases eq : k = tid
  · subst k; exact here l le
  have rel := old.threads l le k
  unfold ConcGhost.ThreadAt at rel ⊢
  rw [same k eq,show (put s tid u).threads.find? k = _ from SortedMap.find?_insert_ne _ _ eq,
    pools,atoms]
  generalize s.threads.find? k = st at rel ⊢
  generalize g.threads.find? k = gt at rel ⊢
  cases rel with
  | none => exact .none
  | some pair =>
    obtain ⟨id,lt,tw,hm⟩ := pair
    exact .some ⟨id,lt,⟨tw.views,tw.used,tw.body⟩,fun done =>
      ⟨transport _ (hm done).1,fun f m => transport _ ((hm done).2 f m)⟩⟩

private theorem frame {c : SchedChoice} {ev : ConcAction}
    (act : ev = .pure ∨ ev = .ghost) (running : s.status = .running)
    (look : g.threads.find? c.tid = some a)
    (old : ConcGhost.Valid p types s env g) (get : s.threads.find? c.tid = some t)
    {u : ThreadState} (active : u.completed = none) (nextFrame : u.nextFrameId = t.nextFrameId)
    (joined : u.joined = false) (cur : u.curView = t.curView)
    (here : ∀ l, PackLogExt g.log l → (putCtx g c.tid y).ThreadAt p types env (put s c.tid u) l c.tid) :
    GhostStep p types s env g c (put s c.tid u) (putCtx g c.tid y) ⟨c.tid,ev⟩ := by
  have sep : (putCtx g c.tid y).Separated :=
    ⟨(congrArg worldProduct (components c.tid y g.threads.entries)).trans old.separated.threads,
     old.separated.pools,old.separated.total⟩
  have valid : ConcGhost.Valid p types (put s c.tid u) env (putCtx g c.tid y) := by
    refine ⟨old.history,sep,witness get cur old.atomicWitness,?_,
      unchanged_valid (g := g) old (fun _ ne => ctx_ne ne g y) (fun _ => handles get active joined) here rfl rfl⟩
    intro l le ok
    have heap := old.heap l le ok
    exact ⟨heap.toFreshKeys.insert get nextFrame,heap.consistent,heap.code,heap.history,heap.heap,
      heap.loans,heap.atomic,heap.atomicSlots,heap.positive,heap.water,heap.fence,heap.sc,
      heap.sliceInitBound,heap.fieldOriginsBound,heap.featSound⟩
  have th : (putCtx g c.tid y).threads = g.threads.insert c.tid {a with ctx := y} := by
    apply SortedMap.ext
    intro k
    by_cases eq : k = c.tid
    · subst k; rw [ctx_same look,SortedMap.find?_insert_same]
    rw [ctx_ne eq,SortedMap.find?_insert_ne _ _ eq]
  refine GhostStep.ofSameWorld valid running look rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ rfl th rfl
    (fun _ _ => active) rfl rfl (packLogExt_refl _) rfl rfl (Nat.le_refl _)
    (old.heap _ (packLogExt_refl _) old.history).consistent.ordered
  all_goals rcases act with rfl | rfl
  all_goals solve
    | (intros; intro h; cases h)
    | (rintro _ _ _ (⟨_,_,h⟩ | ⟨_,_,_,_,h⟩) <;> cases h)
    | (rintro _ _ _ (⟨_,_,h⟩ | ⟨_,_,_,h⟩ | ⟨_,_,_,_,h⟩) <;> cases h)

private theorem saved {heap atoms rs ds} {fs gs}
    (prior : ListMatches (FrameWf p types env heap log pools atoms t) fs gs) :
    ListMatches (FrameWf p types env heap log pools atoms (resume t next rs ds)) fs gs := by
  induction fs generalizing gs with
  | nil => cases gs <;> exact prior
  | cons f fs ih =>
    cases gs with
    | nil => exact prior
    | cons b gs =>
      obtain ⟨fr,tail⟩ := prior
      exact ⟨⟨fr.saved,fr.control,fr.readable,fr.acquired,fr.resumedLink,fr.verified⟩,ih tail⟩

private theorem dep_ne {v : View} (deps : RegDep v) {r k} (ne : k ≠ r) (w bound) :
    (deps.set r w bound).get k = deps.get k := by
  unfold RegDep.set RegDep.get
  split
  · unfold RegDep.erase
    dsimp only
    rw [SortedMap.find?_erase_ne _ ne]
  · dsimp only
    rw [SortedMap.find?_insert_ne _ _ ne]

private def result (t : ThreadState) (next : Expr) (d : VReg) (z : RawVal) (rs : List VReg) :=
  resume t next (t.regs.insert d z) (t.deps.set d (t.deps.joinDeps rs) (t.deps.joinDeps_bound rs))

private theorem extend_regs {d z v rs heap atoms}
    (act : ActivationWf p types heap log pools atoms t.tid t.frameId t.funcId t.regs
      t.curView t.effView t.hwStack a.toActivation)
    (bind : a.ctx.bindV d v = some y) (bits : BitsOk v z)
    (ty : types.get t.funcId = some ft) (agree : ft.Agrees y) :
    ActivationWf p types heap log pools atoms t.tid t.frameId t.funcId (t.regs.insert d z)
      t.curView (result t next d z rs).effView t.hwStack {a.toActivation with ctx := y} := by
  have ctx := Ctx.bindV_wf act.context bind (bits.closed _)
  obtain ⟨_,_,out⟩ := option_bind_some bind
  cases out
  refine ⟨act.func,⟨ft,ty,agree⟩,ctx,?_,act.capsClosed,act.realizes,?_,act.resources,
    act.linked,act.stack⟩
  · intro j u val
    by_cases eq : j = d
    · subst j
      cases Option.some.inj ((Ctx.bindV_val_same bind).symm.trans val)
      exact bits.closed _
    exact act.valsClosed _ _ ((Ctx.bindV_val_ne bind eq).symm.trans val)
  · intro j u val
    by_cases eq : j = d
    · subst j
      cases Option.some.inj ((Ctx.bindV_val_same bind).symm.trans val)
      exact ⟨z,SortedMap.find?_insert_same _ _ _,bits.sat,bits.visible⟩
    obtain ⟨w,get,sat,vis⟩ := act.regsSat _ _ ((Ctx.bindV_val_ne bind eq).symm.trans val)
    refine ⟨w,(SortedMap.find?_insert_ne _ _ eq).trans get,sat,?_⟩
    have same : (result t next d z rs).effView j = t.effView j :=
      congrArg (View.join t.curView) (dep_ne t.deps eq _ (t.deps.joinDeps_bound rs))
    rw [same]
    exact vis

private theorem current {op rs d z v}
    (old : ConcGhost.Valid p types s env g) (le : PackLogExt g.log log)
    (get : s.threads.find? tid = some t) (look : g.threads.find? tid = some a)
    (done : t.completed = none) (expr : t.expr = .step (.pure op rs d) next)
    (edge : Verify.step env a.ctx (.pure op rs d) = some y)
    (bind : a.ctx.bindV d v = some y) (bits : BitsOk v z) :
    (putCtx g tid y).ThreadAt p types env (put s tid (result t next d z rs)) log tid := by
  obtain ⟨eq,lt,tw,hm⟩ := thread_at old le get look
  have body := tw.body
  unfold ThreadBodyWf at body
  rw [done] at body
  obtain ⟨live,act,⟨ft,ty,trace,w,verify⟩,ctrl,frames,prod⟩ := body
  rw [expr] at trace verify
  obtain ⟨y',edge',agree,tail⟩ := trace.step_inv
  rw [edge] at edge'
  cases edge'
  rw [verifyExpr,edge] at verify
  have update := extend_regs (rs := rs) (next := next) act bind bits ty agree
  have hs := hm done
  let u := result t next d z rs
  have transport : ∀ b, HandleMatches env s g.threads b →
      HandleMatches env (put s tid u) (putCtx g tid y).threads b :=
    fun _ => handles get done live
  have ctrl' : ∀ ft, types.get t.funcId = some ft →
      ControlMatches env a.func ft y a.inst t.joins t.joinLoops t.loopTarget := by
    exact fun ft h => (ctrl ft h).mono (.bind bind) (by obtain ⟨_,_,e⟩ := option_bind_some bind; cases e; rfl)
      (by obtain ⟨_,_,e⟩ := option_bind_some bind; cases e; rfl) (.refl ..)
  have localHandles :
      HandleMatches env (put s tid u) (putCtx g tid y).threads
        {a.toActivation with ctx := y} := by
    apply transport
    obtain ⟨_,_,out⟩ := option_bind_some bind
    cases out
    exact hs.1
  unfold ConcGhost.ThreadAt
  change Option.Rel _ ((s.threads.insert tid u).find? tid) _
  rw [SortedMap.find?_insert_same,ctx_same look]
  refine .some ⟨eq,lt,⟨⟨tw.views.release,tw.views.current,tw.views.acquire,tw.views.readable⟩,
    tw.used,?_⟩,fun _ => ⟨localHandles,fun f m => transport _ (hs.2 f m)⟩⟩
  have active : u.completed = none := done
  unfold ThreadBodyWf
  rw [active]
  exact ⟨live,update,⟨ft,ty,tail,w,verify⟩,ctrl',saved frames,prod⟩

private theorem selected {c : SchedChoice} (choice : AdmissibleChoice p s c)
    (get : s.threads.find? c.tid = some t) :
    t.tid = c.tid ∧ t.completed = none ∧ t.joined = false := by
  obtain ⟨_,u,found,tid,active,live,_⟩ := choice
  rw [get] at found
  cases found
  exact ⟨tid,active,live⟩

private theorem find_ghost (old : ConcGhost.Valid p types s env g) (get : s.threads.find? tid = some t) :
    ∃ a, g.threads.find? tid = some a := by
  have rel := old.threads _ (packLogExt_refl g.log) tid
  unfold ConcGhost.ThreadAt at rel
  rw [get] at rel
  cases eq : g.threads.find? tid with
  | none => rw [eq] at rel; cases rel
  | some a => exact ⟨a,rfl⟩

private theorem run {c : SchedChoice} {mmio ext limit u ev s₀}
    (choice : AdmissibleChoice p s c) (get : s.threads.find? c.tid = some t)
    (ty : types.get t.funcId = some ft)
    (transition : Conc.transition p ft mmio ext limit s t c = some (s₀,u,ev)) :
    stepConc p types mmio ext limit s c = .ok (put s₀ c.tid u) ⟨c.tid,ev⟩ := by
  obtain ⟨tid,done,joined⟩ := selected choice get
  have neq : (c.tid != c.tid) = false := by
    change (!(c.tid == c.tid)) = false
    rw [nat_beq_self]; rfl
  rw [stepConc,choice.1,get]
  dsimp only
  rw [done,joined,tid,neq,ty]
  dsimp only
  rw [transition]
  rfl

end SoundnessPureGhost
open SoundnessPureGhost

private theorem pure_run {p : Prog} {types : ProgTypes} {s : ConcState} {env : Verify.Env}
    {g : ConcGhost} {c : SchedChoice} {t : ThreadState} {op : PureOp} {args : List VReg}
    {d : VReg} {next : Expr}
    {mmio : MmioOracle} {ext : ExternOracle} {limit : Nat}
    (ver : verifyProg p = .ok ()) (col : collectProgTypes p = some types)
    (idx : Verify.index p = some env) (valid : ConcGhost.Valid p types s env g)
    (choice : AdmissibleChoice p s c)
    (get : s.threads.find? c.tid = some t) (expr : t.expr = .step (.pure op args d) next) :
    ∃ a y v z, g.threads.find? c.tid = some a ∧ a.ctx.bindV d v = some y ∧
      BitsOk v z ∧
      stepConc p types mmio ext limit s c = .ok (put s c.tid (result t next d z args)) ⟨c.tid,.pure⟩ ∧
      GhostStep p types s env g c (put s c.tid (result t next d z args))
        (putCtx g c.tid y) ⟨c.tid,.pure⟩ := by
  have _wf : ConcStateWf p types s :=
    ⟨ver,col,(by rw [choice.1]; intro h; cases h),fun _ => ⟨env,g,idx,valid⟩⟩
  obtain ⟨_,done,joined⟩ := selected choice get
  obtain ⟨a,look⟩ := find_ghost valid get
  have body := (thread_at valid (packLogExt_refl g.log) get look).2.2.1.body
  unfold ThreadBodyWf at body
  rw [done] at body
  obtain ⟨_,act,⟨ft,ty,trace,_⟩,_⟩ := body
  rw [expr] at trace
  obtain ⟨y,edge,_⟩ := trace.step_inv
  obtain ⟨v,chk,bind⟩ := option_bind_some edge
  have inp : Inputs p s.heap.raw g.pools g.log a.inst a.ctx t := by
    intro r ty val
    obtain ⟨z,gz,sat,_⟩ := act.regsSat _ _ val
    exact ⟨z,gz,sat⟩
  obtain ⟨z,eval,bits⟩ := pure_eval inp trace.agrees idx (valid.heap _ (packLogExt_refl _) valid.history).consistent.geometry chk
  let u := result t next d z args
  have trans : Conc.transition p ft mmio ext limit s t c = some (s,u,.pure) := by
    rw [Conc.transition,expr]
    dsimp only
    rw [eval]; rfl
  refine ⟨a,y,v,z,look,bind,bits,run choice get ty trans,frame (y := y) (.inl rfl) choice.1 look valid get done rfl joined rfl ?_⟩
  exact fun _ le => current valid le get look done expr edge bind bits

/-- A pure step updates the actor's context while preserving every world. -/
theorem step_pure_ghost {p : Prog} {types : ProgTypes} {s : ConcState} {env : Verify.Env}
    {g : ConcGhost} {c : SchedChoice} {t : ThreadState} {op : PureOp} {args : List VReg}
    {d : VReg} {next : Expr}
    {mmio : MmioOracle} {ext : ExternOracle} {limit : Nat}
    (ver : verifyProg p = .ok ()) (col : collectProgTypes p = some types)
    (idx : Verify.index p = some env) (valid : ConcGhost.Valid p types s env g)
    (choice : AdmissibleChoice p s c)
    (get : s.threads.find? c.tid = some t) (expr : t.expr = .step (.pure op args d) next) :
    ∃ s' ev g', stepConc p types mmio ext limit s c = .ok s' ev ∧
      GhostStep p types s env g c s' g' ev := by
  obtain ⟨_,_,_,_,_,_,_,step,gs⟩ := pure_run (mmio := mmio) (ext := ext) (limit := limit)
    ver col idx valid choice get expr
  exact ⟨_,_,_,step,gs⟩

theorem step_pure_prov {p : Prog} {types : ProgTypes} {s : ConcState} {env : Verify.Env}
    {g : ConcGhost} {m : Placement.ByteMap} {z : Placement.MsgMap} {c : SchedChoice}
    {t : ThreadState} {op : PureOp} {args : List VReg} {d : VReg} {next : Expr}
    {mmio : MmioOracle} {ext : ExternOracle} {limit : Nat}
    (ver : verifyProg p = .ok ()) (col : collectProgTypes p = some types)
    (idx : Verify.index p = some env) (valid : ConcGhost.Valid p types s env g)
    (inv : Prov.ProvInv p types env s g m z)
    (choice : AdmissibleChoice p s c)
    (get : s.threads.find? c.tid = some t) (expr : t.expr = .step (.pure op args d) next) :
    ∃ s' ev g' ed, stepConc p types mmio ext limit s c = .ok s' ev ∧
      GhostStep p types s env g c s' g' ev ∧
      Prov.ProvInv p types env s' g' (ed.bytes m) (ed.messages z) ∧
      Prov.UnaryEdit p types s s' m ev ed := by
  obtain ⟨a,y,v,x,look,bind,bits,step,gs⟩ := pure_run (mmio := mmio) (ext := ext) (limit := limit)
    ver col idx valid choice get expr
  refine ⟨_,_,_,.keep,step,gs,?_,.keep rfl rfl⟩
  apply inv.ofSameHeap ver idx valid (gs.valid' choice.1) rfl rfl rfl rfl (packLogExt_refl _)
  intro k b r gh th
  change (s.threads.insert c.tid (result t next d x args)).find? k = some r at th
  by_cases eq : k = c.tid
  · subst k
    rw [ctx_same look] at gh
    rw [SortedMap.find?_insert_same] at th
    cases gh
    cases th
    right
    have done := (selected choice get).2.1
    refine ⟨fun _ => ?_,fun _ h => by cases done.symm.trans h⟩
    obtain ⟨caps,vals,frames,ret⟩ := inv.threads _ _ _ look get done
    have f := inv.sameHeapFrame (s' := put s c.tid (result t next d x args))
      (g' := putCtx g c.tid y) ver idx valid rfl rfl rfl rfl (packLogExt_refl _)
    have body := (thread_at valid (packLogExt_refl _) get look).2.2.1.body
    unfold ThreadBodyWf at body
    rw [done] at body
    obtain ⟨_,_,_,_,saved,_,prod⟩ := body
    obtain ⟨_,tail,_⟩ := option_bind_some prod
    have tid := (selected choice get).1
    rw [← tid] at frames
    have stack := f.saved saved frames tail trivial
    rw [tid] at stack
    obtain ⟨_,_,out⟩ := option_bind_some bind
    cases out
    refine ⟨⟨⟨f.capList f.live caps trivial,?_⟩,stack⟩,ret⟩
    intro j u val hv reg
    change (t.regs.insert d x).find? j = some val at reg
    by_cases same : j = d
    · subst j
      cases Option.some.inj ((Ctx.bindV_val_same bind).symm.trans hv)
      cases bits <;> exact True.intro
    rw [SortedMap.find?_insert_ne _ _ same] at reg
    change Prov.ValProv _ _ _ _ _ t.curView
      (t.curView.join ((t.deps.set d (t.deps.joinDeps args) (t.deps.joinDeps_bound args)).get j)) _ _
    rw [dep_ne _ same]
    exact f.val f.live (vals _ _ _ ((Ctx.bindV_val_ne bind same).symm.trans hv) reg) (.inl rfl)
  rw [ctx_ne eq] at gh
  rw [SortedMap.find?_insert_ne _ _ eq] at th
  exact .inl ⟨gh,th⟩

/-- All pure operators bind one value and preserve the separated world. -/
theorem step_pure_sound {p types s c t op args d next mmio ext limit}
    (wf : ConcStateWf p types s) (choice : AdmissibleChoice p s c)
    (get : s.threads.find? c.tid = some t) (expr : t.expr = .step (.pure op args d) next) :
    ∃ s' ev, stepConc p types mmio ext limit s c = .ok s' ev ∧ ConcStateWf p types s' := by
  obtain ⟨env,g,idx,valid⟩ := wf.model choice.1
  obtain ⟨_,_,_,step,gs⟩ :=
    step_pure_ghost (mmio := mmio) (ext := ext) (limit := limit)
      wf.verified wf.collected idx valid choice get expr
  exact ⟨_,_,step,gs.toStateWf wf.verified wf.collected idx⟩

namespace SoundnessPureGhost

variable {p : Prog} {types : ProgTypes} {s : ConcState} {g : ConcGhost} {env : Env}
    {t : ThreadState} {a : ThreadGhost} {x y : Ctx} {next : Expr} {log : PackLog}

private abbrev Active (p : Prog) (types : ProgTypes) (s : ConcState) (g : ConcGhost)
    (log : PackLog) (t : ThreadState) (b : Activation) :=
  ActivationWf p types s.heap log g.pools g.atoms t.tid t.frameId t.funcId t.regs
    t.curView t.effView t.hwStack b

/-- A local edge keeps the same frame and may re-express its factors. -/
private structure Local (p : Prog) (types : ProgTypes) (s : ConcState) (g : ConcGhost)
    (t : ThreadState) (a : ThreadGhost) (y : Ctx) (rs : RegEnv) (ds : RegDep t.acqView) : Prop where
  scope : ScopeStep a.ctx a.inst y a.inst
  joins : y.joins = a.ctx.joins
  loop : y.loop = a.ctx.loop
  handles : ∀ k v fn σ, y.cap k = some (.threadHandle v fn σ) →
    a.ctx.cap k = some (.threadHandle v fn σ)
  update : ∀ log next, Active p types s g log t a.toActivation →
    (∃ ft, types.get t.funcId = some ft ∧ ft.Agrees y) →
    Active p types s g log (resume t next rs ds) {a.toActivation with ctx := y}

private theorem local_run {c : SchedChoice} {mmio ext limit op rs ds}
    (choice : AdmissibleChoice p s c)
    (get : s.threads.find? c.tid = some t) (expr : t.expr = .step (.ghost op) next)
    (old : ConcGhost.Valid p types s env g)
    (look : g.threads.find? c.tid = some a)
    (edge : Verify.ghost env a.ctx op = some y)
    (move : ∀ ft, Conc.ghost p.wordWidth ft s {t with expr := next} op = some (s,resume t next rs ds,.ghost))
    (ok : Local p types s g t a y rs ds) :
    stepConc p types mmio ext limit s c = .ok (put s c.tid (resume t next rs ds)) ⟨c.tid,.ghost⟩ ∧
      GhostStep p types s env g c (put s c.tid (resume t next rs ds))
        (putCtx g c.tid y) ⟨c.tid,.ghost⟩ := by
  obtain ⟨_,done,live⟩ := selected choice get
  have body := (thread_at old (packLogExt_refl g.log) get look).2.2.1.body
  unfold ThreadBodyWf at body
  rw [done] at body
  obtain ⟨_,_,⟨ft,ty,trace,w,verify⟩,_⟩ := body
  rw [expr] at trace verify
  obtain ⟨_,edge',agree,tail⟩ := trace.step_inv
  change Verify.step env a.ctx (.ghost op) = some y at edge
  rw [edge] at edge'
  cases edge'
  rw [verifyExpr,edge] at verify
  let u := resume t next rs ds
  have trans : Conc.transition p ft mmio ext limit s t c = some (s,u,.ghost) := by
    rw [Conc.transition,expr]
    exact move ft
  refine ⟨run choice get ty trans,frame (y := y) (.inr rfl) choice.1 look old get done rfl live rfl ?_⟩
  intro l le
  obtain ⟨eq,lt,tw,hm⟩ := thread_at old le get look
  have active := tw.body
  unfold ThreadBodyWf at active
  rw [done] at active
  obtain ⟨_,act,_,ctrl,frames,prod⟩ := active
  have transport : ∀ b, HandleMatches env s g.threads b →
      HandleMatches env (put s c.tid u) (putCtx g c.tid y).threads b :=
    fun _ => handles get done live
  have ctrl' : ∀ ft, types.get t.funcId = some ft →
      ControlMatches env a.func ft y a.inst t.joins t.joinLoops t.loopTarget := by
    exact fun ft h => (ctrl ft h).mono ok.scope ok.joins ok.loop (.refl ..)
  have hs := hm done
  unfold ConcGhost.ThreadAt
  change Option.Rel _ ((s.threads.insert c.tid u).find? c.tid) _
  rw [SortedMap.find?_insert_same,ctx_same look]
  refine .some ⟨eq,lt,⟨⟨tw.views.release,tw.views.current,tw.views.acquire,tw.views.readable⟩,
    tw.used,?_⟩,fun _ => ⟨transport _ (fun k v f σ h => hs.1 k v f σ (ok.handles k v f σ h)),
      fun f m => transport _ (hs.2 f m)⟩⟩
  have idle : u.completed = none := done
  unfold ThreadBodyWf
  rw [idle]
  exact ⟨live,ok.update l next act ⟨ft,ty,agree⟩,⟨ft,ty,tail,w,verify⟩,ctrl',saved frames,prod⟩

private theorem local_step {c : SchedChoice} {mmio ext limit op rs ds}
    (choice : AdmissibleChoice p s c)
    (get : s.threads.find? c.tid = some t) (expr : t.expr = .step (.ghost op) next)
    (old : ConcGhost.Valid p types s env g)
    (look : g.threads.find? c.tid = some a)
    (edge : Verify.ghost env a.ctx op = some y)
    (move : ∀ ft, Conc.ghost p.wordWidth ft s {t with expr := next} op = some (s,resume t next rs ds,.ghost))
    (ok : Local p types s g t a y rs ds) :
    ∃ s' ev g', stepConc p types mmio ext limit s c = .ok s' ev ∧
      GhostStep p types s env g c s' g' ev := by
  obtain ⟨run,gs⟩ := local_run (mmio := mmio) (ext := ext) (limit := limit)
    choice get expr old look edge move ok
  exact ⟨_,_,_,run,gs⟩

private theorem local_bind {d v z} {ds : RegDep t.acqView}
    (bind : a.ctx.bindV d v = some y)
    (other : ∀ k, k ≠ d → ds.get k = t.deps.get k)
    (value : ∀ l, Active p types s g l t a.toActivation →
      v.closedIn a.ctx.names = true ∧ ConcValSat p s.heap.raw g.pools l a.inst v z ∧
      ValVisible p s.heap g.pools g.atoms l a.inst t.curView (t.curView.join (ds.get d)) v z)
    (base : Active p types s g g.log t a.toActivation) :
    Local p types s g t a y (t.regs.insert d z) ds := by
  have closed := (value _ base).1
  obtain ⟨_,_,out⟩ := option_bind_some bind
  cases out
  refine ⟨.bind bind,rfl,rfl,fun _ _ _ _ => id,?_⟩
  intro l next act ty
  refine ⟨act.func,ty,Ctx.bindV_wf act.context bind closed,?_,act.capsClosed,act.realizes,?_,
    act.resources,act.linked,act.stack⟩
  · intro j u val
    by_cases eq : j = d
    · subst j
      cases Option.some.inj ((Ctx.bindV_val_same bind).symm.trans val)
      exact closed
    exact act.valsClosed _ _ ((Ctx.bindV_val_ne bind eq).symm.trans val)
  · intro j u val
    by_cases eq : j = d
    · subst j
      cases Option.some.inj ((Ctx.bindV_val_same bind).symm.trans val)
      exact ⟨z,SortedMap.find?_insert_same _ _ _,(value l act).2⟩
    obtain ⟨w,get,sat,vis⟩ := act.regsSat _ _ ((Ctx.bindV_val_ne bind eq).symm.trans val)
    refine ⟨w,(SortedMap.find?_insert_ne _ _ eq).trans get,sat,?_⟩
    change ValVisible _ _ _ _ _ _ _ (t.curView.join (ds.get j)) _ _
    rw [other j eq]
    exact vis

private theorem aligned {k c l n} (act : Active p types s g log t a.toActivation)
    (val : a.ctx.val k = some (.align c l n)) :
    a.ctx.names.memNom .cell c = true ∧ a.ctx.names.closedPosExpr l = true ∧
    ∃ loc off b, a.inst.evalNom .cell c = some loc ∧ a.inst.evalPos l = some off ∧
      s.heap.raw.getBlock loc = some b ∧ 0 < n ∧ n ∣ b.baseAddr + off := by
  obtain ⟨cl,pl⟩ := (Bool.and_eq_true _ _).mp (act.valsClosed _ _ val)
  obtain ⟨z,_,sat,_⟩ := act.regsSat _ _ val
  cases z with
  | zeroSlot =>
    obtain ⟨loc,off,hc,hl,b,blk,pos,al⟩ := sat
    exact ⟨cl,pl,loc,off,b,hc,hl,blk,pos,Nat.dvd_of_mod_eq_zero al⟩
  | _ => cases sat

private theorem bind_align {d c l n loc off} {b : AllocBlock}
    (act : Active p types s g g.log t a.toActivation)
    (bind : a.ctx.bindV d (.align c l n) = some y)
    (cl : a.ctx.names.memNom .cell c = true) (pl : a.ctx.names.closedPosExpr l = true)
    (hc : a.inst.evalNom .cell c = some loc) (hl : a.inst.evalPos l = some off)
    (blk : s.heap.raw.getBlock loc = some b) (pos : 0 < n) (al : n ∣ b.baseAddr + off) :
    Local p types s g t a y (t.regs.insert d .zeroSlot) (t.deps.erase d) := by
  refine local_bind bind ?_ (fun _ _ => ⟨(Bool.and_eq_true _ _).mpr ⟨cl,pl⟩,?_,True.intro⟩) act
  · intro j ne
    unfold RegDep.erase RegDep.get
    dsimp only
    rw [SortedMap.find?_erase_ne _ ne]
  exact ⟨loc,off,hc,hl,b,blk,pos,Nat.mod_eq_zero_of_dvd al⟩

private theorem weaken {d k n} (act : Active p types s g g.log t a.toActivation)
    (edge : Verify.ghost env a.ctx (.alignWeaken d k n) = some y) :
    Local p types s g t a y (t.regs.insert d .zeroSlot) (t.deps.erase d) := by
  obtain ⟨v,val,h⟩ := option_bind_some edge
  cases v <;> try cases h
  obtain ⟨_,test,bind⟩ := option_bind_some h
  obtain ⟨cl,pl,_,_,_,hc,hl,blk,_,al⟩ := aligned act val
  obtain ⟨pw,div⟩ := (Bool.and_eq_true _ _).mp (passed test)
  have pos := Nat.pos_of_ne_zero (of_decide_eq_true (show decide (n ≠ 0) = true from
    (Bool.and_eq_true _ _).mp pw |>.1))
  exact bind_align act bind cl pl hc hl blk pos (Nat.dvd_trans
    (Nat.dvd_of_mod_eq_zero (Nat.beq_eq.mp div)) al)

private theorem align_step {d k j} (act : Active p types s g g.log t a.toActivation)
    (edge : Verify.ghost env a.ctx (.alignStep d k j) = some y) :
    Local p types s g t a y (t.regs.insert d .zeroSlot) (t.deps.erase d) := by
  obtain ⟨v,val,h⟩ := option_bind_some edge
  cases v <;> try cases h
  obtain ⟨u,len,h⟩ := option_bind_some h
  cases u <;> try cases h
  obtain ⟨_,test,bind⟩ := option_bind_some h
  obtain ⟨eq,div⟩ := (Bool.and_eq_true _ _).mp (passed test)
  cases of_decide_eq_true eq
  obtain ⟨cl,_,loc,off,b,hc,hl,blk,pos,al⟩ := aligned act val
  obtain ⟨_,ph⟩ := (Bool.and_eq_true _ _).mp (act.valsClosed _ _ len)
  obtain ⟨z,_,sat,_⟩ := act.regsSat _ _ len
  cases z with
  | word w =>
    obtain ⟨_,lo,hi,_⟩ := sat
    cases Option.some.inj (lo.symm.trans hl)
    apply bind_align act bind cl ph hc hi blk pos
    rw [← Nat.add_assoc]
    exact Nat.dvd_add al (Nat.dvd_mul_right_of_dvd (Nat.dvd_of_mod_eq_zero (Nat.beq_eq.mp div)) _)
  | _ => cases sat

private theorem cast_pair {k sym l h} (act : Active p types s g log t a.toActivation)
    (pair : castPair a.ctx k sym = some (l,h)) :
    a.inst.evalPos l = a.inst.evalPos h ∧ a.ctx.names.closedPosExpr h = true := by
  obtain ⟨v,val,out⟩ := option_bind_some pair
  cases v <;> try cases out
  obtain ⟨z,_,sat,_⟩ := act.regsSat _ _ val
  obtain ⟨cl,ch⟩ := (Bool.and_eq_true _ _).mp (act.valsClosed _ _ val)
  cases z with
  | zeroSlot =>
    obtain ⟨_,lo,hi⟩ := sat
    cases sym <;> cases out
    · exact ⟨lo.trans hi.symm,ch⟩
    · exact ⟨hi.trans lo.symm,cl⟩
  | _ => cases sat

private theorem replaced {Γ : NomScope} {l h e} (ch : Γ.closedPosExpr h = true)
    (ce : Γ.closedPosExpr e = true) : Γ.closedPosExpr (replacePos l h e) = true := by
  unfold replacePos
  split
  · rw [NomScope.closedPosExpr,PosExpr.baseVar_shift]
    exact ch
  exact ce

private theorem cast_closed {Γ : NomScope} {l h v u} (ch : Γ.closedPosExpr h = true)
    (cv : ValTy.closedIn Γ v = true) (cast : castV l h v = some u) : u.closedIn Γ = true := by
  cases v <;> cases cast <;> rw [ValTy.closedIn] at cv ⊢
  case ptr =>
    obtain ⟨a,b⟩ := (Bool.and_eq_true _ _).mp cv
    obtain ⟨c,d⟩ := (Bool.and_eq_true _ _).mp b
    exact (Bool.and_eq_true _ _).mpr ⟨a,(Bool.and_eq_true _ _).mpr ⟨replaced ch c,replaced ch d⟩⟩
  case align =>
    obtain ⟨a,b⟩ := (Bool.and_eq_true _ _).mp cv
    exact (Bool.and_eq_true _ _).mpr ⟨a,replaced ch b⟩
  all_goals
    obtain ⟨a,b⟩ := (Bool.and_eq_true _ _).mp cv
    exact (Bool.and_eq_true _ _).mpr ⟨replaced ch a,replaced ch b⟩

private theorem cast_value {l h v u z cur eff} {i : Inst}
    (eq : i.evalPos l = i.evalPos h) (cast : castV l h v = some u)
    (sat : ConcValSat p s.heap.raw g.pools log i v z)
    (vis : ValVisible p s.heap g.pools g.atoms log i cur eff v z) :
    ConcValSat p s.heap.raw g.pools log i u z ∧
      ValVisible p s.heap g.pools g.atoms log i cur eff u z := by
  have rep := replacePos_sound eq
  cases v <;> cases cast <;> cases z <;> try cases sat
  case ptr.refl.ptr.intro ty own a b loc off blk rest =>
    obtain ⟨stop,al,n,get,owner,lo,hi,geom⟩ := rest
    refine ⟨⟨blk,stop,al,n,get,owner,(rep _).trans lo,(rep _).trans hi,geom⟩,?_⟩
    cases own with
    | cell => exact True.intro
    | pool =>
      obtain ⟨_,_,_,pid,lo,hi,res⟩ := vis
      exact ⟨_,_,_,pid,(rep _).trans lo,(rep _).trans hi,res⟩
  case idx.refl.word.intro | cut.refl.word.intro =>
    rename_i k rest
    obtain ⟨⟨_,lo,hi,ok⟩,bound⟩ := rest
    exact ⟨⟨k,⟨_,(rep _).trans lo,(rep _).trans hi,ok⟩,bound⟩,True.intro⟩
  case align.refl.zeroSlot.intro =>
    rename_i k rest
    obtain ⟨_,cell,pos,al⟩ := rest
    exact ⟨⟨k,_,cell,(rep _).trans pos,al⟩,True.intro⟩
  case eqPos.refl.zeroSlot.intro =>
    rename_i k rest
    exact ⟨⟨k,(rep _).trans rest.1,(rep _).trans rest.2⟩,True.intro⟩
  case ltPos.refl.zeroSlot.intro =>
    rename_i k rest
    obtain ⟨_,lo,hi,lt⟩ := rest
    exact ⟨⟨k,_,(rep _).trans lo,(rep _).trans hi,lt⟩,True.intro⟩
  all_goals
    rename_i k rest
    exact ⟨⟨k,(rep _).trans rest.1,(rep _).trans rest.2.1,rest.2.2⟩,True.intro⟩

private theorem cast_pos {d k r sym} (act : Active p types s g g.log t a.toActivation)
    (edge : Verify.ghost env a.ctx (.castPosVal d k r sym) = some y) :
    ∃ rs ds, (∀ ft, Conc.ghost p.wordWidth ft s {t with expr := next} (.castPosVal d k r sym) =
      some (s,resume t next rs ds,.ghost)) ∧ Local p types s g t a y rs ds := by
  obtain ⟨⟨l,h⟩,pr,hv⟩ := option_bind_some edge
  obtain ⟨eq,ch⟩ := cast_pair act pr
  obtain ⟨v,val,hv⟩ := option_bind_some hv
  obtain ⟨_,cast,bind⟩ := option_bind_some hv
  obtain ⟨z,get,_⟩ := act.regsSat _ _ val
  refine ⟨t.regs.insert d z,t.deps.set d (t.deps.get r) (t.deps.get_le r),?_,
    local_bind bind (fun _ ne => dep_ne _ ne _ _) ?_ act⟩
  · intro ft
    rw [Conc.ghost,ThreadState.moves]
    dsimp only [List.length,List.zip,List.zipWith,List.foldlM,bind,Option.bind,guard,pure,
      Bool.true_eq,ite_true]
    rw [get]
    rfl
  · intro log current
    obtain ⟨z',gz,sat,vis⟩ := current.regsSat _ _ val
    cases Option.some.inj (get.symm.trans gz)
    rw [RegDep.get_set]
    exact ⟨cast_closed ch (current.valsClosed _ _ val) cast,cast_value eq cast sat vis⟩

/-! Take a factor out of the list product, keeping the residual context in
its original order. Only the stack frame case changes its stack witness. -/
private theorem project_caps {xs ys : CapPorts} (perm : xs.Perm ys) :
    (xs.map Prod.snd).Perm (ys.map Prod.snd) := by
  induction perm with
  | nil => exact .nil
  | cons _ _ ih => exact .cons _ ih
  | swap => exact .swap _ _ _
  | trans _ _ left right => exact left.trans right

abbrev Resource (p : Prog) (s : ConcState) (g : ConcGhost) (log : PackLog)
    (t : ThreadState) (a : ThreadGhost) :=
  CapVis p s.heap g.pools g.atoms log (OwnedEntry p s.heap g.pools g.atoms log)
    t.tid t.frameId t.curView a.inst

private abbrev Product (p : Prog) (s : ConcState) (g : ConcGhost) (log : PackLog)
    (t : ThreadState) (a : ThreadGhost) (x : Ctx) :=
  CapListVis p s.heap g.pools g.atoms log (OwnedEntry p s.heap g.pools g.atoms log)
    t.tid t.frameId t.curView a.inst (x.liveCaps.map Prod.snd)

private theorem extract_cap {i c w} (take : x.take i = some (c,y))
    (all : Product p s g log t a x w) :
    ∃ b r, Resource p s g log t a c b ∧ Product p s g log t a y r ∧ PCM.op b r = some w := by
  have res := CapListVis_perm (project_caps (Ctx.take_liveCaps take)) all
  rw [List.map_cons] at res
  cases res with
  | cons hd tl op => exact ⟨_,_,hd,tl,op⟩

private theorem insert_cap {i c b r w} (wf : CtxWf x) (bind : x.bindC i c = some y)
    (hd : Resource p s g log t a c b) (tl : Product p s g log t a x r)
    (op : PCM.op b r = some w) : Product p s g log t a y w := by
  unfold Product
  rw [Ctx.bindC_liveCaps bind wf.floor,List.map_cons]
  exact .cons hd tl op

private theorem from_take {i c k u} (take : x.take i = some (c,y)) (cap : y.cap k = some u) :
    x.cap k = some u := by
  by_cases eq : k = i
  · subst k
    rw [Ctx.take_cap_same take] at cap
    cases cap
  exact (Ctx.take_cap_ne take eq).symm.trans cap

private theorem from_bind {i c k u} (wf : CtxWf x) (bind : x.bindC i c = some y)
    (cap : y.cap k = some u) : u = c ∨ x.cap k = some u := by
  by_cases eq : k = i
  · subst k
    exact .inl (Option.some.inj (cap.symm.trans (Ctx.bindC_cap_same bind wf.floor)))
  exact .inr ((Ctx.bindC_cap_ne bind eq).symm.trans cap)

private def ordinary : C → Prop
  | .threadHandle .. | .stackTop .. | .stackFrame .. => False
  | _ => True

private structure EditOk (x y : Ctx) : Prop where
  names : y.names = x.names
  joins : y.joins = x.joins
  loop : y.loop = x.loop
  vs : y.vs = x.vs
  wf : CtxWf x → CtxWf y
  old : ∀ k c, y.cap k = some c → ¬ ordinary c → x.cap k = some c
  kept : ∀ k c, x.cap k = some c → ¬ ordinary c → y.cap k = some c

private theorem EditOk.take {i c} (take : x.take i = some (c,y)) (o : ordinary c) :
    EditOk x y := by
  have hc := (Ctx.take_inv take).1
  obtain ⟨_,_,out⟩ := option_bind_some take
  cases out
  refine ⟨rfl,rfl,rfl,rfl,fun wf => Ctx.take_wf wf take,
    fun _ _ h _ => from_take take h,?_⟩
  intro k u cap no
  have ne : k ≠ i := by
    intro eq
    subst k
    cases Option.some.inj (hc.symm.trans cap)
    exact no o
  exact (Ctx.take_cap_ne take ne).trans cap

private theorem EditOk.bind {i c} (wf : CtxWf x) (bind : x.bindC i c = some y) (o : ordinary c) :
    EditOk x y := by
  obtain ⟨_,_,rest⟩ := option_bind_some bind
  have same : y.names = x.names ∧ y.joins = x.joins ∧ y.loop = x.loop := by
    cases c <;> first | exact False.elim o | (cases rest; exact ⟨rfl,rfl,rfl⟩)
  refine ⟨same.1,same.2.1,same.2.2,(Ctx.bindC_inv bind).2.2.1,fun w => Ctx.bindC_wf w bind,?_,?_⟩
  · intro k u cap no
    exact (from_bind wf bind cap).resolve_left (fun eq => no (eq.symm ▸ o))
  intro k u cap _
  have lt := (Ctx.cap_bounds cap).2
  rw [← (Ctx.bindC_inv bind).1] at lt
  exact (Ctx.bindC_cap_ne bind (Nat.ne_of_lt lt)).trans cap

private theorem EditOk.trans {z} (e : EditOk x y) (f : EditOk y z) : EditOk x z :=
  ⟨f.names.trans e.names,f.joins.trans e.joins,f.loop.trans e.loop,f.vs.trans e.vs,
    fun w => f.wf (e.wf w),fun k c h n => e.old k c (f.old k c h n) n,
    fun k c h n => f.kept k c (e.kept k c h n) n⟩

private theorem EditOk.stack {i stk} (e : EditOk x y) (st : StackMatches i x stk) :
    StackMatches i y stk := by
  refine ⟨fun k d v h => st.1 k d v (e.old _ _ h id),
    fun k c l h d n a v u cap => st.2.1 k c l h d n a v u (e.old _ _ cap id),?_⟩
  intro d loc n get
  obtain ⟨k,c,l,h,a,v,u,cap,cell⟩ := st.2.2 d loc n get
  exact ⟨k,c,l,h,a,v,u,e.kept _ _ cap id,cell⟩

private theorem local_caps (edit : EditOk a.ctx y)
    (closed : ∀ k c, y.cap k = some c → c.closedIn a.ctx.names = true)
    (linked : ∀ k c, y.cap k = some c → CapLinked p.wordWidth s.heap g.pools g.atoms a.inst t.curView c)
    (prod : ∀ l, Active p types s g l t a.toActivation → Product p s g l t a y a.frameWorld) :
    Local p types s g t a y t.regs t.deps := by
  refine ⟨.same edit.vs edit.names,edit.joins,edit.loop,fun _ _ _ _ h => edit.old _ _ h id,?_⟩
  intro l next act agree
  refine ⟨act.func,agree,edit.wf act.context,?_,?_,act.realizes,?_,prod l act,linked,
    edit.stack act.stack⟩
  · rw [edit.names]
    unfold Ctx.val
    rw [edit.vs]
    exact act.valsClosed
  · rw [edit.names]
    exact closed
  · unfold Ctx.val
    rw [edit.vs]
    exact act.regsSat

private theorem exchange {i j c d}
    (act : Active p types s g g.log t a.toActivation)
    (take : a.ctx.take i = some (c,x)) (bind : x.bindC j d = some y)
    (src : ordinary c) (dst : ordinary d)
    (cl : d.closedIn a.ctx.names = true) (lk : CapLinked p.wordWidth s.heap g.pools g.atoms a.inst t.curView d)
    (convert : ∀ l w, Resource p s g l t a c w → Resource p s g l t a d w) :
    Local p types s g t a y t.regs t.deps := by
  have wf := Ctx.take_wf act.context take
  refine local_caps ((EditOk.take take src).trans (.bind wf bind dst)) ?_ ?_ ?_
  · intro k u h
    rcases from_bind wf bind h with rfl | old
    · exact cl
    exact act.capsClosed _ _ (from_take take old)
  · intro k u h
    rcases from_bind wf bind h with rfl | old
    · exact lk
    exact act.linked _ _ (from_take take old)
  intro l cur
  obtain ⟨_,_,hd,tl,op⟩ := extract_cap (a := a) (t := t) (s := s) (g := g) take cur.resources
  exact insert_cap wf bind (convert _ _ hd) tl op

private theorem empty_span {i c l r} (br : Inst.byteRange i c l l = some r) : r.lo = r.hi := by
  obtain ⟨_,lo,hi⟩ := byteRange_inv br
  exact Option.some.inj (lo.symm.trans hi)

private theorem vacant {h pools atoms R tid frame v ex r u w}
    (vis : ElemRangeVisible p h pools atoms log R tid frame v ex r u w) :
    r.lo ≤ r.hi ∧ (r.lo = r.hi → w = .empty) := by
  apply ElemRangeVisible.rec
    (motive_1 := fun _ _ _ _ _ _ => True) (motive_2 := fun _ _ _ _ _ _ _ => True)
    (motive_3 := fun _ q _ b _ => q.lo ≤ q.hi ∧ (q.lo = q.hi → b = .empty))
    (motive_4 := fun _ _ _ _ _ _ => True) (motive_5 := fun _ _ _ _ => True)
    (motive_6 := fun _ _ _ _ => True) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ vis
  all_goals intros
  all_goals try exact True.intro
  · exact ⟨Nat.le_refl _,fun _ => rfl⟩
  · rename_i _ pos _ _ _ _ ih
    have lt := Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right pos) ih.1
    exact ⟨Nat.le_of_lt lt,fun eq => False.elim (Nat.ne_of_lt lt eq)⟩

private theorem empty_flip {b : Bool} {ty c l w}
    (vis : Resource p s g log t a (.mem ty c l l (if b then .uninit else full)) w) :
    Resource p s g log t a (.mem ty c l l (if b then full else .uninit)) w := by
  have zero : ∀ r, a.inst.byteRange c l l = some r →
      denoteFlatCap p.wordWidth a.inst t.tid t.frameId (.mem ty c l l .uninit) = some .empty := by
    intro r br
    cases ty <;> change (a.inst.byteRange c l l >>= fun q => q.flatWorld a.inst .uninit) = _
    all_goals rw [br,Option.bind_eq_bind,Option.bind_some,ByteRange.flatWorld,empty_span br,nat_beq_self]; rfl
  cases b with
  | true =>
    cases vis with
    | flat den sat =>
      obtain ⟨⟨k,lo,hi⟩,u,span⟩ := sat
      have eq : lo = hi := empty_span span.1
      subst hi
      cases Option.some.inj (den.symm.trans (zero _ span.1))
      cases copy : ty.isCopy p.schema p.packs with
      | true =>
        refine .copy span copy ?_ .nil
        rw [ByteRange.readWorld,nat_beq_self]; rfl
      | false =>
        refine .own span copy .nil ?_
        rw [ByteRange.world,slotRange,WorldPerm.slotRange_empty]
        exact PCM.op_unit_left _
  | false =>
    cases vis with
    | flat _ sat => cases sat
    | copy span _ rd =>
      rw [ByteRange.readWorld,empty_span span.1,nat_beq_self] at rd
      cases rd
      exact .flat (zero _ span.1) ⟨_,_,span⟩ True.intro True.intro
    | own span _ inner op =>
      have eq := empty_span span.1
      rw [(vacant inner).2 eq,ByteRange.world,slotRange,eq,WorldPerm.slotRange_empty] at op
      cases Option.some.inj ((PCM.op_unit_left (WorldPerm.empty)).symm.trans op)
      exact .flat (zero _ span.1) ⟨_,_,span⟩ True.intro True.intro

private theorem empty_mem {b i j} (act : Active p types s g g.log t a.toActivation)
    (edge : Verify.ghost env a.ctx (.emptyMem b i j) = some y) :
    Local p types s g t a y t.regs t.deps := by
  obtain ⟨⟨c,x⟩,take,rest⟩ := option_bind_some edge
  cases c <;> try cases rest
  obtain ⟨_,test,bind⟩ := option_bind_some rest
  obtain ⟨rfl,rfl⟩ := of_decide_eq_true (passed test)
  have closed := act.capsClosed _ _ (Ctx.take_inv take).1
  refine exchange act take bind True.intro True.intro ?_ True.intro (fun _ _ => empty_flip)
  cases b <;> exact closed

private theorem imm_factor {c w} (imm : CapTy.isImm c = true)
    (vis : Resource p s g log t a c w) : PCM.op w w = some w := by
  cases vis with
  | copy span copy rd elems =>
    rename_i m
    cases m <;> try contradiction
    unfold ByteRange.readWorld at rd
    split at rd
    · cases rd; exact PCM.op_unit_left _
    cases rd
    exact WorldPerm.imm_dup _ _ _
  | flat den sat =>
    cases c <;> try contradiction
    case mem m _ _ => cases m with
      | uninit => cases imm
      | read => cases sat
    case poolCap m _ _ _ =>
      cases m <;> try cases imm
      obtain ⟨_,_,h⟩ := option_bind_some den
      cases h
      exact WorldPerm.poolCap_imm_idem _
    case poolDead =>
      obtain ⟨_,_,h⟩ := option_bind_some den
      cases h
      exact WorldPerm.poolDead_imm_idem _
    case feat => cases den; exact WorldPerm.featPerm_idem _
    case pad m _ _ =>
      cases m with
      | uninit => cases imm
      | read q =>
        cases q <;> try cases imm
        obtain ⟨_,_,h⟩ := option_bind_some den
        unfold ByteRange.flatWorld at h
        split at h
        · cases h; exact PCM.op_unit_left _
        cases h
        exact WorldPerm.imm_dup _ _ _
    case tagTok m _ _ =>
      cases m with
      | uninit => cases imm
      | read q =>
        cases q <;> try cases imm
        obtain ⟨_,_,h⟩ := option_bind_some den
        obtain ⟨_,_,h⟩ := option_bind_some h
        split at h
        · cases h; exact PCM.op_unit_left _
        cases h
        exact WorldPerm.imm_dup _ _ _
  | _ => cases imm

private theorem imm_ordinary {c : C} (imm : c.isImm = true) : ordinary c := by
  cases c <;> first | exact True.intro | cases imm

private theorem dup_imm {i j k} (act : Active p types s g g.log t a.toActivation)
    (edge : Verify.ghost env a.ctx (.dupImm i j k) = some y) :
    Local p types s g t a y t.regs t.deps := by
  obtain ⟨⟨c,x⟩,take,rest⟩ := option_bind_some edge
  obtain ⟨_,test,both⟩ := option_bind_some rest
  have imm := passed test
  have ord := imm_ordinary imm
  change (x.bindC j c >>= fun z => z.bindC k c >>= fun u => some u) = some y at both
  obtain ⟨z,left,rest⟩ := option_bind_some both
  obtain ⟨_,right,out⟩ := option_bind_some rest
  cases out
  have wx := Ctx.take_wf act.context take
  have wz := Ctx.bindC_wf wx left
  have prior : ∀ n u, y.cap n = some u → ∃ m, a.ctx.cap m = some u := by
    intro n u h
    rcases from_bind wz right h with rfl | old
    · exact ⟨_,(Ctx.take_inv take).1⟩
    rcases from_bind wx left old with rfl | cap
    · exact ⟨_,(Ctx.take_inv take).1⟩
    exact ⟨_,from_take take cap⟩
  refine local_caps (((EditOk.take take ord).trans (.bind wx left ord)).trans (.bind wz right ord))
    ?_ ?_ ?_
  · intro n u h
    obtain ⟨m,hm⟩ := prior n u h
    exact act.capsClosed _ _ hm
  · intro n u h
    obtain ⟨m,hm⟩ := prior n u h
    exact act.linked _ _ hm
  intro l cur
  obtain ⟨_,_,hd,tl,op⟩ := extract_cap (a := a) (t := t) (s := s) (g := g) take cur.resources
  obtain ⟨_,inner,outer⟩ := PCM.op_assoc_right (imm_factor imm hd) op
  exact insert_cap wz right hd (insert_cap wx left hd tl inner) outer

section Position
variable {i : Inst} {l h l' h' : PosExpr} {c d : C}

private theorem position_range (left : i.evalPos l' = i.evalPos l)
    (right : i.evalPos h' = i.evalPos h) (cell) :
    i.byteRange cell l' h' = i.byteRange cell l h := by
  unfold Inst.byteRange
  cases i.evalNom .cell cell with
  | none => rfl
  | some loc =>
    dsimp only [bind,Option.bind]
    rw [left]
    cases i.evalPos l with
    | none => rfl
    | some lo => dsimp only; rw [right]

private theorem position_flat {tid frame}
    (ends : endpoints c = some (l,h)) (out : rerange l' h' c = some d)
    (eq : ∀ cell, i.byteRange cell l' h' = i.byteRange cell l h) :
    denoteFlatCap p.wordWidth i tid frame d = denoteFlatCap p.wordWidth i tid frame c ∧
    (FlatSat p s.heap.raw i d ↔ FlatSat p s.heap.raw i c) := by
  cases c <;> cases ends <;> cases out
  case mem ty _ m =>
    cases m <;> cases ty <;> constructor
    all_goals first | rfl | (dsimp only [denoteFlatCap,FlatSat,Span]; rw [eq])
  all_goals constructor
  all_goals first | rfl | (dsimp only [denoteFlatCap,FlatSat]; rw [eq])

private theorem position_link {cur}
    (ends : endpoints c = some (l,h)) (out : rerange l' h' c = some d)
    (eq : ∀ cell, i.byteRange cell l' h' = i.byteRange cell l h)
    (lk : CapLinked p.wordWidth s.heap g.pools g.atoms i cur c) :
    CapLinked p.wordWidth s.heap g.pools g.atoms i cur d := by
  cases c <;> cases ends <;> cases out <;> first | exact True.intro | (rw [CapLinked,eq]; exact lk)

private theorem position_resource {w}
    (ends : endpoints c = some (l,h)) (out : rerange l' h' c = some d)
    (eq : ∀ cell, a.inst.byteRange cell l' h' = a.inst.byteRange cell l h)
    (vis : Resource p s g log t a c w) : Resource p s g log t a d w := by
  obtain ⟨de,fs⟩ := position_flat (s := s) (p := p) (tid := t.tid) (frame := t.frameId) ends out eq
  cases vis with
  | flat den sat lk ok =>
    refine .flat (de.trans den) (fs.mpr sat) (position_link ends out eq lk) ?_
    cases c <;> cases ends <;> cases out <;> first | exact True.intro | skip
    rename_i m
    cases m <;> exact ok
  | copy span copy rd elems =>
    cases ends; cases out
    exact .copy ⟨(eq _).trans span.1,span.2⟩ copy rd elems
  | own span copy elems op =>
    cases ends; cases out
    exact .own ⟨(eq _).trans span.1,span.2⟩ copy elems op
  | reclaimCopy den id get mode span copy elems seen disj =>
    cases ends; cases out
    exact .reclaimCopy (de.trans den) id get mode ⟨(eq _).trans span.1,span.2⟩ copy elems seen disj
  | reclaimOwn den id get mode span copy elems seen inner =>
    cases ends; cases out
    exact .reclaimOwn (de.trans den) id get mode ⟨(eq _).trans span.1,span.2⟩ copy elems seen inner
  | packCap => cases ends

private theorem position_closed {Γ : NomScope} {u v}
    (ends : endpoints c = some (l,h)) (out : rerange (replacePos u v l) (replacePos u v h) c = some d)
    (ch : Γ.closedPosExpr v = true) (cl : c.closedIn Γ = true) : d.closedIn Γ = true := by
  have move : ∀ cell, (Γ.memNom .cell cell && (Γ.closedPosExpr l && Γ.closedPosExpr h)) = true →
      (Γ.memNom .cell cell && (Γ.closedPosExpr (replacePos u v l) &&
        Γ.closedPosExpr (replacePos u v h))) = true := by
    intro cell ok
    obtain ⟨ce,ps⟩ := (Bool.and_eq_true _ _).mp ok
    obtain ⟨lo,hi⟩ := (Bool.and_eq_true _ _).mp ps
    exact (Bool.and_eq_true _ _).mpr ⟨ce,(Bool.and_eq_true _ _).mpr ⟨replaced ch lo,replaced ch hi⟩⟩
  cases c <;> cases ends <;> cases out <;> rw [CapTy.closedIn] at cl ⊢
  case base => exact move _ cl
  case pad | tagTok =>
    obtain ⟨r,m⟩ := (Bool.and_eq_true _ _).mp cl
    exact (Bool.and_eq_true _ _).mpr ⟨move _ r,m⟩
  case stackFrame =>
    obtain ⟨pr,q⟩ := (Bool.and_eq_true _ _).mp cl
    obtain ⟨r,k⟩ := (Bool.and_eq_true _ _).mp pr
    exact (Bool.and_eq_true _ _).mpr ⟨(Bool.and_eq_true _ _).mpr ⟨move _ r,k⟩,q⟩
  all_goals
    obtain ⟨pr,q⟩ := (Bool.and_eq_true _ _).mp cl
    obtain ⟨k,r⟩ := (Bool.and_eq_true _ _).mp pr
    exact (Bool.and_eq_true _ _).mpr ⟨(Bool.and_eq_true _ _).mpr ⟨k,move _ r⟩,q⟩

private theorem stack_reindex {k j cell depth size al prev post stk}
    (wf : CtxWf a.ctx)
    (take : a.ctx.take k = some (.stackFrame cell l h depth size al prev post,x))
    (bind : x.bindC j (.stackFrame cell l' h' depth size al prev post) = some y)
    (stack : StackMatches i a.ctx stk) : StackMatches i y stk := by
  have wx := Ctx.take_wf wf take
  refine ⟨?_,?_,?_⟩
  · intro r d v cap
    rcases from_bind wx bind cap with bad | old
    · cases bad
    exact stack.1 _ _ _ (from_take take old)
  · intro r c lo hi d n b u v cap
    rcases from_bind wx bind cap with eq | old
    · cases eq
      exact stack.2.1 _ _ _ _ _ _ _ _ _ (Ctx.take_inv take).1
    exact stack.2.1 _ _ _ _ _ _ _ _ _ (from_take take old)
  intro d loc n get
  obtain ⟨r,c,lo,hi,b,u,v,cap,cellEq⟩ := stack.2.2 d loc n get
  by_cases same : r = k
  · subst r
    cases Option.some.inj (cap.symm.trans (Ctx.take_inv take).1)
    exact ⟨_,_,_,_,_,_,_,Ctx.bindC_cap_same bind wx.floor,cellEq⟩
  have lt := (Ctx.cap_bounds cap).2
  rw [← Ctx.take_size take,← (Ctx.bindC_inv bind).1] at lt
  exact ⟨r,c,lo,hi,b,u,v,(Ctx.bindC_cap_ne bind (Nat.ne_of_lt lt)).trans
    ((Ctx.take_cap_ne take same).trans cap),cellEq⟩

private theorem cast_cap {k sym src dst} (act : Active p types s g g.log t a.toActivation)
    (edge : Verify.ghost env a.ctx (.castPosCap k sym src dst) = some y) :
    Local p types s g t a y t.regs t.deps := by
  obtain ⟨⟨u,v⟩,pr,rest⟩ := option_bind_some edge
  obtain ⟨eq,ch⟩ := cast_pair act pr
  obtain ⟨⟨c,x⟩,take,rest⟩ := option_bind_some rest
  obtain ⟨⟨lo,hi⟩,ends,rest⟩ := option_bind_some rest
  obtain ⟨d,out,bind⟩ := option_bind_some rest
  have range := position_range (replacePos_sound eq lo) (replacePos_sound eq hi)
  have old := (Ctx.take_inv take).1
  have cl := position_closed ends out ch (act.capsClosed _ _ old)
  have link := position_link (s := s) (g := g) ends out range (act.linked _ _ old)
  have convert : ∀ l w, Resource p s g l t a c w → Resource p s g l t a d w :=
    fun _ _ => position_resource ends out range
  have dec : Decidable (ordinary c) := by
    cases c <;> first | exact .isTrue True.intro | exact .isFalse id
  cases dec
  case isTrue ord =>
    have dstOrd : ordinary d := by
      cases c <;> cases ends <;> cases out <;> first | exact True.intro | exact ord
    exact exchange act take bind ord dstOrd cl link convert
  rename_i ord
  cases c <;> first | exact False.elim (ord True.intro) | cases ends
  cases out
  have wx := Ctx.take_wf act.context take
  have st := stack_reindex act.context take bind act.stack
  obtain ⟨_,_,tx⟩ := option_bind_some take
  cases tx
  obtain ⟨_,_,by'⟩ := option_bind_some bind
  cases by'
  refine ⟨.same rfl rfl,rfl,rfl,?_,?_⟩
  · intro r m f σ cap
    rcases from_bind wx bind cap with bad | old
    · cases bad
    exact from_take take old
  intro l next cur agree
  refine ⟨cur.func,agree,Ctx.bindC_wf wx bind,cur.valsClosed,?_,cur.realizes,cur.regsSat,?_,?_,st⟩
  · intro r c cap
    rcases from_bind wx bind cap with rfl | prior
    · exact cl
    exact cur.capsClosed _ _ (from_take take prior)
  · obtain ⟨_,_,hd,tl,op⟩ := extract_cap (a := a) (t := t) (s := s) (g := g) take cur.resources
    exact insert_cap wx bind (convert _ _ hd) tl op
  · intro r c cap
    rcases from_bind wx bind cap with rfl | prior
    · exact link
    exact cur.linked _ _ (from_take take prior)

end Position

section Shares
open ShareExpr

private theorem terms_mapped {i : Inst} {e : ShareExpr} {d} (res : i.evalShare e = some d) :
    e.terms.all (fun r => (i.shares.find? r.1).isSome) = true := by
  unfold Inst.evalShare at res
  split at res
  · contradiction
  rename_i v h
  clear res
  generalize e.terms = ts at h ⊢
  induction ts generalizing v with
  | nil => rfl
  | cons a xs ih =>
    obtain ⟨k,c⟩ := a
    change (match i.shares.find? k, _ with
      | some x, some rest => some (ShareExpr.addOptCoeff (some (c.mul x.toCoeff)) rest)
      | _, _ => none) = some v at h
    split at h
    · rename_i x r hx hr
      rw [List.all_cons,Bool.and_eq_true]
      exact ⟨by dsimp only; rw [hx]; rfl,ih r hr⟩
    contradiction

private theorem merge_all (f : Nat → Bool) (xs ys : List (Nat × PosDyadicCoeff)) :
    ((mergeTerms xs ys).all fun p => f p.1) =
      ((xs.all fun p => f p.1) && (ys.all fun p => f p.1)) := by
  induction xs generalizing ys with
  | nil => rfl
  | cons a xs ih =>
    obtain ⟨k,c⟩ := a
    induction ys with
    | nil => rw [mergeTerms_nil_right,List.all_nil,Bool.and_true]
    | cons b ys jh =>
      obtain ⟨z,d⟩ := b
      change ((mergeTermsAux (mergeTerms xs) k c xs ((z,d)::ys)).all fun p => f p.1) = _
      unfold mergeTermsAux
      split
      · rw [List.all_cons,ih,List.all_cons,List.all_cons,Bool.and_assoc]
      · split
        · change (f z && ((mergeTerms ((k,c)::xs) ys).all fun p => f p.1)) = _
          rw [jh,List.all_cons,List.all_cons,Bool.and_left_comm (f z)]
        · rename_i h j
          have same := Nat.le_antisymm (Nat.le_of_not_gt j) (Nat.le_of_not_gt h)
          subst z
          rw [List.all_cons,ih,List.all_cons,List.all_cons]
          dsimp only
          cases f k <;> rfl

variable {q q₁ q₂ : ShareExpr} {i : Inst}

private theorem sum_all (eq : q₁.add? q₂ = some q) (f : Nat → Bool) :
    (q.terms.all fun p => f p.1) = ((q₁.terms.all fun p => f p.1) &&
      (q₂.terms.all fun p => f p.1)) := by
  unfold ShareExpr.add? at eq
  split at eq
  · contradiction
  cases eq
  exact merge_all f _ _

private def known (i : Inst) (e : ShareExpr) :=
  e.terms.all (fun r => (i.shares.find? r.1).isSome) = true

private theorem as_eval (ok : known i q) :
    i.evalShare q = q.eval (fun v => (i.shares.find? v).getD .one) := by
  apply Inst.evalShare_eq
  intro v mem
  unfold known at ok
  unfold mentions at mem
  generalize q.terms = ts at ok mem
  induction ts with
  | nil => cases mem
  | cons a xs ih =>
    rw [List.all_cons,Bool.and_eq_true] at ok
    rw [List.any_cons,Bool.or_eq_true] at mem
    rcases mem with eq | tl
    · have h := ok.1
      rw [of_decide_eq_true eq] at h
      cases hv : i.shares.find? v with
      | none => rw [hv] at h; cases h
      | some d => rfl
    exact ih ok.2 tl

private theorem eval_sum (eq : q₁.add? q₂ = some q) (ok : known i q) :
    i.evalShare q = (i.evalShare q₁ >>= fun a => i.evalShare q₂ >>= fun b => a.add? b) := by
  have h := ok
  unfold known at h
  rw [sum_all eq (fun v => (i.shares.find? v).isSome),Bool.and_eq_true] at h
  rw [as_eval ok,ShareExpr.eval_add? eq,← as_eval (i := i) (q := q₁) h.1]
  cases i.evalShare q₁ with
  | none => rfl
  | some x =>
    dsimp only [bind,Option.bind]
    rw [as_eval (i := i) (q := q₂) h.2]

private def Additive (F : ShareExpr → Option WorldPerm) :=
  ∀ ⦃a b d : ShareExpr⦄, a.add? b = some d → ∀ w,
    F d = some w ↔ ∃ x y, F a = some x ∧ F b = some y ∧ PCM.op x y = some w

private theorem zero_additive {F} (zero : ∀ q, F q = some WorldPerm.empty) : Additive F := by
  intro a b d _ w
  rw [zero,zero,zero]
  constructor
  · intro eq
    cases eq
    exact ⟨_,_,rfl,rfl,PCM.op_unit_left _⟩
  rintro ⟨_,_,hx,hy,op⟩
  cases hx; cases hy
  exact (PCM.op_unit_left WorldPerm.empty).symm.trans op

private theorem paid {F} (f : PosDyadic → WorldPerm) (key : Key) (m : PosDyadic → Perm)
    (formula : ∀ q, F q = (i.evalShare q).map f)
    (atKey : ∀ d, (f d).lookup key = m d)
    (failed : ∀ a b : PosDyadic, a.add? b = none → PCM.op (m a) (m b) = none)
    (combine : ∀ {a b d : PosDyadic}, a.add? b = some d → PCM.op (f a) (f b) = some (f d)) :
    Additive F := by
  intro a b d sum w
  rw [formula,formula,formula]
  constructor
  · intro h
    cases hd : i.evalShare d with
    | none => rw [hd] at h; cases h
    | some z =>
      rw [hd] at h
      cases h
      rw [eval_sum sum (terms_mapped hd)] at hd
      obtain ⟨u,hu,rest⟩ := option_bind_some hd
      obtain ⟨v,hv,add⟩ := option_bind_some rest
      exact ⟨_,_,congrArg (Option.map f) hu,congrArg (Option.map f) hv,combine add⟩
  rintro ⟨x,y,hx,hy,op⟩
  cases hu : i.evalShare a with
  | none => rw [hu] at hx; cases hx
  | some u =>
    cases hv : i.evalShare b with
    | none => rw [hv] at hy; cases hy
    | some v =>
      rw [hu] at hx
      rw [hv] at hy
      cases hx; cases hy
      have ok : known i d := by
        unfold known
        rw [sum_all sum (fun n => (i.shares.find? n).isSome),terms_mapped hu,terms_mapped hv]
        rfl
      rw [eval_sum sum ok,hu,Option.bind_eq_bind,Option.bind_some,hv,Option.bind_some]
      cases add : u.add? v with
      | none =>
        have k := SortedFinMap.op_lookup op key
        rw [atKey,atKey,failed _ _ add] at k
        cases k
      | some z => exact (combine add).symm.trans op

private theorem shares_fail (u v : PosDyadic) (eq : u.add? v = none) :
    PCM.op (Perm.share u) (.share v) = none := congrArg (Option.map Perm.share) eq

private theorem paid_range {F} (loc lo hi : Nat) (lt : lo < hi)
    (h : ∀ q, F q = (i.evalShare q).map fun d => WorldPerm.slotRange loc lo hi (.share d)) :
    Additive F :=
  paid _ (.slot loc lo) Perm.share h
    (fun _ => SortedFinMap.lookup_range_in _ _ (Nat.le_refl _) lt _) shares_fail
    (WorldPerm.slotRange_share_split loc lo hi)

private theorem read_additive (i : Inst) (r : ByteRange) (le : r.lo ≤ r.hi) :
    Additive (fun q => r.readWorld i (.share q)) := by
  rcases Nat.lt_or_eq_of_le le with lt | eq
  · apply paid_range (i := i) r.loc r.lo r.hi lt
    intro q
    have ne : ¬ (r.lo == r.hi) = true := fun h => Nat.ne_of_lt lt (Nat.beq_eq.mp h)
    rw [ByteRange.readWorld,ite_eq_right ne,Inst.readMode]
    cases i.evalShare q <;> rfl
  · apply zero_additive
    intro q
    rw [ByteRange.readWorld,eq,nat_beq_self]
    rfl

private inductive Family where
  | mem (ty : E) (c : Nat) (l h : PosExpr)
  | pad (c : Nat) (l h : PosExpr)
  | tag (ty j c : Nat) (l h : PosExpr) (o n : Nat)
  | pool (r : PoolRef) (mode : PoolMode)
  | atom (ty : AtomicTy PoolRef) (c : Nat) (l h : PosExpr)
  | token (oid tag : Nat) (send : Bool)

private def Family.cap (f : Family) (q : ShareExpr) : C :=
  match f with
  | .mem ty c l h => .mem ty c l h (.read (.share q))
  | .pad c l h => .pad c l h (.read (.share q))
  | .tag ty j c l h o n => .tagTok ty j c l h o n (.read (.share q))
  | .pool r mode => .poolCap r (.share q) mode
  | .atom ty c l h => .atomic ty c l h q
  | .token oid idx send => .opaque oid idx q send

private theorem as_family {c} (sh : Verify.share c = some q) : ∃ f : Family, c = f.cap q := by
  cases c <;> try cases sh
  case mem ty c l h m =>
    cases m with
    | uninit => cases sh
    | read rp => cases rp <;> cases sh; exact ⟨.mem ty c l h,rfl⟩
  case pad c l h m =>
    cases m with
    | uninit => cases sh
    | read rp => cases rp <;> cases sh; exact ⟨.pad c l h,rfl⟩
  case tagTok ty j c l h o n m =>
    cases m with
    | uninit => cases sh
    | read rp => cases rp <;> cases sh; exact ⟨.tag ty j c l h o n,rfl⟩
  case poolCap r rp mode => cases rp <;> cases sh; exact ⟨.pool r mode,rfl⟩
  case atomic.refl ty c l h => exact ⟨.atom ty c l h,rfl⟩
  case opaque.refl oid tag send => exact ⟨.token oid tag send,rfl⟩

private theorem Family.reshare (f : Family) (a b) : reshare a (f.cap b) = some (f.cap a) := by
  cases f <;> rfl

private theorem Family.ord (f : Family) (q) : ordinary (f.cap q) := by
  cases f <;> exact True.intro

private theorem Family.link (f : Family) (q q') :
    CapLinked p.wordWidth s.heap g.pools g.atoms a.inst t.curView (f.cap q) →
    CapLinked p.wordWidth s.heap g.pools g.atoms a.inst t.curView (f.cap q') := by
  cases f <;> exact id

private theorem one_pair (sum : q₁.add? q₂ = some q) : q₁ ≠ .one ∨ q₂ ≠ .one := by
  by_cases eq : q₁ = .one
  · right
    intro eq'
    subst q₁; subst q₂
    cases sum
  exact .inl eq

private def Family.cart (p : Prog) : Family → Prop
  | .mem ty .. => ty.isCopy p.schema p.packs = true
  | _ => True

private theorem Family.copy_valid {f : Family} {Γ}
    (idx : index p = some env) (valid : validC env Γ (f.cap q) = true) (ne : q ≠ .one) :
    f.cart p := by
  cases f <;> try exact True.intro
  have allowed := ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp valid).2).2
  rw [← (index_sound idx).prog]
  rcases (Bool.or_eq_true _ _).mp allowed with eq | copy
  · have eq := of_decide_eq_true eq
    cases eq
    exact False.elim (ne rfl)
  exact copy

private theorem Family.copy_vis {f : Family} {w}
    (vis : Resource p s g log t a (f.cap q) w) (ne : q ≠ .one) : f.cart p := by
  cases f <;> try exact True.intro
  cases vis with
  | flat _ sat => cases sat
  | copy _ copy => exact copy
  | own => exact False.elim (ne rfl)

private theorem flat_model {f : Family} {w}
    (vis : Resource p s g log t a (f.cap q) w)
    (other : ∀ ty c l h, f ≠ .mem ty c l h) :
    let F := fun r => denoteFlatCap p.wordWidth a.inst t.tid t.frameId (f.cap r)
    F q = some w ∧ (∀ r u, Resource p s g log t a (f.cap r) u ↔ F r = some u) := by
  cases f with
  | mem => exact False.elim (other _ _ _ _ rfl)
  | _ =>
    cases vis with
    | flat den sat lk =>
      refine ⟨den,fun r u => ⟨?_,?_⟩⟩
      · intro cap
        cases cap with | flat hd => exact hd
      intro hd
      refine .flat hd ?_ lk True.intro
      first
      | exact sat
      | exact fun st => False.elim (by cases (sat st).1)
      | obtain ⟨x,cl,b,br,blk,alive,le,bnd,layout,al,arm,nunit,disc,ok⟩ := sat
        refine ⟨x,cl,b,br,blk,alive,le,bnd,layout,al,arm,nunit,disc,.inr ?_⟩
        exact ok.resolve_left (by intro bad; cases bad)

private theorem flat_additive {f : Family} {w} {tid frame}
    (den : denoteFlatCap p.wordWidth i tid frame (f.cap q) = some w)
    (other : ∀ ty c l h, f ≠ .mem ty c l h) :
    Additive (fun r => denoteFlatCap p.wordWidth i tid frame (f.cap r)) := by
  cases f with
  | mem => exact False.elim (other _ _ _ _ rfl)
  | token oid idx send =>
    apply paid (i := i) (fun d => .opaquePerm oid idx (.share d)) (.opaqueCap oid idx)
      Perm.share _ (fun d => SortedFinMap.lookup_singleton_eq _ _) shares_fail
      (WorldPerm.opaque_share_split oid idx)
    intro q
    dsimp only [Family.cap,denoteFlatCap]
    cases i.evalShare q <;> rfl
  | pool r mode =>
    obtain ⟨pid,get,_⟩ := option_bind_some den
    apply paid (i := i) (fun d => .poolCapPerm pid (.share d)) (.poolCap pid)
      Perm.share _ (fun d => SortedFinMap.lookup_singleton_eq _ _) shares_fail
      (WorldPerm.poolCap_share_split pid)
    intro q
    dsimp only [Family.cap,denoteFlatCap,Inst.readMode]
    rw [get]
    cases i.evalShare q <;> rfl
  | pad c l h =>
    obtain ⟨r,get,_⟩ := option_bind_some den
    have le : r.lo ≤ r.hi := by
      unfold Inst.byteRange at get
      obtain ⟨_,_,u⟩ := option_bind_some get
      obtain ⟨_,_,u⟩ := option_bind_some u
      obtain ⟨_,_,u⟩ := option_bind_some u
      obtain ⟨_,test,out⟩ := option_bind_some u
      cases out
      exact passed test
    intro x y z sum total
    dsimp only [Family.cap,denoteFlatCap]
    rw [get]
    exact read_additive i r le sum total
  | tag ty j c l h o n =>
    obtain ⟨r,get,h⟩ := option_bind_some den
    obtain ⟨u,test,_⟩ := option_bind_some h
    cases u
    by_cases zero : n = 0
    · subst n
      apply zero_additive
      intro q
      dsimp only [Family.cap,denoteFlatCap]
      rw [get]
      dsimp only [bind,Option.bind]
      rw [test]
      rfl
    apply paid_range (i := i) r.loc (r.lo+o) (r.lo+o+n)
      (Nat.lt_add_of_pos_right (Nat.pos_of_ne_zero zero))
    intro q
    dsimp only [Family.cap,denoteFlatCap]
    rw [get]
    dsimp only [bind,Option.bind]
    rw [test]
    dsimp only
    rw [ite_eq_right (show ¬(n == 0) = true from fun h => zero (Nat.beq_eq.mp h))]
    dsimp only [Inst.flatMode,Inst.readMode]
    cases i.evalShare q <;> rfl
  | atom ty c l h =>
    obtain ⟨r,get,h⟩ := option_bind_some den
    obtain ⟨u,test,_⟩ := option_bind_some h
    cases u
    let obj := (r.lo,(ty.byteWidth p.wordWidth))
    have lt : r.lo < r.hi := by
      rw [← Nat.beq_eq.mp (passed test)]
      apply Nat.lt_add_of_pos_right
      cases ty with
      | scalar w => exact w.byteWidth_pos
      | ptr => exact p.wordWidth.byteWidth_pos
      | _ => exact Nat.zero_lt_succ _
    refine paid (i := i) (fun d => r.world (.atomic d obj)) (.slot r.loc r.lo)
      (fun d => .atomic d obj) ?_
      (fun _ => SortedFinMap.lookup_range_in _ _ (Nat.le_refl _) lt _) ?_
      (WorldPerm.atomic_share_split _ _ _ _)
    · intro q
      dsimp only [Family.cap,denoteFlatCap]
      rw [get]
      dsimp only [bind,Option.bind]
      rw [test]
      cases i.evalShare q <;> rfl
    · intro a b bad
      change Perm.op _ _ = _
      rw [Perm.op,ite_eq_left rfl,bad]; rfl

private theorem model {f : Family} {w} (cart : f.cart p)
    (vis : Resource p s g log t a (f.cap q) w) :
    ∃ F, Additive F ∧ F q = some w ∧
      ∀ r u, Resource p s g log t a (f.cap r) u ↔ F r = some u := by
  cases f with
  | mem ty c l h =>
    cases vis with
    | flat _ sat => cases sat
    | own _ lin => exact False.elim (Bool.noConfusion (lin.symm.trans cart))
    | copy span copy rd elems =>
      obtain ⟨_,_,_,le,_⟩ := span.2.2.1
      refine ⟨_,read_additive _ _ le,rd,fun r u => ⟨?_,fun h => .copy span copy h elems⟩⟩
      intro cap
      cases cap with
      | flat _ sat => cases sat
      | own _ lin => exact False.elim (Bool.noConfusion (lin.symm.trans copy))
      | copy sp _ get =>
        cases Option.some.inj (sp.1.symm.trans span.1)
        exact get
  | _ =>
    have other := flat_model vis (by intros; intro eq; cases eq)
    exact ⟨_,flat_additive other.1 (by intros; intro eq; cases eq),other⟩

private theorem Family.closed {Γ : NomScope} (f : Family) (sum : q₁.add? q₂ = some q)
    (cl : (f.cap q₁).closedIn Γ = true) (cr : (f.cap q₂).closedIn Γ = true) :
    (f.cap q).closedIn Γ = true := by
  have add : q₁.varsIn Γ.shares = true → q₂.varsIn Γ.shares = true → q.varsIn Γ.shares = true := by
    unfold varsIn
    intro l r
    rw [sum_all sum (fun k => Γ.shares.any fun j => decide (k = j)),l,r]
    rfl
  cases f <;> first | exact add cl cr | skip
  all_goals
    obtain ⟨static,left⟩ := (Bool.and_eq_true _ _).mp cl
    exact (Bool.and_eq_true _ _).mpr ⟨static,add left ((Bool.and_eq_true _ _).mp cr).2⟩

private theorem split_cap {k j n} (idx : index p = some env)
    (act : Active p types s g g.log t a.toActivation)
    (edge : Verify.ghost env a.ctx (.splitCap k j n q₁ q₂) = some y) :
    Local p types s g t a y t.regs t.deps := by
  obtain ⟨⟨c,x⟩,take,rest⟩ := option_bind_some edge
  obtain ⟨d,sh,rest⟩ := option_bind_some rest
  obtain ⟨f,rfl⟩ := as_family sh
  obtain ⟨_,test,rest⟩ := option_bind_some rest
  have sum : q₁.add? q₂ = some d := of_decide_eq_true (passed test)
  obtain ⟨_,left,rest⟩ := option_bind_some rest
  obtain ⟨_,right,rest⟩ := option_bind_some rest
  rw [f.reshare] at left right
  cases left; cases right
  obtain ⟨_,valid,both⟩ := option_bind_some rest
  obtain ⟨vl,vr⟩ := (Bool.and_eq_true _ _).mp (passed valid)
  have cart : f.cart p := (one_pair sum).elim (f.copy_valid idx vl) (f.copy_valid idx vr)
  change (x.bindC j (f.cap q₁) >>= fun z => z.bindC n (f.cap q₂) >>= fun u => some u) = some y at both
  obtain ⟨z,left,rest⟩ := option_bind_some both
  obtain ⟨_,right,out⟩ := option_bind_some rest
  cases out
  have wx := Ctx.take_wf act.context take
  have wz := Ctx.bindC_wf wx left
  have edit := EditOk.take take (f.ord _)
  have lk := act.linked _ _ (Ctx.take_inv take).1
  refine local_caps ((edit.trans (.bind wx left (f.ord _))).trans (.bind wz right (f.ord _))) ?_ ?_ ?_
  · intro j c cap
    rw [edit.names] at vl vr
    rcases from_bind wz right cap with rfl | old
    · exact ((Bool.and_eq_true _ _).mp vr).1
    rcases from_bind wx left old with rfl | old
    · exact ((Bool.and_eq_true _ _).mp vl).1
    exact act.capsClosed _ _ (from_take take old)
  · intro j c cap
    rcases from_bind wz right cap with rfl | old
    · exact f.link _ _ lk
    rcases from_bind wx left old with rfl | old
    · exact f.link _ _ lk
    exact act.linked _ _ (from_take take old)
  intro l cur
  obtain ⟨_,_,hd,tl,op⟩ := extract_cap (a := a) (t := t) (s := s) (g := g) take cur.resources
  obtain ⟨_,add,val,iff⟩ := model cart hd
  obtain ⟨_,_,v₁,v₂,join⟩ := (add sum _).mp val
  rw [PCM.op_comm] at join
  obtain ⟨_,part,whole⟩ := PCM.op_assoc_right join op
  exact insert_cap wz right ((iff _ _).mpr v₂)
    (insert_cap wx left ((iff _ _).mpr v₁) tl part) whole

private theorem join_cap {k j n}
    (act : Active p types s g g.log t a.toActivation)
    (edge : Verify.ghost env a.ctx (.joinCap k j n) = some y) :
    Local p types s g t a y t.regs t.deps := by
  obtain ⟨⟨c,x⟩,take,rest⟩ := option_bind_some edge
  obtain ⟨⟨u,z⟩,next,rest⟩ := option_bind_some rest
  obtain ⟨a₁,_,rest⟩ := option_bind_some rest
  obtain ⟨a₂,sh,rest⟩ := option_bind_some rest
  obtain ⟨f,rfl⟩ := as_family sh
  obtain ⟨_,test,rest⟩ := option_bind_some rest
  have eq := of_decide_eq_true (passed test)
  rw [f.reshare] at eq
  cases eq
  obtain ⟨d,sum,rest⟩ := option_bind_some rest
  obtain ⟨_,out,bind⟩ := option_bind_some rest
  rw [f.reshare] at out
  cases out
  have edit := (EditOk.take take (f.ord _)).trans (EditOk.take next (f.ord _))
  have wf := edit.wf act.context
  have left := (Ctx.take_inv take).1
  have right := from_take take (Ctx.take_inv next).1
  refine local_caps (edit.trans (.bind wf bind (f.ord _))) ?_ ?_ ?_
  · intro i c cap
    rcases from_bind wf bind cap with rfl | old
    · exact f.closed sum (act.capsClosed _ _ left) (act.capsClosed _ _ right)
    exact act.capsClosed _ _ (from_take take (from_take next old))
  · intro i c cap
    rcases from_bind wf bind cap with rfl | old
    · exact f.link _ _ (act.linked _ _ left)
    exact act.linked _ _ (from_take take (from_take next old))
  intro l cur
  obtain ⟨_,_,v₁,tl,op⟩ := extract_cap (a := a) (t := t) (s := s) (g := g) take cur.resources
  obtain ⟨_,_,v₂,tl',part⟩ := extract_cap next tl
  obtain ⟨_,join,whole⟩ := PCM.op_assoc_left part op
  have cart := (one_pair sum).elim (Family.copy_vis v₁) (Family.copy_vis v₂)
  obtain ⟨_,add,val,iff⟩ := model cart v₁
  exact insert_cap wf bind ((iff _ _).mpr ((add sum _).mpr
    ⟨_,_,val,(iff _ _).mp v₂,join⟩)) tl' whole

end Shares

section Horizontal

variable {i : Inst} {c : CellVar} {l m h : PosExpr} {loc lo mid hi n : Nat}
    {ty : E} {u : ElemTy Nat} {heap : RawHeap} {w w₁ w₂ : WorldPerm}

private theorem schema_ok (idx : index p = some env) (ok : verifyProg p = .ok ()) :
    schemaOK env = true := by
  unfold verifyProg at ok
  rw [idx] at ok
  cases sc : schemaOK env with
  | true => rfl
  | false =>
    dsimp only at ok
    rw [sc] at ok
    cases ok

private theorem stride_aligned {al} (idx : index p = some env) (sc : schemaOK env = true)
    (align : u.align? p.wordWidth p.schema = some al) (size : u.byteSize? p.wordWidth p.schema = some n) : al ∣ n := by
  cases u with
  | bits b a =>
    cases a <;> cases align <;> cases size
    · exact Nat.dvd_refl _
    exact Nat.one_dvd _
  | pack => cases align; cases size; exact Nat.dvd_mul_left _ _
  | data k ps =>
    rw [ElemTy.align?,← index_layouts idx] at align
    rw [ElemTy.byteSize?,← index_layouts idx] at size
    cases look : env.layouts.get k with
    | none => rw [look] at align; cases align
    | some cl =>
      rw [look] at align size
      cases align; cases size
      have ok := Static.layout_of_get idx sc look
      have part := ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp ok).1).1
      exact Nat.dvd_of_mod_eq_zero (Nat.beq_eq.mp ((Bool.and_eq_true _ _).mp part).2)

private theorem size_resolved (res : resolveElem i.poolId ty = some u) :
    u.byteSize? p.wordWidth p.schema = ty.byteSize? p.wordWidth p.schema := by
  cases ty with
  | bits => cases res; rfl
  | _ =>
    obtain ⟨_,_,eq⟩ := option_bind_some res
    cases eq; rfl

private theorem mk_range (cell : i.evalNom .cell c = some loc) (left : i.evalPos l = some lo)
    (right : i.evalPos h = some hi) (le : lo ≤ hi) :
    i.byteRange c l h = some ⟨loc,lo,hi⟩ := by
  unfold Inst.byteRange
  rw [cell,Option.bind_eq_bind,Option.bind_some,left,Option.bind_some,right,Option.bind_some]
  rw [guard,ite_eq_left le]; rfl

private structure Cut (i : Inst) (l m h : PosExpr) (n : Nat) (lo mid hi : Nat) : Prop where
  left : i.evalPos l = some lo
  center : i.evalPos m = some mid
  right : i.evalPos h = some hi
  low : lo ≤ mid
  high : mid ≤ hi
  dividesLeft : n ∣ mid - lo
  dividesRight : n ∣ hi - mid

private theorem from_lengths {x : Ctx} {r j}
    (vals : ∀ k v, x.val k = some v →
      ∃ z, ConcValSat p heap g.pools log i v z)
    (part : partition x n l h r j = some m) :
    ∃ lo mid hi, Cut i l m h n lo mid hi := by
  obtain ⟨v,val,rest⟩ := option_bind_some part
  cases v <;> try cases rest
  obtain ⟨_,guard,out⟩ := option_bind_some rest
  cases out
  obtain ⟨fst,snd⟩ := (Bool.and_eq_true _ _).mp (passed guard)
  obtain ⟨sz,same⟩ := (Bool.and_eq_true _ _).mp fst
  cases of_decide_eq_true same
  cases Nat.beq_eq.mp sz
  obtain ⟨x,hx⟩ := vals _ _ val
  obtain ⟨y,hy⟩ := vals _ _ (of_decide_eq_true snd)
  cases x <;> try contradiction
  cases y <;> try contradiction
  obtain ⟨lo,left,center,_⟩ := hx
  obtain ⟨mid,get,right,_⟩ := hy
  cases Option.some.inj (center.symm.trans get)
  exact ⟨_,_,_,left,center,right,Nat.le_add_right _ _,Nat.le_add_right _ _,
    by rw [Nat.add_sub_cancel_left]; exact Nat.dvd_mul_right _ _,
    by rw [Nat.add_sub_cancel_left]; exact Nat.dvd_mul_right _ _⟩

private theorem span_cut (idx : index p = some env) (sc : schemaOK env = true)
    (size : ty.byteSize? p.wordWidth p.schema = some n)
    (cut : Cut i l m h n lo mid hi) {r} (span : Span p heap i ty c l h r u) :
    r.lo = lo ∧ r.hi = hi ∧ Span p heap i ty c l m ⟨r.loc,lo,mid⟩ u ∧
      Span p heap i ty c m h ⟨r.loc,mid,hi⟩ u := by
  obtain ⟨k,b,e⟩ := r
  obtain ⟨br,res,⟨block,get,alive,_,bound⟩,al,sz,align,⟨b',blk,pos,eq⟩,bytes,hpos,_⟩ := span
  obtain ⟨cell,left,right⟩ := byteRange_inv br
  cases Option.some.inj (get.symm.trans blk)
  have hlo := Option.some.inj (left.symm.trans cut.left)
  have hhi := Option.some.inj (right.symm.trans cut.right)
  subst lo; subst hi
  cases Option.some.inj (bytes.symm.trans ((size_resolved res).trans size))
  have dv := Nat.dvd_trans (stride_aligned idx sc align bytes) cut.dividesLeft
  have al' := Nat.dvd_add (Nat.dvd_of_mod_eq_zero eq) dv
  dsimp only at al'
  rw [Nat.add_assoc,Nat.add_sub_of_le cut.low] at al'
  exact ⟨rfl,rfl,⟨mk_range cell left cut.center cut.low,res,
    ⟨_,get,fun lt => alive (Nat.lt_of_lt_of_le lt cut.high),cut.low,Nat.le_trans cut.high bound⟩,
    al,_,align,⟨_,get,pos,eq⟩,bytes,hpos,Nat.mod_eq_zero_of_dvd cut.dividesLeft⟩,
    mk_range cell cut.center right cut.high,res,
    ⟨_,get,fun lt => alive (Nat.lt_of_le_of_lt cut.low lt),cut.high,bound⟩,
    al,_,align,⟨_,get,pos,Nat.mod_eq_zero_of_dvd al'⟩,bytes,hpos,Nat.mod_eq_zero_of_dvd cut.dividesRight⟩

private theorem adjacent {k b e k' b' e'}
    (br : i.byteRange c l m = some ⟨k,b,e⟩) (br' : i.byteRange c m h = some ⟨k',b',e'⟩) :
    k = k' ∧ e = b' := by
  obtain ⟨cell,_,md⟩ := byteRange_inv br
  obtain ⟨cell',md',_⟩ := byteRange_inv br'
  exact ⟨Option.some.inj (cell.symm.trans cell'),Option.some.inj (md.symm.trans md')⟩

private theorem join_live
    (a : ByteRange.live ⟨loc,lo,mid⟩ heap) (b : ByteRange.live ⟨loc,mid,hi⟩ heap) :
    ByteRange.live ⟨loc,lo,hi⟩ heap := by
  obtain ⟨x,gx,ax,lx,_⟩ := a
  obtain ⟨y,gy,ay,ly,bd⟩ := b
  cases Option.some.inj (gx.symm.trans gy)
  refine ⟨_,gx,?_,Nat.le_trans lx ly,bd⟩
  intro lt
  rcases Nat.lt_or_eq_of_le lx with less | eq
  · exact ax less
  exact ay (Nat.lt_of_le_of_lt (Nat.le_of_eq eq.symm) lt)

private theorem join_span
    (a : Span p heap i ty c l m ⟨loc,lo,mid⟩ u) (b : Span p heap i ty c m h ⟨loc,mid,hi⟩ u) :
    Span p heap i ty c l h ⟨loc,lo,hi⟩ u := by
  obtain ⟨br,res,r,al,sz,align,ok,size,pos,div⟩ := a
  obtain ⟨br',_,r',_,_,_,_,size',_,div'⟩ := b
  cases Option.some.inj (size.symm.trans size')
  have live := join_live r r'
  obtain ⟨cell,left,_⟩ := byteRange_inv br
  obtain ⟨_,_,right⟩ := byteRange_inv br'
  obtain ⟨_,_,_,low,_⟩ := r
  obtain ⟨_,_,_,high,_⟩ := r'
  refine ⟨mk_range cell left right (Nat.le_trans low high),res,live,_,_,align,ok,size,pos,?_⟩
  have sum := Nat.dvd_add (Nat.dvd_of_mod_eq_zero div') (Nat.dvd_of_mod_eq_zero div)
  rw [← Nat.add_sub_assoc low,Nat.sub_add_cancel high] at sum
  exact Nat.mod_eq_zero_of_dvd sum

private theorem interchange {a b c d x y : WorldPerm}
    (ab : PCM.op a b = some x) (cd : PCM.op c d = some y) (xy : PCM.op x y = some w) :
    ∃ r s, PCM.op a c = some r ∧ PCM.op b d = some s ∧ PCM.op r s = some w := by
  obtain ⟨_,by',out⟩ := PCM.op_assoc_right ab xy
  obtain ⟨_,bd,cbd⟩ := PCM.op_assoc_swap cd by'
  obtain ⟨_,ac,res⟩ := PCM.op_assoc_left cbd out
  exact ⟨_,_,ac,bd,res⟩

private theorem empty_left (op : PCM.op w₁ w₂ = some WorldPerm.empty) : w₁ = .empty := by
  apply SortedFinMap.ext
  intro k
  have e := SortedFinMap.op_lookup op k
  change PCM.op _ _ = some Perm.empty at e
  cases l : w₁.lookup k <;> rw [l] at e
  · rfl
  · rw [Perm.exclusive_uninit _ _ e] at e
    cases e
  · obtain ⟨_,bad⟩ := perm_op_share_left e
    cases bad
  · obtain ⟨_,bad⟩ := perm_op_atomic_left e
    cases bad
  · cases perm_op_imm_left e

private theorem split_range {heap pools atoms R tid frame v ex r}
    (vis : ElemRangeVisible p heap pools atoms log R tid frame v ex r u w)
    (size : u.byteSize? p.wordWidth p.schema = some n) :
    ∀ mid, r.lo ≤ mid → mid ≤ r.hi → n ∣ mid - r.lo →
      ∃ x y, PCM.op x y = some w ∧
        ElemRangeVisible p heap pools atoms log R tid frame v ex ⟨r.loc,r.lo,mid⟩ u x ∧
        ElemRangeVisible p heap pools atoms log R tid frame v ex ⟨r.loc,mid,r.hi⟩ u y := by
  intro mid low high div
  generalize eq : mid - r.lo = fuel
  induction fuel using Nat.strongRecOn generalizing r w with
  | ind fuel ih =>
    rcases Nat.eq_or_lt_of_le low with same | lt
    · subst mid
      exact ⟨.empty,_,PCM.op_unit_left _,.nil,vis⟩
    cases vis with
    | nil => exact False.elim (Nat.not_lt_of_ge high lt)
    | @cons _ k off hi _ sz x y _ bytes pos elem rest op =>
      cases Option.some.inj (size.symm.trans bytes)
      have step := Nat.le_of_dvd (Nat.sub_pos_of_lt lt) div
      have le : off + n ≤ mid := by
        have h := Nat.add_le_add_left step off
        exact Nat.le_trans h (Nat.le_of_eq (Nat.add_sub_of_le low))
      have sub : n ∣ mid - (off+n) := by
        rw [Nat.sub_add_eq]; exact Nat.dvd_sub div (Nat.dvd_refl _)
      have dec : mid - (off+n) < fuel := by
        rw [← eq,Nat.sub_add_eq]
        exact Nat.sub_lt (Nat.sub_pos_of_lt lt) pos
      obtain ⟨_,_,inner,pre,post⟩ := ih _ dec rest le high sub rfl
      obtain ⟨_,part,whole⟩ := PCM.op_assoc_left inner op
      exact ⟨_,_,whole,.cons size pos elem pre part,post⟩

private theorem join_range {heap pools atoms R tid frame v ex}
    (first : ElemRangeVisible p heap pools atoms log R tid frame v ex ⟨loc,lo,mid⟩ u w₁)
    (second : ElemRangeVisible p heap pools atoms log R tid frame v ex ⟨loc,mid,hi⟩ u w₂)
    (op : PCM.op w₁ w₂ = some w) :
    ElemRangeVisible p heap pools atoms log R tid frame v ex ⟨loc,lo,hi⟩ u w := by
  generalize eq : mid - lo = fuel
  induction fuel using Nat.strongRecOn generalizing lo w₁ w with
  | ind fuel ih =>
    cases first with
    | nil =>
      cases Option.some.inj ((PCM.op_unit_left w₂).symm.trans op)
      exact second
    | @cons _ _ _ _ _ n _ _ _ sz pos elem rest part =>
      have le : lo+n ≤ mid := (vacant rest).1
      have dec : mid - (lo+n) < fuel := by
        rw [← eq,Nat.sub_add_eq]
        exact Nat.sub_lt (Nat.sub_pos_of_lt (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right pos) le)) pos
      obtain ⟨_,tail,whole⟩ := PCM.op_assoc_right part op
      exact .cons sz pos elem (ih _ dec rest tail rfl) whole

private def footprint (mk : Nat → Nat → Perm → WorldPerm) (q : Option Perm) (x y : Nat) :=
  if x == y then some WorldPerm.empty else q.map (mk x y)

private theorem footprint_law {mk : Nat → Nat → Perm → WorldPerm} (q : Option Perm)
    (low : lo ≤ mid) (high : mid ≤ hi)
    (op : ∀ r, PCM.op (mk lo mid r) (mk mid hi r) = some (mk lo hi r)) :
    footprint mk q lo hi = some w ↔
      ∃ x y, footprint mk q lo mid = some x ∧ footprint mk q mid hi = some y ∧ PCM.op x y = some w := by
  rcases Nat.eq_or_lt_of_le low with rfl | lt
  · have empty : footprint mk q lo lo = some .empty := by
      rw [footprint,nat_beq_self]; rfl
    rw [empty]
    constructor
    · intro h
      exact ⟨_,_,rfl,h,PCM.op_unit_left _⟩
    rintro ⟨_,_,hx,hy,hw⟩
    cases hx
    cases Option.some.inj (hw.symm.trans (PCM.op_unit_left _))
    exact hy
  rcases Nat.eq_or_lt_of_le high with rfl | gt
  · have empty : footprint mk q mid mid = some .empty := by
      rw [footprint,nat_beq_self]; rfl
    rw [empty]
    constructor
    · intro h
      exact ⟨_,_,h,rfl,PCM.op_unit_right _⟩
    rintro ⟨_,_,hx,hy,hw⟩
    cases hy
    cases Option.some.inj (hw.symm.trans (PCM.op_unit_right _))
    exact hx
  have ne : ∀ {a b : Nat}, a < b → ¬ (a == b) = true :=
    fun h eq => Nat.ne_of_lt h (Nat.beq_eq.mp eq)
  unfold footprint
  rw [ite_eq_right (ne (Nat.lt_trans lt gt)),ite_eq_right (ne lt),ite_eq_right (ne gt)]
  cases q with
  | none =>
    constructor
    · intro bad; cases bad
    rintro ⟨_,_,bad,_⟩
    cases bad
  | some z =>
    constructor
    · intro eq
      cases eq
      exact ⟨_,_,rfl,rfl,op z⟩
    rintro ⟨_,_,hx,hy,hw⟩
    cases hx; cases hy
    exact (op z).symm.trans hw

private theorem read_law {rp : ReadPerm} (low : lo ≤ mid) (high : mid ≤ hi) :
    ByteRange.readWorld ⟨loc,lo,hi⟩ i rp = some w ↔
      ∃ x y, ByteRange.readWorld ⟨loc,lo,mid⟩ i rp = some x ∧
        ByteRange.readWorld ⟨loc,mid,hi⟩ i rp = some y ∧ PCM.op x y = some w :=
  footprint_law (mk := WorldPerm.slotRange loc) (i.readMode rp) low high
    fun _ => WorldPerm.slotRange_split low high

private theorem uninit_world {tid frame}
    (br : i.byteRange c l h = some ⟨loc,lo,hi⟩) :
    denoteFlatCap p.wordWidth i tid frame (.mem ty c l h .uninit) =
      some (WorldPerm.slotRange loc lo hi .uninit) := by
  cases ty <;> change (i.byteRange c l h >>= fun r => r.flatWorld i .uninit) = _
  all_goals
    rw [br,Option.bind_eq_bind,Option.bind_some,ByteRange.flatWorld]
    split
    · rename_i eq
      have same : lo = hi := Nat.beq_eq.mp eq
      rw [same,WorldPerm.slotRange_empty]
    rfl

private theorem split_mem {perm : MemPerm}
    (idx : index p = some env) (sc : schemaOK env = true)
    (size : ty.byteSize? p.wordWidth p.schema = some n)
    (cut : Cut a.inst l m h n lo mid hi)
    (vis : Resource p s g log t a (.mem ty c l h perm) w) :
    ∃ x y, Resource p s g log t a (.mem ty c l m perm) x ∧
      Resource p s g log t a (.mem ty c m h perm) y ∧ PCM.op x y = some w := by
  cases vis with
  | flat den sat =>
    cases perm with
    | read => cases sat
    | uninit =>
      obtain ⟨⟨k,b,e⟩,_,span⟩ := sat
      obtain ⟨hlo,hhi,left,right⟩ := span_cut idx sc size cut span
      change b = lo at hlo
      change e = hi at hhi
      subst b; subst e
      rw [uninit_world span.1] at den
      cases den
      exact ⟨_,_,.flat (uninit_world left.1) ⟨_,_,left⟩ True.intro True.intro,
        .flat (uninit_world right.1) ⟨_,_,right⟩ True.intro True.intro,
        WorldPerm.slotRange_split cut.low cut.high⟩
  | copy span copy rd elems =>
    obtain ⟨hlo,hhi,left,right⟩ := span_cut idx sc size cut span
    subst lo; subst hi
    obtain ⟨_,_,part,pre,post⟩ := split_range elems ((size_resolved span.2.1).trans size) mid
      cut.low cut.high cut.dividesLeft
    obtain ⟨_,_,wx,wy,op⟩ := (read_law cut.low cut.high).mp rd
    cases empty_left part
    rw [PCM.op_comm] at part
    cases empty_left part
    exact ⟨_,_,.copy left copy wx pre,.copy right copy wy post,op⟩
  | own span lin elems op =>
    obtain ⟨hlo,hhi,left,right⟩ := span_cut idx sc size cut span
    subst lo; subst hi
    obtain ⟨_,_,part,pre,post⟩ := split_range elems ((size_resolved span.2.1).trans size) mid
      cut.low cut.high cut.dividesLeft
    obtain ⟨_,_,wx,wy,res⟩ := interchange (WorldPerm.slotRange_split cut.low cut.high) part op
    exact ⟨_,_,.own left lin pre wx,.own right lin post wy,res⟩

private theorem join_mem {perm : MemPerm}
    (left : Resource p s g log t a (.mem ty c l m perm) w₁)
    (right : Resource p s g log t a (.mem ty c m h perm) w₂) (op : PCM.op w₁ w₂ = some w) :
    Resource p s g log t a (.mem ty c l h perm) w := by
  cases left with
  | flat den sat =>
    cases perm with
    | read => cases sat
    | uninit =>
      cases right with
      | flat den' sat' =>
        obtain ⟨⟨k,b,e⟩,_,sp⟩ := sat
        obtain ⟨⟨k',b',e'⟩,_,sp'⟩ := sat'
        obtain ⟨rfl,rfl⟩ := adjacent sp.1 sp'.1
        cases Option.some.inj (sp.2.1.symm.trans sp'.2.1)
        have span := join_span sp sp'
        rw [uninit_world sp.1] at den
        rw [uninit_world sp'.1] at den'
        cases den; cases den'
        obtain ⟨_,_,_,low,_⟩ := sp.2.2.1
        obtain ⟨_,_,_,high,_⟩ := sp'.2.2.1
        rw [WorldPerm.slotRange_split low high] at op
        cases op
        exact .flat (uninit_world span.1) ⟨_,_,span⟩ True.intro True.intro
  | @copy _ _ _ _ _ r _ _ _ sp copy rd elems =>
    cases right with
    | flat _ sat => cases sat
    | own _ lin => rw [copy] at lin; cases lin
    | @copy _ _ _ _ _ r' _ _ _ sp' _ rd' elems' =>
      cases r; cases r'
      obtain ⟨rfl,rfl⟩ := adjacent sp.1 sp'.1
      cases Option.some.inj (sp.2.1.symm.trans sp'.2.1)
      exact .copy (join_span sp sp') copy
        ((read_law (vacant elems).1 (vacant elems').1).mpr ⟨_,_,rd,rd',op⟩)
        (join_range elems elems' (PCM.op_unit_left _))
  | @own _ _ _ _ _ r _ _ _ sp lin elems join =>
    cases right with
    | flat _ sat => cases sat
    | copy _ copy => rw [copy] at lin; cases lin
    | @own _ _ _ _ _ r' _ _ _ sp' _ elems' join' =>
      cases r; cases r'
      obtain ⟨rfl,rfl⟩ := adjacent sp.1 sp'.1
      cases Option.some.inj (sp.2.1.symm.trans sp'.2.1)
      obtain ⟨_,_,outer,inner,res⟩ := interchange join join' op
      unfold ByteRange.world slotRange at outer
      rw [WorldPerm.slotRange_split (vacant elems).1 (vacant elems').1] at outer
      cases outer
      exact .own (join_span sp sp') lin (join_range elems elems' inner) res

variable {pr : PoolRef} {pid : Nat} {perm : MemPerm}

private theorem ticket_formula {tid frame}
    (id : i.poolId pr = some pid) (br : i.byteRange c l h = some ⟨loc,lo,hi⟩) :
    denoteFlatCap p.wordWidth i tid frame (.reclaim pr ty c l h perm) =
      footprint (SortedFinMap.range (Key.reclaim pid loc) (Key.reclaim_strictMono pid loc))
        (i.flatMode perm) lo hi := by
  rw [denoteFlatCap,br,Option.bind_eq_bind,Option.bind_some,id,Option.bind_eq_bind,Option.bind_some]
  dsimp only [footprint]
  split
  · rfl
  cases i.flatMode perm <;> rfl

private theorem ticket_law {tid frame}
    (id : i.poolId pr = some pid)
    (left : i.byteRange c l m = some ⟨loc,lo,mid⟩) (right : i.byteRange c m h = some ⟨loc,mid,hi⟩)
    (low : lo ≤ mid) (high : mid ≤ hi) :
    denoteFlatCap p.wordWidth i tid frame (.reclaim pr ty c l h perm) = some w ↔
      ∃ x y, denoteFlatCap p.wordWidth i tid frame (.reclaim pr ty c l m perm) = some x ∧
        denoteFlatCap p.wordWidth i tid frame (.reclaim pr ty c m h perm) = some y ∧ PCM.op x y = some w := by
  obtain ⟨cell,a,_⟩ := byteRange_inv left
  obtain ⟨_,_,b⟩ := byteRange_inv right
  rw [ticket_formula id (mk_range cell a b (Nat.le_trans low high)),
    ticket_formula id left,ticket_formula id right]
  exact footprint_law _ low high (fun _ => WorldPerm.reclaimRange_split_mode pid loc _ low high)

private theorem split_ticket
    (idx : index p = some env) (sc : schemaOK env = true)
    (size : ty.byteSize? p.wordWidth p.schema = some n)
    (cut : Cut a.inst l m h n lo mid hi)
    (vis : Resource p s g log t a (.reclaim pr ty c l h perm) w) :
    ∃ x y, Resource p s g log t a (.reclaim pr ty c l m perm) x ∧
      Resource p s g log t a (.reclaim pr ty c m h perm) y ∧ PCM.op x y = some w := by
  cases vis with
  | flat den sat lk allow =>
    cases perm with
    | read => cases allow
    | uninit =>
      obtain ⟨dyn,⟨k,b,e⟩,br,⟨blk,get,alive,_,bound⟩⟩ := sat
      obtain ⟨pid,pe,et,r,id,find,res,range,link⟩ := lk
      cases Option.some.inj (range.symm.trans br)
      cases mode : pe.mode <;> rw [mode] at link
      case ro => cases link
      obtain ⟨rfl,seen⟩ := link
      obtain ⟨cell,left,right⟩ := byteRange_inv br
      have eb : b = lo := Option.some.inj (left.symm.trans cut.left)
      have ee : e = hi := Option.some.inj (right.symm.trans cut.right)
      subst b; subst e
      have pre := mk_range cell left cut.center cut.low
      have post := mk_range cell cut.center right cut.high
      obtain ⟨_,_,dx,dy,op⟩ := (ticket_law id pre post cut.low cut.high).mp den
      refine ⟨_,_,.flat dx ⟨dyn,_,pre,blk,get,fun lt => alive (Nat.lt_of_lt_of_le lt cut.high),
        cut.low,Nat.le_trans cut.high bound⟩ ⟨_,_,_,_,id,find,res,pre,?_⟩ True.intro,
        .flat dy ⟨dyn,_,post,blk,get,fun lt => alive (Nat.lt_of_le_of_lt cut.low lt),
        cut.high,bound⟩ ⟨_,_,_,_,id,find,res,post,?_⟩ True.intro,op⟩
      · rw [mode]; exact ⟨rfl,fun _ a b => seen _ a (Nat.lt_of_lt_of_le b cut.high)⟩
      · rw [mode]; exact ⟨rfl,fun _ a b => seen _ (Nat.le_trans cut.low a) b⟩
  | reclaimCopy den id get mode sp copy elems seen disj =>
    obtain ⟨hlo,hhi,left,right⟩ := span_cut idx sc size cut sp
    subst lo; subst hi
    obtain ⟨_,_,dx,dy,op⟩ := (ticket_law id left.1 right.1 cut.low cut.high).mp den
    obtain ⟨_,_,part,pre,post⟩ := split_range elems ((size_resolved sp.2.1).trans size) mid
      cut.low cut.high cut.dividesLeft
    cases empty_left part
    rw [PCM.op_comm] at part
    cases empty_left part
    exact ⟨_,_,.reclaimCopy dx id get mode left copy pre
      ⟨fun _ a b => seen.caught _ a (Nat.lt_of_lt_of_le b cut.high)⟩
      (fun e mem k a b => disj e mem k a (Nat.lt_of_lt_of_le b cut.high)),
      .reclaimCopy dy id get mode right copy post
      ⟨fun _ a b => seen.caught _ (Nat.le_trans cut.low a) b⟩
      (fun e mem k a b => disj e mem k (Nat.le_trans cut.low a) b),op⟩
  | reclaimOwn den id get mode sp lin elems seen inner =>
    obtain ⟨hlo,hhi,left,right⟩ := span_cut idx sc size cut sp
    subst lo; subst hi
    obtain ⟨_,_,dx,dy,op⟩ := (ticket_law id left.1 right.1 cut.low cut.high).mp den
    obtain ⟨_,_,_,_,_,part,pre,post⟩ := elems.split ((size_resolved sp.2.1).trans size)
      mid cut.low cut.high (Nat.mod_eq_zero_of_dvd cut.dividesLeft)
    obtain ⟨sa,sb⟩ := WorldVisible.factor part inner
    exact ⟨_,_,.reclaimOwn dx id get mode left lin pre
      ⟨fun _ a b => seen.caught _ a (Nat.lt_of_lt_of_le b cut.high)⟩ sa,
      .reclaimOwn dy id get mode right lin post
      ⟨fun _ a b => seen.caught _ (Nat.le_trans cut.low a) b⟩ sb,op⟩

private theorem pair_append {α : Type} {R : α → α → Prop} {xs ys}
    (left : List.Pairwise R xs) (right : ys.Pairwise R)
    (disj : ∀ a ∈ xs, ∀ b ∈ ys, R a b) : (xs ++ ys).Pairwise R := by
  induction left with
  | nil => exact right
  | cons h _ ih =>
    refine .cons (fun b m => ?_) (ih (fun _ m => disj _ (.tail _ m)))
    exact (List.mem_append.mp m).elim (h _) (disj _ (.head _) b)

private theorem cat_product {xs ys : List RoOwnedElem}
    (a : worldProduct (xs.map RoOwnedElem.world) = some w₁)
    (b : worldProduct (ys.map RoOwnedElem.world) = some w₂)
    (all : worldProduct ((xs ++ ys).map RoOwnedElem.world) = some w) : PCM.op w₁ w₂ = some w := by
  induction xs generalizing w₁ w with
  | nil =>
    cases a
    cases Option.some.inj (b.symm.trans all)
    exact PCM.op_unit_left _
  | cons x xs ih =>
    rw [List.map_cons,worldProduct] at a
    rw [List.cons_append,List.map_cons,worldProduct] at all
    obtain ⟨_,tail,left⟩ := option_bind_some a
    obtain ⟨_,prod,out⟩ := option_bind_some all
    obtain ⟨_,part,res⟩ := PCM.op_assoc_left (ih tail prod) out
    cases Option.some.inj (part.symm.trans left)
    exact res

private theorem join_owned {pe : PoolEntry} {sync e₁ e₂ x y}
    (old : ConcGhost.Valid p types s env g) (get : g.pools.find? pid = some pe)
    (mode : pe.mode = .ro sync)
    (left : RoOwnedRange p s.heap g.pools g.atoms log (OwnedEntry p s.heap g.pools g.atoms log)
      t.tid t.frameId t.curView pe ⟨loc,lo,mid⟩ u e₁ x)
    (right : RoOwnedRange p s.heap g.pools g.atoms log (OwnedEntry p s.heap g.pools g.atoms log)
      t.tid t.frameId t.curView pe ⟨loc,mid,hi⟩ u e₂ y) :
    ∃ z, PCM.op x y = some z := by
  have sub : ∀ e ∈ e₁ ++ e₂, e ∈ pe.roOwned := fun e m =>
    (List.mem_append.mp m).elim (fun h => (left.bounds e h).1) (fun h => (right.bounds e h).1)
  have disj := pair_append left.pairwise right.pairwise (fun a ha b hb =>
    .inl (Nat.le_trans (left.bounds a ha).2.2.2.1 (right.bounds b hb).2.2.1))
  obtain ⟨z,_,prod,_⟩ := ConcStateWf.pool_roOwned_subset_exists old get mode sub disj
  exact ⟨z,cat_product left.worldProduct right.worldProduct prod⟩

private theorem join_seen {heap v} (a : RangeVisible heap ⟨loc,lo,mid⟩ v)
    (b : RangeVisible heap ⟨loc,mid,hi⟩ v) : RangeVisible heap ⟨loc,lo,hi⟩ v := by
  constructor
  intro k low high
  exact (Nat.lt_or_ge k mid).elim (a.caught k low) (fun le => b.caught k le high)

private theorem join_ticket (old : ConcGhost.Valid p types s env g)
    (left : Resource p s g log t a (.reclaim pr ty c l m perm) w₁)
    (right : Resource p s g log t a (.reclaim pr ty c m h perm) w₂) (op : PCM.op w₁ w₂ = some w) :
    Resource p s g log t a (.reclaim pr ty c l h perm) w := by
  cases left with
  | flat den sat lk allow =>
    cases perm with
    | read => cases allow
    | uninit =>
      cases right with
      | flat den' sat' lk' =>
        obtain ⟨dyn,⟨k,b,e⟩,br,live⟩ := sat
        obtain ⟨_,⟨k',b',e'⟩,br',live'⟩ := sat'
        obtain ⟨rfl,rfl⟩ := adjacent br br'
        obtain ⟨pid,pe,et,r,id,get,res,range,link⟩ := lk
        obtain ⟨_,_,_,_,id',get',_,range',link'⟩ := lk'
        cases Option.some.inj (range.symm.trans br)
        cases Option.some.inj (range'.symm.trans br')
        cases Option.some.inj (id.symm.trans id')
        cases Option.some.inj (get.symm.trans get')
        cases mode : pe.mode <;> rw [mode] at link link'
        case ro => cases link
        obtain ⟨rfl,seen⟩ := link
        obtain ⟨_,seen'⟩ := link'
        obtain ⟨cell,a',_⟩ := byteRange_inv br
        obtain ⟨_,_,b'⟩ := byteRange_inv br'
        have all := join_live live live'
        obtain ⟨_,_,_,low,_⟩ := live
        obtain ⟨_,_,_,high,_⟩ := live'
        have total := mk_range cell a' b' (Nat.le_trans low high)
        refine .flat ((ticket_law id br br' low high).mpr ⟨_,_,den,den',op⟩)
          ⟨dyn,_,total,all⟩ ⟨_,_,_,_,id,get,res,total,?_⟩ True.intro
        rw [mode]
        exact ⟨rfl,fun x l h => (Nat.lt_or_ge x e).elim (seen x l) (fun le => seen' x le h)⟩
  | @reclaimCopy _ _ _ _ _ _ r _ _ _ _ _ _ den id get mode sp copy elems seen disj =>
    cases right with
    | flat _ _ _ bad => cases bad
    | reclaimOwn _ _ _ _ _ lin => rw [copy] at lin; cases lin
    | @reclaimCopy _ _ _ _ _ _ r' _ _ _ _ _ _ den' id' get' _ sp' _ elems' seen' disj' =>
      cases r; cases r'
      obtain ⟨rfl,rfl⟩ := adjacent sp.1 sp'.1
      cases Option.some.inj (id.symm.trans id')
      cases Option.some.inj (get.symm.trans get')
      cases Option.some.inj (sp.2.1.symm.trans sp'.2.1)
      refine .reclaimCopy ((ticket_law id sp.1 sp'.1 (vacant elems).1 (vacant elems').1).mpr
        ⟨_,_,den,den',op⟩) id get mode (join_span sp sp') copy
        (join_range elems elems' (PCM.op_unit_left _)) (join_seen seen seen') ?_
      intro e mem k low high same
      exact (Nat.lt_or_ge k _).elim (fun lt => disj e mem k low lt same)
        (fun le => disj' e mem k le high same)
  | @reclaimOwn _ _ _ _ _ _ r _ _ _ _ _ _ _ den id get mode sp lin elems seen inner =>
    cases right with
    | flat _ _ _ bad => cases bad
    | reclaimCopy _ _ _ _ _ copy => rw [copy] at lin; cases lin
    | @reclaimOwn _ _ _ _ _ _ r' _ _ _ _ _ _ _ den' id' get' _ sp' _ elems' seen' inner' =>
      cases r; cases r'
      obtain ⟨rfl,rfl⟩ := adjacent sp.1 sp'.1
      cases Option.some.inj (id.symm.trans id')
      cases Option.some.inj (get.symm.trans get')
      cases Option.some.inj (sp.2.1.symm.trans sp'.2.1)
      obtain ⟨_,part⟩ := join_owned (t := t) old get mode elems elems'
      exact .reclaimOwn ((ticket_law id sp.1 sp'.1 elems.order elems'.order).mpr
        ⟨_,_,den,den',op⟩) id get mode (join_span sp sp') lin
        (elems.append elems' part) (join_seen seen seen') (WorldVisible.join_op part inner inner')

private def segment (ticket : Option PoolRef) (ty : E) (c : Nat) (perm : MemPerm) (l h : PosExpr) : C :=
  match ticket with
  | none => .mem ty c l h perm
  | some r => .reclaim r ty c l h perm

variable {ticket : Option PoolRef}

private theorem segment_of {flag cap} (idx : index p = some env)
    (test : horizontal env flag cap = some n) :
    ∃ r ty c perm l h, cap = segment r ty c perm l h ∧ ty.byteSize? p.wordWidth p.schema = some n := by
  cases cap <;> try cases test
  case mem ty c l h perm =>
    cases flag
    · exact ⟨none,ty,c,perm,l,h,rfl,(index_sizeOfElem idx ty).symm.trans test⟩
    cases test
  case reclaim r ty c l h perm =>
    cases flag
    · cases test
    exact ⟨some r,ty,c,perm,l,h,rfl,(index_sizeOfElem idx ty).symm.trans test⟩

private theorem segment_ends (r ty c perm l h) : endpoints (segment r ty c perm l h) = some (l,h) := by
  cases r <;> rfl

private theorem segment_range (r ty c perm l h u v) :
    rerange u v (segment r ty c perm l h) = some (segment r ty c perm u v) := by
  cases r <;> rfl

private theorem segment_ord (r ty c perm l h) : ordinary (segment r ty c perm l h) := by
  cases r <;> exact True.intro

private theorem segment_link
    (vis : Resource p s g log t a (segment ticket ty c perm l h) w) :
    CapLinked p.wordWidth s.heap g.pools g.atoms a.inst t.curView (segment ticket ty c perm l h) := by
  cases ticket with
  | none => exact True.intro
  | some r =>
    cases vis with
    | flat _ _ lk => exact lk
    | reclaimCopy _ id get mode sp | reclaimOwn _ id get mode sp =>
      refine ⟨_,_,_,_,id,get,sp.2.1,sp.1,?_⟩
      rw [mode]; exact True.intro

private theorem segment_closed {Γ : NomScope} :
    (segment ticket ty c perm l h).closedIn Γ = true ↔
      (ticket.all Γ.closedPoolRef && ty.closedIn Γ) = true ∧ Γ.memNom .cell c = true ∧
      Γ.closedPosExpr l = true ∧ Γ.closedPosExpr h = true ∧ perm.closedIn Γ = true := by
  cases ticket <;>
    change ((_ && (Γ.memNom .cell c && (Γ.closedPosExpr l && Γ.closedPosExpr h))) &&
      perm.closedIn Γ) = true ↔ _
  all_goals
    dsimp only [Option.all]
    simp only [Bool.true_and,Bool.and_eq_true,and_assoc]

private theorem partition_closed {x j k} (cl : ∀ r v, x.val r = some v → v.closedIn x.names = true)
    (part : partition x n l h j k = some m) : x.names.closedPosExpr m = true := by
  obtain ⟨v,val,rest⟩ := option_bind_some part
  cases v <;> try cases rest
  obtain ⟨_,_,out⟩ := option_bind_some rest
  cases out
  exact ((Bool.and_eq_true _ _).mp (cl _ _ val)).2

private theorem divide_sound {flag k j b r v} (wf : ConcStateWf p types s)
    (idx : index p = some env) (act : Active p types s g g.log t a.toActivation)
    (edge : divide env a.ctx flag k j b r v = some y) :
    Local p types s g t a y t.regs t.deps := by
  obtain ⟨⟨cap,x⟩,take,rest⟩ := option_bind_some edge
  obtain ⟨n,test,rest⟩ := option_bind_some rest
  obtain ⟨τ,ty,c,perm,l,h,rfl,size⟩ := segment_of idx test
  obtain ⟨_,ends,rest⟩ := option_bind_some rest
  rw [segment_ends] at ends
  cases ends
  obtain ⟨m,part,rest⟩ := option_bind_some rest
  obtain ⟨_,lhs,rest⟩ := option_bind_some rest
  rw [segment_range] at lhs
  cases lhs
  obtain ⟨z,left,rest⟩ := option_bind_some rest
  obtain ⟨_,rhs,right⟩ := option_bind_some rest
  rw [segment_range] at rhs
  cases rhs
  have wx := Ctx.take_wf act.context take
  have wz := Ctx.bindC_wf wx left
  have edit := EditOk.take take (segment_ord ..)
  have closed : ∀ r v, x.val r = some v → v.closedIn x.names = true := by
    unfold Ctx.val
    rw [edit.names,edit.vs]
    exact act.valsClosed
  have cm := partition_closed closed part
  rw [edit.names] at cm
  have vals : ∀ r v, x.val r = some v → ∃ z, ConcValSat p s.heap.raw g.pools g.log a.inst v z := by
    unfold Ctx.val
    rw [edit.vs]
    intro r v val
    obtain ⟨z,_,sat,_⟩ := act.regsSat _ _ val
    exact ⟨z,sat⟩
  obtain ⟨lo,mid,hi,cut⟩ := from_lengths vals part
  have split : ∀ {l' w}, Resource p s g l' t a (segment τ ty c perm l h) w →
      ∃ x y, Resource p s g l' t a (segment τ ty c perm l m) x ∧
        Resource p s g l' t a (segment τ ty c perm m h) y ∧ PCM.op x y = some w := by
    intro l' w cap
    cases τ with
    | none => exact split_mem idx (schema_ok idx wf.verified) size cut cap
    | some => exact split_ticket idx (schema_ok idx wf.verified) size cut cap
  refine local_caps ((edit.trans (.bind wx left (segment_ord ..))).trans
    (.bind wz right (segment_ord ..))) ?_ ?_ ?_
  · intro j u hu
    obtain ⟨tycl,cell,lo,hi,mode⟩ := segment_closed.mp (act.capsClosed _ _ (Ctx.take_inv take).1)
    rcases from_bind wz right hu with rfl | old
    · exact segment_closed.mpr ⟨tycl,cell,cm,hi,mode⟩
    rcases from_bind wx left old with rfl | old
    · exact segment_closed.mpr ⟨tycl,cell,lo,cm,mode⟩
    exact act.capsClosed _ _ (from_take take old)
  · intro j u hu
    obtain ⟨_,_,hd,_⟩ := extract_cap (a := a) (t := t) (s := s) (g := g) take act.resources
    obtain ⟨_,_,pre,post,_⟩ := split hd
    rcases from_bind wz right hu with rfl | old
    · exact segment_link post
    rcases from_bind wx left old with rfl | old
    · exact segment_link pre
    exact act.linked _ _ (from_take take old)
  intro l' cur
  obtain ⟨_,_,hd,tl,op⟩ := extract_cap (a := a) (t := t) (s := s) (g := g) take cur.resources
  obtain ⟨_,_,pre,post,join⟩ := split hd
  rw [PCM.op_comm] at join
  obtain ⟨_,inner,outer⟩ := PCM.op_assoc_right join op
  exact insert_cap wz right post (insert_cap wx left pre tl inner) outer

private theorem append_sound {flag k j b}
    (old : ConcGhost.Valid p types s env g) (idx : index p = some env)
    (act : Active p types s g g.log t a.toActivation)
    (edge : appendMem env a.ctx flag k j b = some y) :
    Local p types s g t a y t.regs t.deps := by
  obtain ⟨⟨cap,x⟩,take,rest⟩ := option_bind_some edge
  obtain ⟨⟨u,z⟩,next,rest⟩ := option_bind_some rest
  obtain ⟨_,test,rest⟩ := option_bind_some rest
  obtain ⟨τ,ty,c,perm,l,m,rfl,_⟩ := segment_of idx test
  obtain ⟨_,ends,rest⟩ := option_bind_some rest
  rw [segment_ends] at ends
  cases ends
  obtain ⟨⟨_,h⟩,_,rest⟩ := option_bind_some rest
  obtain ⟨_,same,finalBind⟩ := option_bind_some rest
  have eq := of_decide_eq_true (passed same)
  rw [segment_range] at eq
  have hu := Option.some.inj eq
  subst u
  obtain ⟨_,out,bind⟩ := option_bind_some finalBind
  rw [segment_range] at out
  cases out
  have edit := (EditOk.take take (segment_ord ..)).trans (.take next (segment_ord ..))
  have wf := edit.wf act.context
  have combine : ∀ l', Active p types s g l' t a.toActivation →
      ∃ hd tl, Resource p s g l' t a (segment τ ty c perm l h) hd ∧
        Product p s g l' t a z tl ∧ PCM.op hd tl = some a.frameWorld := by
    intro l' cur
    obtain ⟨_,_,a₁,tl,op⟩ := extract_cap (a := a) (t := t) (s := s) (g := g) take cur.resources
    obtain ⟨_,_,a₂,tl',part⟩ := extract_cap next tl
    obtain ⟨_,join,whole⟩ := PCM.op_assoc_left part op
    refine ⟨_,_,?_,tl',whole⟩
    cases τ with
    | none => exact join_mem a₁ a₂ join
    | some => exact join_ticket old a₁ a₂ join
  refine local_caps (edit.trans (.bind wf bind (segment_ord ..))) ?_ ?_ ?_
  · intro j u hu
    rcases from_bind wf bind hu with rfl | prior
    · obtain ⟨tycl,cell,lo,_,mode⟩ := segment_closed.mp (act.capsClosed _ _ (Ctx.take_inv take).1)
      obtain ⟨_,_,_,hi,_⟩ := segment_closed.mp
        (act.capsClosed _ _ (from_take take (Ctx.take_inv next).1))
      exact segment_closed.mpr ⟨tycl,cell,lo,hi,mode⟩
    exact act.capsClosed _ _ (from_take take (from_take next prior))
  · intro j u hu
    rcases from_bind wf bind hu with rfl | prior
    · obtain ⟨_,_,hd,_⟩ := combine _ act
      exact segment_link hd
    exact act.linked _ _ (from_take take (from_take next prior))
  intro l' cur
  obtain ⟨_,_,hd,tl,op⟩ := combine l' cur
  exact insert_cap wf bind hd tl op

end Horizontal

section Framing
variable {tid : Nat} {b : ThreadGhost} {w w' f f' x₁ x₂ : WorldPerm}

private def replaceThread (tid : Nat) (b : ThreadGhost) (k : Nat) (v : ThreadGhost) :=
  if k = tid then b else v

private def threadProduct (xs : List (Nat × ThreadGhost)) :=
  worldProduct (xs.map (fun x => x.2.threadWorld))

private theorem skip_threads {xs : List (Nat × ThreadGhost)}
    (absent : ∀ a ∈ xs, a.1 ≠ tid) :
    SortedMap.mapWithKeyList (replaceThread tid b) xs = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [SortedMap.mapWithKeyList,replaceThread,ite_eq_right (absent x (.head _)),
      ih (fun a m => absent a (.tail _ m))]

private theorem thread_hole {xs : List (Nat × ThreadGhost)}
    (sorted : xs.Pairwise (fun a b => LinOrd.lt a.1 b.1))
    (mem : (tid,a) ∈ xs) (prod : threadProduct xs = some w) :
    ∃ rest, PCM.op a.threadWorld rest = some w ∧ ∀ b,
      threadProduct (SortedMap.mapWithKeyList (replaceThread tid b) xs) =
        PCM.op b.threadWorld rest := by
  induction xs generalizing w with
  | nil => cases mem
  | cons x xs ih =>
    cases sorted with
    | cons lt sorted =>
      change (worldProduct _ >>= PCM.op x.2.threadWorld) = some w at prod
      obtain ⟨tail,sub,op⟩ := option_bind_some prod
      rcases List.mem_cons.mp mem with eq | m
      · subst x
        refine ⟨tail,op,fun b => ?_⟩
        rw [SortedMap.mapWithKeyList,replaceThread,ite_eq_left rfl,
          skip_threads (fun v mv => (LinOrd.ne_of_lt (lt v mv)).symm)]
        change (worldProduct _ >>= PCM.op b.threadWorld) = _
        rw [sub]; rfl
      obtain ⟨r,ar,hole⟩ := ih sorted m sub
      obtain ⟨d,xd,ad⟩ := PCM.op_assoc_swap ar op
      refine ⟨d,ad,fun b => ?_⟩
      rw [SortedMap.mapWithKeyList,replaceThread,ite_eq_right (LinOrd.ne_of_lt (lt _ m))]
      change (threadProduct _ >>= PCM.op x.2.threadWorld) = _
      rw [hole,PCM.op_comm b.threadWorld r]
      have assoc := PCM.op_assoc x.2.threadWorld r b.threadWorld
      rw [xd] at assoc
      rw [← assoc,PCM.op_comm b.threadWorld d]
      rfl

private def revise (g : ConcGhost) (tid : Nat) (b : ThreadGhost) (tw gw : WorldPerm) :=
  {g with threads := g.threads.mapWithKey (replaceThread tid b), threadWorld := tw, globalWorld := gw}

private theorem revise_same {tw gw} (look : g.threads.find? tid = some a) :
    (revise g tid b tw gw).threads.find? tid = some b := by
  dsimp only [revise]
  rw [SortedMap.find?_mapWithKey,look,Option.map_some,replaceThread,ite_eq_left rfl]

private theorem revise_ne {tw gw k} (ne : k ≠ tid) :
    (revise g tid b tw gw).threads.find? k = g.threads.find? k := by
  dsimp only [revise]
  rw [SortedMap.find?_mapWithKey]
  cases g.threads.find? k with
  | none => rfl
  | some => rw [Option.map_some,replaceThread,ite_eq_right ne]

/-- These changes leave the heap, ticket counts and atomic phases untouched. -/
private inductive ChangeAt : Key → Perm → Perm → Prop where
  | same {k v} : ChangeAt k v v
  | remove {k} : (match k with
      | .slot .. | .feat .. | .poolCap .. | .poolDead .. => True
      | _ => False) → ChangeAt k .imm .empty
  | discard {n} : ChangeAt (.brand n) (.share .one) .empty
  | init {l o} : ChangeAt (.slot l o) .uninit (.share .one)
  | forget {l o} : ChangeAt (.slot l o) (.share .one) .uninit
  | brand {n} : ChangeAt (.brand n) .empty (.share .one)
  | permanent : ChangeAt (.poolCap 0) .empty .imm

private def Safe (w w' : WorldPerm) := ∀ k, ChangeAt k (w.lookup k) (w'.lookup k)

private theorem Safe.frame (safe : Safe w w') (op : PCM.op w f = some x₁)
    (op' : PCM.op w' f = some x₂) : Safe x₁ x₂ := by
  intro k
  have v := SortedFinMap.op_lookup op k
  have v' := SortedFinMap.op_lookup op' k
  have step := safe k
  generalize w.lookup k = u at v step
  generalize w'.lookup k = u' at v' step
  generalize f.lookup k = r at v v'
  generalize x₁.lookup k = m at v ⊢
  generalize x₂.lookup k = n at v' ⊢
  cases step with
  | same => cases Option.some.inj (v.symm.trans v'); exact .same
  | remove allow =>
    cases perm_op_imm_left v
    cases r <;> cases v <;> cases v'
    · exact .remove allow
    exact .same
  | init | forget | brand | discard =>
    have empty : r = .empty := by
      first | exact Perm.exclusive_share_one _ _ v | exact Perm.exclusive_share_one _ _ v'
    subst r
    rw [Perm.op_empty_right] at v v'
    cases v; cases v'
    constructor
  | permanent =>
    cases perm_op_imm_left v'
    cases r <;> cases v' <;> cases v
    · exact .permanent
    exact .same

private theorem Safe.bytes (safe : Safe w w') {heap v}
    (seen : BytesVisible heap w v) : BytesVisible heap w' v := by
  intro l o rd
  apply seen
  have step := safe (.slot l o)
  generalize w.lookup (.slot l o) = m at step ⊢
  generalize w'.lookup (.slot l o) = n at step rd
  cases step with
  | same => exact rd
  | remove => rcases rd with h | h <;> cases h
  | init => exact .inr rfl
  | forget => exact .inl rfl

private theorem Safe.atomic (safe : Safe w w') {l o d obj}
    (atSlot : w.lookup (.slot l o) = .atomic d obj) : w'.lookup (.slot l o) = .atomic d obj := by
  have step := safe (.slot l o)
  rw [atSlot] at step
  generalize w'.lookup (.slot l o) = v at step ⊢
  cases step
  rfl

private theorem Safe.ticket (safe : Safe w w') (n l o) :
    w'.lookup (.reclaim n l o) = w.lookup (.reclaim n l o) := by
  have step := safe (.reclaim n l o)
  generalize w.lookup (.reclaim n l o) = v at step ⊢
  generalize w'.lookup (.reclaim n l o) = u at step ⊢
  cases step with
  | same => rfl
  | remove bad => cases bad

private def fixedKey : Key → Prop
  | .brand .. | .poolCap 0 => False
  | _ => True

private theorem Safe.support (safe : Safe w w') {k} (ne : w'.lookup k ≠ .empty)
    (skip : fixedKey k) :
    w.lookup k ≠ .empty := by
  have step := safe k
  generalize w.lookup k = v at step ⊢
  generalize w'.lookup k = u at step ne
  cases step <;> first | exact ne | contradiction | intro bad; cases bad

private theorem Safe.heap (safe : Safe w w') {heap} (ok : HeapSat p heap w) :
    HeapSat p heap w' := by
  refine ⟨ok.geometry,ok.statics,?_,fun l ne => ok.bases l (safe.support ne True.intro),
    fun l ne => ok.stacks l (safe.support ne True.intro),?_,?_⟩
  · intro l o ne
    obtain ⟨b,get,live,lt,st⟩ := ok.slots l o (safe.support ne True.intro)
    refine ⟨b,get,live,lt,fun static => ?_⟩
    have step := safe (.slot l o)
    rw [st static] at step
    generalize w'.lookup (.slot l o) = u at step ne ⊢
    cases step with
    | same => rfl
    | remove => exact False.elim (ne rfl)
  · intro n l o ne
    rw [safe.ticket] at ne ⊢
    exact ok.tickets _ _ _ ne
  · intro f
    have step := safe (.feat f)
    have cap := ok.featImm f
    generalize w.lookup (.feat f) = v at step cap
    generalize w'.lookup (.feat f) = u at step ⊢
    cases step with
    | same => exact cap
    | remove => exact .inl rfl

private theorem Safe.loans (safe : Safe w w') {heap pools atoms}
    (ok : PoolTableWf p heap log pools atoms w) : PoolTableWf p heap log pools atoms w' := by
  refine ⟨ok.static,?_,ok.permanent,?_,fun n ne => ok.destroyed n (safe.support ne True.intro),
    fun n l o ne => ok.present n l o (safe.support ne True.intro),?_,ok.writes,ok.frozen,ok.entries⟩
  · have step := safe (.poolCap 0)
    have cap := ok.staticCap
    generalize w.lookup (.poolCap 0) = v at step cap
    generalize w'.lookup (.poolCap 0) = u at step ⊢
    cases step with
    | same => exact cap
    | permanent => exact .inr rfl
    | remove => exact .inl rfl
  · intro pid ne
    cases pid with
    | zero => exact .inl rfl
    | succ => exact ok.authority _ (safe.support ne True.intro)
  intro n pe get
  have tickets := ok.tickets _ _ get
  unfold PoolEntry.Tickets at tickets ⊢
  cases mode : pe.mode <;> rw [mode] at tickets
  all_goals exact ⟨tickets.1,fun l o => (safe.ticket _ _ _).trans (tickets.2 l o)⟩

private theorem Safe.state (safe : Safe w w') {pools atoms}
    (ok : ConcHeapSat p s log pools atoms w) {tid t} (get : s.threads.find? tid = some t)
    {u : ThreadState} (next : u.nextFrameId = t.nextFrameId) :
    ConcHeapSat p (put s tid u) log pools atoms w' := by
  have keys : FreshKeys s.nextTid s.threads w' := by
    apply ok.toFreshKeys.change
    intro k hk
    have ch := safe k
    generalize w.lookup k = v at ch ⊢
    generalize w'.lookup k = u at ch ⊢
    cases ch <;> try rfl
    all_goals try contradiction
    rename_i allow
    cases k <;> contradiction
  refine ⟨keys.insert get next,ok.consistent,ok.code,ok.history,safe.heap ok.heap,safe.loans ok.loans,ok.atomic,?_,
    ok.positive,ok.water,ok.fence,ok.sc,ok.sliceInitBound,ok.fieldOriginsBound,?_⟩
  · intro l k ph get
    obtain ⟨d,h⟩ := ok.atomicSlots _ _ _ get
    exact ⟨d,safe.atomic h⟩
  intro f hit
  apply ok.featSound
  exact (ok.heap.featImm f).resolve_left (safe.support (fun e => nomatch hit.symm.trans e) trivial)

private def Fits (global x y : WorldPerm) :=
  ∀ r, PCM.op x r = some global → ∃ z, PCM.op y r = some z

private structure Reframe (p : Prog) (types : ProgTypes) (s : ConcState) (g : ConcGhost)
    (t : ThreadState) (a : ThreadGhost) (y : Ctx) (i : Inst) (w : WorldPerm)
    (rs : RegEnv := t.regs) (ds : RegDep t.acqView := t.deps) : Prop where
  scope : ScopeStep a.ctx a.inst y i
  joins : y.joins = a.ctx.joins
  loop : y.loop = a.ctx.loop
  handles : ∀ k v fn σ, y.cap k = some (.threadHandle v fn σ) →
    a.ctx.cap k = some (.threadHandle v fn σ) ∧ i.evalNom .handle v = a.inst.evalNom .handle v
  safe : Safe a.frameWorld w
  fits : Fits g.globalWorld a.frameWorld w
  active : ∀ l, PackLogExt g.log l → Active p types s g l t a.toActivation →
    (∃ ft, types.get t.funcId = some ft ∧ ft.Agrees y) →
    Active p types s g l (resume t t.expr rs ds) {a.toActivation with ctx := y, inst := i, frameWorld := w}

private theorem repartition (sep : g.Separated) (look : g.threads.find? tid = some a)
    (prod : worldProduct (a.frameWorld :: a.saved.map (fun v => v.frameWorld)) = some a.threadWorld)
    (safe : Safe a.frameWorld w) (fits : Fits g.globalWorld a.frameWorld w) :
    ∃ th tw gw, worldProduct (w :: a.saved.map (fun v => v.frameWorld)) = some th ∧
      Safe a.threadWorld th ∧ Safe g.globalWorld gw ∧
      ∀ b : ThreadGhost, b.threadWorld = th → (revise g tid b tw gw).Separated := by
  obtain ⟨others,joined,hole⟩ := thread_hole g.threads.sorted
    ((SortedMap.find?_eq_some_iff_mem ..).mp look) sep.threads
  obtain ⟨rest,pair,full⟩ := PCM.op_assoc_right joined sep.total
  rw [worldProduct] at prod
  obtain ⟨stack,sp,fr⟩ := option_bind_some prod
  obtain ⟨all,split,total⟩ := PCM.op_assoc_right fr full
  obtain ⟨gw,new⟩ := fits all total
  obtain ⟨th,st,gl⟩ := PCM.op_assoc_left split new
  obtain ⟨tw,tp,last⟩ := PCM.op_assoc_left pair gl
  refine ⟨th,tw,gw,?_,safe.frame fr st,safe.frame total new,fun b hb => ⟨?_,sep.pools,last⟩⟩
  · rw [worldProduct,sp]; exact st
  · exact (hole b).trans (hb.symm ▸ tp)

private theorem revise_handles {u : ThreadState} {tw gw} {d : Activation}
    (look : g.threads.find? tid = some a) (root : b.rootRet = a.rootRet) (joined : u.joined = false)
    (prior : HandleMatches env s g.threads d) :
    HandleMatches env (put s tid u) (revise g tid b tw gw).threads d := by
  intro k v fn σ cap
  obtain ⟨j,child,bg,sig,nom,hj,hg,live,childSig,ret⟩ := prior k v fn σ cap
  by_cases eq : j = tid
  · subst j
    rw [look] at hg
    cases hg
    refine ⟨tid,u,b,sig,nom,SortedMap.find?_insert_same _ _ _,revise_same look,
      joined,childSig,?_⟩
    rw [root]; exact ret
  exact ⟨j,child,bg,sig,nom,(SortedMap.find?_insert_ne _ _ eq).trans hj,
    (revise_ne eq).trans hg,live,childSig,ret⟩

private theorem revise_witness {u : ThreadState} {tw gw}
    (get : s.threads.find? tid = some t) (look : g.threads.find? tid = some a)
    (cur : u.curView = t.curView) (step : Safe a.threadWorld b.threadWorld)
    (prior : g.AtomicWitness s) : (revise g tid b tw gw).AtomicWitness (put s tid u) := by
  intro k obj msg found mem matchesObj
  rcases prior k obj msg found mem matchesObj with ⟨j,v,b',d,hv,hb,slot,ts,rel⟩ | loan
  · left
    by_cases eq : j = tid
    · subst j
      rw [get] at hv
      rw [look] at hb
      cases hv; cases hb
      exact ⟨tid,u,b,d,SortedMap.find?_insert_same _ _ _,revise_same look,step.atomic slot,
        cur.symm ▸ ts,cur.symm ▸ rel⟩
    exact ⟨j,v,b',d,(SortedMap.find?_insert_ne _ _ eq).trans hv,(revise_ne eq).trans hb,slot,ts,rel⟩
  · exact .inr loan


/-- The permission facts before installing the updated actor in the thread map. -/
private def Holds (pe : PoolEntry) (k : Key) :=
  ∃ x ∈ pe.worlds, x.lookup k ≠ .empty

private def ClosedPool (g : ConcGhost) (b : PoolTable) (x y : WorldPerm) (pid : Nat) :=
  x.lookup (.poolCap pid) = .share .one ∧ y.lookup (.poolDead pid) ≠ .empty ∧
  ∃ pe e, g.pools.find? pid = some pe ∧ pe.alive = true ∧ b.find? pid = some e ∧ e.alive = false ∧
    e.worlds = pe.worlds

private def Stay (g : ConcGhost) (gw : WorldPerm) :=
  ∀ (n : Nat) (k : Key),
    (match k with
     | .slot l _ => l < n
     | .poolCap pid => ∃ pe, g.pools.find? pid = some pe
     | _ => False) →
    (g.globalWorld.lookup k = .imm ∨ g.globalWorld.lookup k = .empty) →
    (gw.lookup k = .imm ∨ gw.lookup k = .empty)

private theorem ChangeAt.stay {k x y} (ch : ChangeAt k x y)
    (nb : ∀ j, k ≠ .brand j) (old : x = .imm ∨ x = .empty) : y = .imm ∨ y = .empty := by
  cases ch with
  | same => exact old
  | remove | discard => exact .inr rfl
  | init | forget => rcases old with h|h <;> cases h
  | brand => exact False.elim (nb _ rfl)
  | permanent => exact .inl rfl

private theorem causal_used {n k v} (h : AtomicOrDead n k v) : v ≠ .empty := by
  intro eq
  subst v
  cases k <;> first | exact h rfl | cases h

private theorem Safe.origin (safe : Safe w w') {n k}
    (h : AtomicOrDead n k (w'.lookup k)) : AtomicOrDead n k (w.lookup k) := by
  have ch := safe k
  generalize w.lookup k = x at ch ⊢
  generalize w'.lookup k = y at ch h
  cases ch with
  | same => exact h
  | remove | discard => exact False.elim (causal_used h rfl)
  | init | forget | brand | permanent => cases h

private structure Flow (g : ConcGhost) (pools : PoolTable) (gw x y : WorldPerm) : Prop where
  handles : ∀ m, y.lookup (.threadHandle m) = x.lookup (.threadHandle m)
  exit : gw.lookup (.effect .exit 0) = g.globalWorld.lookup (.effect .exit 0)
  slots : ∀ l i, g.globalWorld.lookup (.slot l i) = .empty → gw.lookup (.slot l i) = .empty
  dead : ∀ pid, g.globalWorld.lookup (.poolDead pid) = .empty →
    gw.lookup (.poolDead pid) ≠ .empty → ClosedPool g pools x y pid
  stay : Stay g gw
  origin : ∀ {n k}, AtomicOrDead n k (y.lookup k) →
    AtomicOrDead n k (x.lookup k) ∨
    (∃ l i, k = .slot l i ∧ x.lookup (.slot l i) = .share .one) ∨
    (∃ pid pe, k = .poolDead pid ∧ x.lookup (.poolCap pid) = .share .one ∧
      g.pools.find? pid = some pe ∧ pe.alive = true) ∨
    (∃ pid pe w, x.lookup (.poolDead pid) ≠ .empty ∧ g.pools.find? pid = some pe ∧
      pe.alive = false ∧ w ∈ pe.worlds ∧ AtomicOrDead n k (w.lookup k))
  poolOrigin : ∀ {n pid e w k}, pools.find? pid = some e → w ∈ e.worlds →
    AtomicOrDead n k (w.lookup k) →
    (∃ pe v, g.pools.find? pid = some pe ∧ v ∈ pe.worlds ∧ AtomicOrDead n k (v.lookup k)) ∨
    (AtomicOrDead n k (x.lookup k) ∧ x.lookup (.poolCap pid) ≠ .empty)
  actor : ∀ {n k}, TrackedKey n k → x.lookup k ≠ .empty →
    y.lookup k ≠ .empty ∨ x.lookup k = .imm ∨
    (∃ pid pe, x.lookup (.poolCap pid) ≠ .empty ∧ pools.find? pid = some pe ∧
      pe.alive = true ∧ Holds pe k) ∨ (∃ pid, k = .poolCap pid ∧ ClosedPool g pools x y pid)
  pool : ∀ {pid pe k}, g.pools.find? pid = some pe → Holds pe k →
    (∃ e, pools.find? pid = some e ∧ e.alive = pe.alive ∧ Holds e k) ∨
    ClosedPool g pools x y pid ∨
    (pe.alive = false ∧ x.lookup (.poolDead pid) ≠ .empty ∧ y.lookup k ≠ .empty)

/-- Only promotion publishes a message. All three actions leave raw bytes intact. -/
private inductive GhostAction (h : ViewHeap) (t : ThreadState) (a : ThreadGhost) : ConcAction → List MemMsg → Prop where
  | ghost : GhostAction h t a .ghost h.msgs
  | demote {l o n} : GhostAction h t a (.demoteAtomic l o n) h.msgs
  | promote (m : MemMsg) : h.raw.readBytes m.loc m.off m.bytes.length = some m.bytes →
    0 < m.bytes.length → m.loc < h.raw.nextLoc →
    RangeVisible h ⟨m.loc,m.off,m.off + m.bytes.length⟩ t.curView →
    (∀ i, m.off ≤ i → i < m.off + m.bytes.length → a.threadWorld.lookup (.slot m.loc i) = .share .one) →
    GhostAction h t a (.promoteAtomic m.loc m.off m.bytes.length m.phaseId m.ts) (m :: h.msgs)

private theorem flow_step {c : SchedChoice} {ev : ConcAction} {s' : ConcState} {g' : ConcGhost}
    {u : ThreadState} (valid : ConcGhost.Valid p types s' env g') (running : s'.status = .running)
    (look : g.threads.find? c.tid = some a) (here : g'.threads.find? c.tid = some b)
    (get : s.threads.find? c.tid = some t) (live : s'.threads.find? c.tid = some u) (done : u.completed = none)
    (other : ∀ j, j ≠ c.tid → s'.threads.find? j = s.threads.find? j ∧
      g'.threads.find? j = g.threads.find? j)
    (flow : Flow g g'.pools g'.globalWorld a.threadWorld b.threadWorld)
    (raw : s'.heap.raw = s.heap.raw) (logEq : g'.log = g.log) (ids : s'.nextTid = s.nextTid)
    (act : GhostAction s.heap t a ev s'.heap.msgs) :
    GhostStep p types s env g c s' g' ⟨c.tid,ev⟩ := by
  generalize meq : s'.heap.msgs = ms at act
  have ns : ∀ k, ev ≠ .spawn k := by intro k; cases act <;> intro h <;> cases h
  have nj : ∀ k, ev ≠ .join k := by intro k; cases act <;> intro h <;> cases h
  refine ⟨(by rw [running]; intro h; cases h),fun _ => valid,rfl,
    fun j ne _ _ => ⟨(other j ne).2,.inl (other j ne).1⟩,fun h => flow.exit.trans h,?_,?_,?_,?_⟩
  · refine ⟨fun k h => False.elim (ns k h),fun k h => False.elim (nj k h),?_,?_⟩
    · intro m a₀ _ _ found held _
      cases Option.some.inj (look.symm.trans found)
      exact ⟨_,_,live,here,done,(flow.handles m).trans held⟩
    intro _ m b₀ found used
    cases Option.some.inj (here.symm.trans found)
    exact ⟨_,look,fun h => used ((flow.handles m).trans h)⟩
  · refine ⟨fun l i _ => flow.slots l i,?_,flow.stay s.heap.raw.nextLoc,?_,?_,?_,?_,?_,fun k _ _ h => False.elim (nj k h)⟩
    · intro pid zero used
      obtain ⟨full,_,pe,e,hit,on,find,off,_⟩ := flow.dead pid zero used
      exact ⟨_,_,_,look,full,hit,on,find,off⟩
    · intro j tg k _ hit atom
      by_cases eq : j = c.tid
      · subst j
        cases Option.some.inj (here.symm.trans hit)
        rcases flow.origin atom with prev | promote | destroy | redeem
        · exact .inl ⟨_,look,prev⟩
        · exact .inr (.inl ⟨rfl,_,look,.inl promote⟩)
        · exact .inr (.inl ⟨rfl,_,look,.inr (.inl destroy)⟩)
        exact .inr (.inl ⟨rfl,_,look,.inr (.inr (.inr redeem))⟩)
      exact .inl ⟨_,(other j eq).2.symm.trans hit,atom⟩
    · intro pid e w k _ hit mem atom
      rcases flow.poolOrigin hit mem atom with prev | moved
      · exact .inl prev
      exact .inr ⟨_,look,moved⟩
    · intro a₀ k found track used _
      cases Option.some.inj (look.symm.trans found)
      rcases flow.actor track used with kept | imm | loan | ⟨pid,eq,full,dead,_,_,_,_,hit,off,_⟩
      · exact .inl ⟨_,here,kept⟩
      · exact .inr (.inr (.inr (.inr (.inl imm))))
      · exact .inr (.inr (.inl loan))
      exact .inr (.inr (.inr (.inr (.inr ⟨_,_,eq,full,hit,off,_,here,dead⟩))))
    · intro pid pe w k hit on mem _ used _
      rcases flow.pool hit ⟨_,mem,used⟩ with ⟨e,find,eq,held⟩ |
        ⟨full,dead,pe0,e,prior,_,find,off,sameW⟩ | ⟨off,_⟩
      · exact .inl ⟨e,find,eq.trans on,held⟩
      · cases Option.some.inj (hit.symm.trans prior)
        exact .inr ⟨_,_,look,full,find,off,⟨w,sameW.symm ▸ mem,used⟩,_,here,dead⟩
      cases on.symm.trans off
    intro pid pe w k hit off mem _ used _
    rcases flow.pool hit ⟨_,mem,used⟩ with ⟨e,find,eq,held⟩ |
      ⟨_,_,_,_,prior,on,_⟩ | ⟨_,dead,back⟩
    · exact .inl ⟨e,find,eq.trans off,held⟩
    · cases Option.some.inj (hit.symm.trans prior); cases off.symm.trans on
    exact .inr ⟨_,_,look,dead,here,back⟩
  · refine ⟨?_,?_,?_,?_,?_,?_⟩
    · intro _ _ _ h; cases act <;> cases h
    · intro _ _ _ _ h; cases act <;> cases h
    · intro _ _ h; cases act <;> cases h
    · rintro _ _ _ (⟨_,_,h⟩ | ⟨_,_,_,h⟩ | ⟨_,_,_,_,h⟩) <;> cases act <;> cases h
    · rintro _ _ _ (⟨_,_,h⟩ | ⟨_,_,_,_,h⟩) <;> cases act <;> cases h
    intro l o n ph ts eq
    cases act with
    | ghost | demote => cases eq
    | promote m _ pos bound seen full =>
      cases eq
      exact ⟨pos,bound,_,_,get,look,seen,full⟩
  refine ⟨(by rw [raw]; exact Nat.le_refl _),Nat.le_of_eq ids.symm,
    (by rw [logEq]; exact packLogExt_refl _),
    (valid.heap _ (packLogExt_refl _) valid.history).consistent.ordered,?_⟩
  rw [meq]
  cases act with
  | ghost | demote => exact .inl ⟨raw,rfl⟩
  | promote m read _ _ _ _ => exact .inr (.inr (.inr (.inr ⟨m,rfl,raw,rfl,read⟩)))

private theorem safe_flow {gw th} (st : Safe a.threadWorld th) (sg : Safe g.globalWorld gw) :
    Flow g g.pools gw a.threadWorld th := by
  refine ⟨?_,?_,?_,?_,?_,fun h => .inl (st.origin h),fun hit mem h => .inl ⟨_,_,hit,mem,h⟩,
    ?_,fun hit held => .inl ⟨_,hit,rfl,held⟩⟩
  · intro m
    have ch := st (.threadHandle m)
    generalize a.threadWorld.lookup _ = x at ch ⊢
    generalize th.lookup _ = y at ch ⊢
    cases ch with
    | same => rfl
    | remove bad => cases bad
  · have ch := sg (.effect .exit 0)
    generalize g.globalWorld.lookup _ = x at ch ⊢
    generalize gw.lookup _ = y at ch ⊢
    cases ch with
    | same => rfl
    | remove bad => cases bad
  · intro l i zero
    have ch := sg (.slot l i)
    rw [zero] at ch
    generalize gw.lookup _ = y at ch ⊢
    cases ch; rfl
  · exact fun _ zero ne => False.elim (sg.support ne True.intro zero)
  · intro n k track
    exact (sg k).stay (by intro j eq; subst k; cases track)
  intro n k track used
  have ch := st k
  generalize a.threadWorld.lookup k = x at ch used ⊢
  generalize th.lookup k = y at ch ⊢
  cases ch with
  | same => exact .inl used
  | remove => exact .inr (.inl rfl)
  | discard => cases track
  | init | forget => exact .inl (by intro h; cases h)
  | permanent | brand => exact False.elim (used rfl)

private theorem reframe_run {c : SchedChoice} {mmio ext limit op i rs ds}
    (choice : AdmissibleChoice p s c)
    (get : s.threads.find? c.tid = some t) (expr : t.expr = .step (.ghost op) next)
    (old : ConcGhost.Valid p types s env g)
    (look : g.threads.find? c.tid = some a) (edge : Verify.ghost env a.ctx op = some y)
    (move : ∀ ft, Conc.ghost p.wordWidth ft s {t with expr := next} op = some (s,resume t next rs ds,.ghost))
    (ok : Reframe p types s g t a y i w rs ds) :
    ∃ th tw gw,
      worldProduct (w :: a.saved.map (fun v => v.frameWorld)) = some th ∧
      stepConc p types mmio ext limit s c = .ok (put s c.tid (resume t next rs ds)) ⟨c.tid,.ghost⟩ ∧
      GhostStep p types s env g c (put s c.tid (resume t next rs ds))
        (revise g c.tid {a with ctx := y, inst := i, frameWorld := w, threadWorld := th} tw gw)
        ⟨c.tid,.ghost⟩ := by
  obtain ⟨_,done,live⟩ := selected choice get
  have body := (thread_at old (packLogExt_refl g.log) get look).2.2.1.body
  unfold ThreadBodyWf at body
  rw [done] at body
  obtain ⟨_,base,⟨ft,ty,trace,z,verify⟩,ctrl,_,ret,prod⟩ := body
  rw [expr] at trace verify
  obtain ⟨_,edge',agree,tail⟩ := trace.step_inv
  change Verify.step env a.ctx (.ghost op) = some y at edge
  rw [edge] at edge'
  cases edge'
  rw [verifyExpr,edge] at verify
  let u := resume t next rs ds
  have trans : Conc.transition p ft mmio ext limit s t c = some (s,u,.ghost) := by
    rw [Conc.transition,expr]
    exact move ft
  obtain ⟨th,tw,gw,prod',st,sg,sep⟩ := repartition old.separated look prod ok.safe ok.fits
  let b := {a with ctx := y, inst := i, frameWorld := w, threadWorld := th}
  let g' := revise g c.tid b tw gw
  have ctrl' : ∀ ft, types.get t.funcId = some ft →
      ControlMatches env a.func ft y i t.joins t.joinLoops t.loopTarget := by
    have real := (ok.active _ (packLogExt_refl _) base ⟨ft,ty,agree⟩).realizes
    exact fun ft h => (ctrl ft h).advance ok.scope ok.joins ok.loop real
  refine ⟨th,tw,gw,prod',run choice get ty trans,flow_step (u := u) (b := b) ?_ choice.1 look
    (revise_same look) get (SortedMap.find?_insert_same ..) done
    (fun _ ne => ⟨SortedMap.find?_insert_ne _ _ ne,revise_ne ne⟩)
    (safe_flow (a := a) st sg) rfl rfl rfl .ghost⟩
  refine ⟨old.history,sep b rfl,revise_witness get look rfl st old.atomicWitness,
    (fun l le hist => sg.state (old.heap l le hist) get rfl),
    unchanged_valid (g := g) old (fun _ ne => revise_ne ne)
      (fun _ => revise_handles look rfl live) ?_ rfl rfl⟩
  · intro l le
    obtain ⟨eq,lt,thread,hm⟩ := thread_at old le get look
    have active := thread.body
    unfold ThreadBodyWf at active
    rw [done] at active
    obtain ⟨_,act,_,_,frames,_⟩ := active
    have transport : ∀ d, HandleMatches env s g.threads d →
        HandleMatches env (put s c.tid u) g'.threads d :=
      fun _ => revise_handles look rfl live
    have hs := hm done
    have here : HandleMatches env s g.threads b.toActivation := by
      exact hs.1.rebind act.capsClosed ok.scope.keeps (fun _ _ _ _ h => (ok.handles _ _ _ _ h).1)
    unfold ConcGhost.ThreadAt
    change Option.Rel _ ((s.threads.insert c.tid u).find? c.tid) ((revise g c.tid b tw gw).threads.find? _)
    rw [SortedMap.find?_insert_same,revise_same look]
    refine .some ⟨eq,lt,⟨⟨thread.views.release,thread.views.current,thread.views.acquire,
      st.bytes thread.views.readable⟩,thread.used,?_⟩,fun _ =>
        ⟨transport _ here,fun f m => transport _ (hs.2 f m)⟩⟩
    have idle : u.completed = none := done
    unfold ThreadBodyWf
    rw [idle]
    exact ⟨live,ok.active l le act ⟨ft,ty,agree⟩,⟨ft,ty,tail,z,verify⟩,ctrl',saved frames,
      ret.mono (ctrl ft ty) ok.scope act.realizes,prod'⟩

private theorem reframe_sound {c : SchedChoice} {mmio ext limit op i rs ds}
    (choice : AdmissibleChoice p s c)
    (get : s.threads.find? c.tid = some t) (expr : t.expr = .step (.ghost op) next)
    (old : ConcGhost.Valid p types s env g)
    (look : g.threads.find? c.tid = some a) (edge : Verify.ghost env a.ctx op = some y)
    (move : ∀ ft, Conc.ghost p.wordWidth ft s {t with expr := next} op = some (s,resume t next rs ds,.ghost))
    (ok : Reframe p types s g t a y i w rs ds) :
    ∃ s' ev g', stepConc p types mmio ext limit s c = .ok s' ev ∧
      GhostStep p types s env g c s' g' ev := by
  obtain ⟨_,_,_,_,run,gs⟩ := reframe_run (mmio := mmio) (ext := ext) (limit := limit)
    choice get expr old look edge move ok
  exact ⟨_,_,_,run,gs⟩

private def Update (p : Prog) (types : ProgTypes) (s : ConcState) (g : ConcGhost)
    (t : ThreadState) (a : ThreadGhost) (y : Ctx) :=
  ∃ i w, Reframe p types s g t a y i w

private theorem update_caps
    (edit : EditOk a.ctx y) (safe : Safe a.frameWorld w) (fits : Fits g.globalWorld a.frameWorld w)
    (closed : ∀ k c, y.cap k = some c → c.closedIn a.ctx.names = true)
    (linked : ∀ k c, y.cap k = some c → CapLinked p.wordWidth s.heap g.pools g.atoms a.inst t.curView c)
    (prod : Product p s g g.log t a y w) : Update p types s g t a y := by
  refine ⟨a.inst,w,.same edit.vs edit.names,edit.joins,edit.loop,fun _ _ _ _ h => ⟨edit.old _ _ h id,rfl⟩,
    safe,fits,?_⟩
  intro l le act agree
  refine ⟨act.func,agree,edit.wf act.context,?_,?_,act.realizes,?_,
    prod.mono_log le (fun _ e => e.mono_log le),linked,edit.stack act.stack⟩
  · rw [edit.names]
    unfold Ctx.val
    rw [edit.vs]
    exact act.valsClosed
  · rw [edit.names]
    exact closed
  · unfold Ctx.val
    rw [edit.vs]
    exact act.regsSat

private theorem replace_cap {i j c d}
    (act : Active p types s g g.log t a.toActivation)
    (take : a.ctx.take i = some (c,x)) (bind : x.bindC j d = some y)
    (src : ordinary c) (dst : ordinary d)
    (cl : d.closedIn a.ctx.names = true) (lk : CapLinked p.wordWidth s.heap g.pools g.atoms a.inst t.curView d)
    (convert : ∀ w, Resource p s g g.log t a c w →
      ∃ w', Resource p s g g.log t a d w' ∧ Safe w w' ∧ PCM.FPU w w') :
    Update p types s g t a y := by
  have wf := Ctx.take_wf act.context take
  obtain ⟨_,_,hd,tl,op⟩ := extract_cap (a := a) (t := t) (s := s) (g := g) take act.resources
  obtain ⟨_,new,safe,upd⟩ := convert _ hd
  obtain ⟨_,op',lifted⟩ := PCM.fpu_frame upd op
  refine update_caps ((EditOk.take take src).trans (.bind wf bind dst))
    (safe.frame op op') (fun _ h => lifted _ _ h) ?_ ?_ (insert_cap wf bind new tl op')
  · intro k u h
    rcases from_bind wf bind h with rfl | old
    · exact cl
    exact act.capsClosed _ _ (from_take take old)
  · intro k u h
    rcases from_bind wf bind h with rfl | old
    · exact lk
    exact act.linked _ _ (from_take take old)

private theorem discard_cap {i c}
    (act : Active p types s g g.log t a.toActivation)
    (take : a.ctx.take i = some (c,y)) (ord : ordinary c)
    (safe : ∀ w, Resource p s g g.log t a c w → Safe w .empty) :
    Update p types s g t a y := by
  obtain ⟨_,r,hd,tl,op⟩ := extract_cap (a := a) (t := t) (s := s) (g := g) take act.resources
  refine update_caps (EditOk.take take ord) ((safe _ hd).frame op (PCM.op_unit_left r)) ?_
    (fun _ _ h => act.capsClosed _ _ (from_take take h))
    (fun _ _ h => act.linked _ _ (from_take take h)) tl
  intro rest all
  obtain ⟨_,part,_⟩ := PCM.op_assoc_right op all
  exact ⟨_,part⟩

private theorem safe_range {loc lo hi} {u v : Perm}
    (change : ∀ k, ChangeAt (.slot loc k) u v) :
    Safe (WorldPerm.slotRange loc lo hi u) (WorldPerm.slotRange loc lo hi v) := by
  intro key
  have outside : ∀ key, (∀ k, lo ≤ k → k < hi → key ≠ .slot loc k) →
      ChangeAt key ((WorldPerm.slotRange loc lo hi u).lookup key)
        ((WorldPerm.slotRange loc lo hi v).lookup key) := by
    intro k ne
    rw [WorldPerm.lookup_slotRange_ne ne,WorldPerm.lookup_slotRange_ne ne]
    exact .same
  cases key <;> first | (apply outside; intro _ _ _ h; contradiction) | skip
  rename_i l k
  by_cases eq : l = loc
  · subst l
    rw [WorldPerm.lookup_slotRange_eq,WorldPerm.lookup_slotRange_eq]
    split
    · exact change _
    exact .same
  exact outside _ (fun _ _ _ h => eq (by cases h; rfl))

private theorem safe_singleton {k : Key} {v u : Perm} (step : ChangeAt k v u) :
    Safe (SortedFinMap.singleton k v) (SortedFinMap.singleton k u) := by
  intro j
  by_cases eq : j = k
  · subst j
    rw [SortedFinMap.lookup_singleton_eq,SortedFinMap.lookup_singleton_eq]
    exact step
  rw [SortedFinMap.lookup_singleton_ne eq,SortedFinMap.lookup_singleton_ne eq]
  exact .same

private theorem slot_erase (l lo hi) : Safe (WorldPerm.slotRange l lo hi .imm) .empty := by
  have zero : WorldPerm.slotRange l lo hi .empty = .empty := by
    apply SortedFinMap.ext
    intro k
    change _ = Perm.empty
    cases k <;> first | exact WorldPerm.lookup_slotRange_ne (fun _ _ _ h => by contradiction) | skip
    rename_i j o
    by_cases eq : j = l
    · subst j
      rw [WorldPerm.lookup_slotRange_eq]
      split <;> rfl
    exact WorldPerm.lookup_slotRange_ne (fun _ _ _ h => eq (by cases h; rfl))
  rw [← zero]
  exact safe_range (fun _ => .remove True.intro)

private theorem imm_erase {c} (imm : CapTy.isImm c = true)
    (vis : Resource p s g log t a c w) : Safe w .empty := by
  cases vis with
  | copy span copy rd elems =>
    rename_i m
    cases m <;> try contradiction
    unfold ByteRange.readWorld at rd
    split at rd
    · cases rd; exact fun _ => .same
    cases rd
    exact slot_erase _ _ _
  | flat den sat =>
    cases c <;> try contradiction
    case mem m _ _ => cases m with
      | uninit => cases imm
      | read => cases sat
    case poolCap m _ _ _ =>
      cases m <;> try cases imm
      obtain ⟨_,_,h⟩ := option_bind_some den
      cases h
      exact safe_singleton (k := .poolCap _) (.remove True.intro)
    case poolDead =>
      obtain ⟨_,_,h⟩ := option_bind_some den
      cases h
      exact safe_singleton (k := .poolDead _) (.remove True.intro)
    case feat => cases den; exact safe_singleton (k := .feat _) (.remove True.intro)
    case pad m _ _ =>
      cases m with
      | uninit => cases imm
      | read q =>
        cases q <;> try cases imm
        obtain ⟨_,_,h⟩ := option_bind_some den
        unfold ByteRange.flatWorld at h
        split at h
        · cases h; exact fun _ => .same
        cases h
        exact slot_erase _ _ _
    case tagTok m _ _ =>
      cases m with
      | uninit => cases imm
      | read q =>
        cases q <;> try cases imm
        obtain ⟨_,_,h⟩ := option_bind_some den
        obtain ⟨_,_,h⟩ := option_bind_some h
        split at h
        · cases h; exact fun _ => .same
        cases h
        exact slot_erase _ _ _
  | _ => cases imm

private theorem drop_imm {k} (act : Active p types s g g.log t a.toActivation)
    (edge : Verify.ghost env a.ctx (.dropImm k) = some y) : Update p types s g t a y := by
  obtain ⟨⟨c,x⟩,take,rest⟩ := option_bind_some edge
  obtain ⟨_,guard,out⟩ := option_bind_some rest
  cases out
  exact discard_cap act take (imm_ordinary (passed guard)) (fun _ => imm_erase (passed guard))

private theorem drop_brand {k} (act : Active p types s g g.log t a.toActivation)
    (edge : Verify.ghost env a.ctx (.dropBrand k) = some y) : Update p types s g t a y := by
  obtain ⟨⟨c,x⟩,take,rest⟩ := option_bind_some edge
  cases c <;> cases rest
  apply discard_cap act take True.intro
  intro w vis
  cases vis with
  | flat den =>
    rw [denoteFlatCap] at den
    cases den' : a.inst.evalNom .brand _ <;> rw [den'] at den <;> cases den
    exact safe_singleton .discard

private theorem factor_world {tid} (old : ConcGhost.Valid p types s env g)
    (look : g.threads.find? tid = some a)
    (prod : worldProduct (a.frameWorld :: a.saved.map (fun v => v.frameWorld)) = some a.threadWorld) :
    ∃ r, PCM.op a.frameWorld r = some g.globalWorld := by
  obtain ⟨_,_,_,_,op⟩ := ConcStateWf.thread_disjoint_world old look
  obtain ⟨_,_,head⟩ := option_bind_some prod
  obtain ⟨_,_,total⟩ := PCM.op_assoc_right head op
  exact ⟨_,total⟩

private theorem mint {key : Key} {v : Perm} (step : ChangeAt key .empty v)
    (allowed : ∀ f : Perm × Perm, PCM.op f.1 f.2 = some (g.globalWorld.lookup key) →
        ∃ d, PCM.op v f.1 = some d)
    (factor : ∃ r, PCM.op a.frameWorld r = some g.globalWorld) :
    ∃ w, PCM.op (SortedFinMap.singleton key v) a.frameWorld = some w ∧
      Safe a.frameWorld w ∧ Fits g.globalWorld a.frameWorld w := by
  let token : WorldPerm := SortedFinMap.singleton key v
  have fits : ∀ x r : WorldPerm, PCM.op x r = some g.globalWorld → ∃ d, PCM.op token x = some d := by
    intro x r op
    cases eq : PCM.op token x with
    | some => exact ⟨_,rfl⟩
    | none =>
      obtain ⟨k,bad⟩ := SortedFinMap.op_eq_none_iff.mp eq
      unfold token at bad
      by_cases same : k = key
      · subst k
        rw [SortedFinMap.lookup_singleton_eq] at bad
        obtain ⟨_,h⟩ := allowed (_,_) (SortedFinMap.op_lookup op key)
        cases bad.symm.trans h
      rw [SortedFinMap.lookup_singleton_ne same,PCM.op_unit_left] at bad
      cases bad
  obtain ⟨r,op⟩ := factor
  obtain ⟨w,add⟩ := fits _ _ op
  refine ⟨w,add,(safe_singleton step).frame (PCM.op_unit_left _) add,?_⟩
  intro r' full
  obtain ⟨m,more⟩ := fits g.globalWorld .empty (PCM.op_unit_right _)
  obtain ⟨_,part,out⟩ := PCM.op_assoc_left full more
  cases Option.some.inj (part.symm.trans add)
  exact ⟨_,out⟩

private theorem static_cap {k} (old : ConcGhost.Valid p types s env g)
    (act : Active p types s g g.log t a.toActivation)
    (factor : ∃ r, PCM.op a.frameWorld r = some g.globalWorld)
    (edge : Verify.ghost env a.ctx (.staticCap k) = some y) : Update p types s g t a y := by
  have allowed : ∀ f : Perm × Perm, PCM.op f.1 f.2 = some (g.globalWorld.lookup (.poolCap 0)) →
      ∃ d, PCM.op Perm.imm f.1 = some d := by
    rintro ⟨v,u⟩ op
    change PCM.op v u = _ at op
    have static := (old.heap _ (packLogExt_refl g.log) old.history).loans.staticCap
    cases v with
    | empty => exact ⟨_,rfl⟩
    | imm => exact ⟨_,rfl⟩
    | share =>
      obtain ⟨_,eq⟩ := perm_op_share_left op
      rw [eq] at static; rcases static with h | h <;> cases h
    | atomic =>
      obtain ⟨_,eq⟩ := perm_op_atomic_left op
      rw [eq] at static; rcases static with h | h <;> cases h
    | uninit =>
      rw [Perm.exclusive_uninit _ _ op] at op
      rw [← Option.some.inj (show some Perm.uninit = _ from op)] at static
      rcases static with h | h <;> cases h
  obtain ⟨_,op,safe,fits⟩ := mint .permanent allowed factor
  change a.ctx.bindC k (.poolCap .static .imm (.ro true)) = some y at edge
  have lk : CapLinked p.wordWidth s.heap g.pools g.atoms a.inst t.curView (.poolCap .static .imm (.ro true)) :=
    ⟨0,rfl,.inl rfl,.inl ⟨rfl,rfl⟩,fun h => by cases h⟩
  have token : Resource p s g g.log t a (.poolCap .static .imm (.ro true))
      (.poolCapPerm 0 .imm) := .flat rfl (fun _ => ⟨rfl,rfl⟩) lk True.intro
  refine update_caps (EditOk.bind act.context edge True.intro) safe fits ?_ ?_
    (insert_cap act.context edge token act.resources op)
  · intro j u h
    rcases from_bind act.context edge h with rfl | prior
    · rfl
    exact act.capsClosed _ _ prior
  intro j u h
  rcases from_bind act.context edge h with rfl | prior
  · exact lk
  exact act.linked _ _ prior

private theorem full_world {r : ByteRange} {i : Inst} :
    r.readWorld i (.share .one) = some (r.world (.share .one)) := by
  unfold ByteRange.readWorld
  split
  · rename_i h
    rw [ByteRange.world,slotRange,Nat.beq_eq.mp h,WorldPerm.slotRange_empty]
  rfl

private theorem drop_mem {k j} (idx : index p = some env)
    (act : Active p types s g g.log t a.toActivation)
    (edge : Verify.ghost env a.ctx (.dropMem k j) = some y) : Update p types s g t a y := by
  obtain ⟨⟨c,x⟩,take,rest⟩ := option_bind_some edge
  cases c <;> try cases rest
  obtain ⟨_,test,bind⟩ := option_bind_some rest
  obtain ⟨eq,copy⟩ := (Bool.and_eq_true _ _).mp (passed test)
  cases of_decide_eq_true eq
  have closed := act.capsClosed _ _ (Ctx.take_inv take).1
  refine replace_cap act take bind True.intro True.intro closed True.intro ?_
  intro w vis
  cases vis with
  | flat _ sat => cases sat
  | own _ lin =>
    rw [← (index_sound idx).prog] at lin
    rw [copy] at lin; cases lin
  | @copy _ _ _ _ _ r _ _ _ sp _ rd =>
    cases Option.some.inj ((full_world).symm.trans rd)
    exact ⟨_,.flat (uninit_world sp.1) ⟨_,_,sp⟩ True.intro True.intro,
      safe_range (fun _ => .forget),WorldPerm.slotRange_fpu_share_one_to_uninit _ _ _⟩

private theorem drop_tag {k j} (act : Active p types s g g.log t a.toActivation)
    (edge : Verify.ghost env a.ctx (.dropTag k j) = some y) : Update p types s g t a y := by
  obtain ⟨⟨c,x⟩,take,rest⟩ := option_bind_some edge
  cases c <;> try cases rest
  obtain ⟨_,test,bind⟩ := option_bind_some rest
  cases of_decide_eq_true (passed test)
  have cl := act.capsClosed _ _ (Ctx.take_inv take).1
  refine replace_cap act take bind True.intro True.intro cl True.intro ?_
  intro w vis
  cases vis with
  | flat den sat =>
    obtain ⟨r,cl,b,br,blk,alive,low,high,get,al,arm,nunit,disc,_⟩ := sat
    rw [denoteFlatCap,br,Option.bind_eq_bind,Option.bind_some] at den
    obtain ⟨u,test,eq⟩ := option_bind_some den
    cases u
    split at eq
    · rename_i zero
      cases eq
      refine ⟨.empty,.flat ?_ ⟨r,cl,b,br,blk,alive,low,high,get,al,arm,nunit,disc,.inl rfl⟩
        True.intro True.intro,fun _ => .same,PCM.fpu_refl _⟩
      rw [denoteFlatCap,br,Option.bind_eq_bind,Option.bind_some,test,
        Option.bind_eq_bind,Option.bind_some,ite_eq_left zero]; rfl
    rename_i ne
    cases eq
    refine ⟨_,.flat ?_ ⟨r,cl,b,br,blk,alive,low,high,get,al,arm,nunit,disc,.inl rfl⟩
      True.intro True.intro,safe_range (fun _ => .forget),
      WorldPerm.slotRange_fpu_share_one_to_uninit _ _ _⟩
    rw [denoteFlatCap,br,Option.bind_eq_bind,Option.bind_some,test,
      Option.bind_eq_bind,Option.bind_some,ite_eq_right ne]; rfl

private theorem byte_span {i : Inst} {c l h r heap}
    (br : i.byteRange c l h = some r) (live : r.live heap) : Span p heap i byte c l h r (.bits (.int .u8) true) := by
  have ⟨b,get,_⟩ := live
  exact ⟨br,rfl,live,1,1,rfl,⟨_,get,Nat.zero_lt_succ _,Nat.mod_one _⟩,rfl,
    Nat.zero_lt_succ _,Nat.mod_one _⟩

private theorem pad_world {i : Inst} {tid frame c l h r m v}
    (br : i.byteRange c l h = some r) (mode : i.flatMode m = some v) :
    denoteFlatCap p.wordWidth i tid frame (.pad c l h m) = some (r.world v) := by
  rw [denoteFlatCap,br,Option.bind_eq_bind,Option.bind_some,ByteRange.flatWorld]
  split
  · rename_i h
    rw [ByteRange.world,slotRange,Nat.beq_eq.mp h,WorldPerm.slotRange_empty]
  rw [mode]; rfl

private theorem pad_uninit {k j} (act : Active p types s g g.log t a.toActivation)
    (edge : Verify.ghost env a.ctx (.padUninit k j) = some y) : Update p types s g t a y := by
  obtain ⟨⟨c,x⟩,take,rest⟩ := option_bind_some edge
  cases c <;> try cases rest
  obtain ⟨_,test,bind⟩ := option_bind_some rest
  have cl := act.capsClosed _ _ (Ctx.take_inv take).1
  refine replace_cap act take bind True.intro True.intro ?_ True.intro ?_
  · exact (Bool.and_eq_true _ _).mpr ⟨(Bool.and_eq_true _ _).mpr
      ⟨rfl,((Bool.and_eq_true _ _).mp cl).1⟩,rfl⟩
  intro w vis
  cases vis with
  | flat den sat =>
    obtain ⟨r,br,live⟩ := sat
    rcases (Bool.or_eq_true _ _).mp (passed test) with eq | eq <;> cases of_decide_eq_true eq
    · cases Option.some.inj ((pad_world br (m := full) (v := .share .one) rfl).symm.trans den)
      exact ⟨_,.flat (uninit_world br) ⟨_,_,byte_span br live⟩ True.intro True.intro,
        safe_range (fun _ => .forget),WorldPerm.slotRange_fpu_share_one_to_uninit _ _ _⟩
    cases Option.some.inj ((pad_world br (m := .uninit) rfl).symm.trans den)
    exact ⟨_,.flat (uninit_world br) ⟨_,_,byte_span br live⟩ True.intro True.intro,
      fun _ => .same,PCM.fpu_refl _⟩

private theorem uninit_pad {k j m} (act : Active p types s g g.log t a.toActivation)
    (edge : Verify.ghost env a.ctx (.uninitPad k j m) = some y) : Update p types s g t a y := by
  obtain ⟨⟨c,x⟩,take,rest⟩ := option_bind_some edge
  cases c <;> try cases rest
  rename_i mode
  cases mode <;> try cases rest
  obtain ⟨_,test,bind⟩ := option_bind_some rest
  obtain ⟨ty,choice⟩ := (Bool.and_eq_true _ _).mp (passed test)
  cases of_decide_eq_true ty
  have cl := act.capsClosed _ _ (Ctx.take_inv take).1
  have cell := ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp cl).1).2
  refine replace_cap act take bind True.intro True.intro ?_ True.intro ?_
  · rcases (Bool.or_eq_true _ _).mp choice with eq | eq <;> cases of_decide_eq_true eq <;>
      exact (Bool.and_eq_true _ _).mpr ⟨cell,rfl⟩
  intro w vis
  cases vis with
  | flat den sat =>
    obtain ⟨r,_,span⟩ := sat
    cases Option.some.inj ((uninit_world span.1).symm.trans den)
    rcases (Bool.or_eq_true _ _).mp choice with eq | eq <;> cases of_decide_eq_true eq
    · exact ⟨_,.flat (pad_world span.1 rfl) ⟨_,span.1,span.2.2.1⟩ True.intro True.intro,
        safe_range (fun _ => .init),WorldPerm.slotRange_fpu_uninit_to_share_one _ _ _⟩
    exact ⟨_,.flat (pad_world span.1 rfl) ⟨_,span.1,span.2.2.1⟩ True.intro True.intro,
      fun _ => .same,PCM.fpu_refl _⟩

section Brand
variable {Γ : NomScope} {r n : Nat} {i : Inst}

private theorem fresh_brand (w : WorldPerm) : ∃ n, w.lookup (.brand n) = .empty := by
  have bound : ∀ xs : List (Key × Perm), ∃ n, ∀ k ≥ n,
      SortedFinMap.lookupList xs (.brand k) = Perm.empty := by
    intro xs
    induction xs with
    | nil => exact ⟨0,fun _ _ => rfl⟩
    | cons hd xs ih =>
      obtain ⟨n,h⟩ := ih
      let code := match hd.1 with | .brand j => j | _ => 0
      refine ⟨n+code+1,fun k le => ?_⟩
      rw [SortedFinMap.lookupList]
      split
      · exact h _ (Nat.le_trans (Nat.le_add_right n code) (Nat.le_of_succ_le le))
      split
      · rfl
      rename_i a b
      have eq := LinOrd.eq_of_not_lt_of_not_lt a b
      have same : code = k := by unfold code; rw [eq]
      have lt : code < k := Nat.lt_of_le_of_lt (Nat.le_add_left _ _) le
      exact False.elim (Nat.ne_of_lt lt same)
  obtain ⟨n,h⟩ := bound w.entries
  exact ⟨n,h n (Nat.le_refl _)⟩

private theorem brand_closed {cap : C} (cl : cap.closedIn Γ = true) :
    cap.closedIn (Γ.addNom .brand r) = true := by
  cases cap <;> first | exact cl | skip
  case brand j =>
    by_cases eq : j = r
    · subst j
      exact Γ.memNom_add_same _ _
    exact (Γ.memNom_add_other (.inr eq)).trans cl
  case threadHandle h f σ =>
    have extend : ∀ xs : List (Nat × Nat), (xs.all fun kv => Γ.memNom .brand kv.2) = true →
        (xs.all fun kv => (Γ.addNom .brand r).memNom .brand kv.2) = true := by
      intro xs
      induction xs with
      | nil => exact id
      | cons x xs ih =>
        rw [List.all_cons,List.all_cons,Bool.and_eq_true,Bool.and_eq_true]
        rintro ⟨mem,tail⟩
        refine ⟨?_,ih tail⟩
        by_cases eq : x.2 = r
        · rw [eq,NomScope.memNom_add_same]
        rw [NomScope.memNom_add_other _ (.inr eq)]
        exact mem
    simp only [CapTy.closedIn,NomScope.closedCallSubst,Bool.and_eq_true] at cl ⊢
    obtain ⟨handle,⟨⟨⟨⟨⟨a,b⟩,c⟩,d⟩,e⟩,f⟩,g⟩ := cl
    exact ⟨handle,⟨⟨⟨⟨⟨a,b⟩,extend _ c⟩,d⟩,e⟩,f⟩,g⟩

private theorem brand_val {v z cur eff}
    (sat : ConcValSat p s.heap.raw g.pools log i v z)
    (visible : ValVisible p s.heap g.pools g.atoms log i cur eff v z) :
    ConcValSat p s.heap.raw g.pools log (i.setNom .brand r n) v z ∧
    ValVisible p s.heap g.pools g.atoms log (i.setNom .brand r n) cur eff v z := by
  cases v <;> cases z <;> first | exact ⟨sat,visible⟩ | contradiction

private theorem brand_link {cap cur}
    (lk : CapLinked p.wordWidth s.heap g.pools g.atoms i cur cap) :
    CapLinked p.wordWidth s.heap g.pools g.atoms (i.setNom .brand r n) cur cap := by
  cases cap <;> exact lk

private theorem brand_den {cap tid frame}
    (fresh : Γ.freshNom .brand r = true) (cl : CapTy.closedIn Γ cap = true) :
    denoteFlatCap p.wordWidth (i.setNom .brand r n) tid frame cap = denoteFlatCap p.wordWidth i tid frame cap := by
  cases cap <;> try rfl
  case brand j =>
    have old : Γ.memNom .brand j = true := cl
    rw [denoteFlatCap,Inst.evalNom_extend fresh _ _ old]
    rfl
  case effect e => cases e <;> rfl
  all_goals have st := (InstStable.set_fresh i n fresh).symm
  case mem ty c l h m =>
    cases m with
    | uninit => cases ty <;> rfl
    | read q =>
      cases q with
      | imm => cases ty <;> rfl
      | share =>
        have same := st.evalShare ((Bool.and_eq_true _ _).mp cl).2
        cases ty <;> first | rfl | (dsimp only [denoteFlatCap,ByteRange.flatWorld,Inst.flatMode,Inst.readMode]; rw [same]; rfl)
  case poolCap _ q _ =>
    cases q with
    | imm => rfl
    | share =>
      dsimp only [denoteFlatCap,Inst.readMode]
      rw [st.evalShare ((Bool.and_eq_true _ _).mp cl).2] <;> rfl
  case «opaque» =>
    dsimp only [denoteFlatCap]
    rw [st.evalShare cl]
  case atomic =>
    dsimp only [denoteFlatCap]
    rw [st.evalShare ((Bool.and_eq_true _ _).mp cl).2] <;> rfl
  all_goals
    rename_i m
    cases m with
    | uninit => rfl
    | read q =>
      cases q with
      | imm => rfl
      | share =>
        dsimp only [denoteFlatCap,ByteRange.flatWorld,Inst.flatMode,Inst.readMode]
        rw [st.evalShare ((Bool.and_eq_true _ _).mp cl).2] <;> rfl

private theorem brand_res {cap tid frame cur R}
    (fresh : Γ.freshNom .brand r = true) (cl : CapTy.closedIn Γ cap = true)
    (vis : CapVis p s.heap g.pools g.atoms log R tid frame cur i cap w) :
    CapVis p s.heap g.pools g.atoms log R tid frame cur (i.setNom .brand r n) cap w := by
  cases vis with
  | flat den sat lk ok =>
    refine .flat ?_ ?_ (brand_link lk) ok
    · exact (brand_den fresh cl).trans den
    cases cap <;> exact sat
  | copy sp cp rd elems =>
    refine .copy sp cp ?_ elems
    rename_i q
    cases q with
    | imm => exact rd
    | share =>
      dsimp only [ByteRange.readWorld,Inst.readMode]
      rw [(InstStable.set_fresh i n fresh).symm.evalShare ((Bool.and_eq_true _ _).mp cl).2]
      exact rd
  | own sp lin elems op => exact .own sp lin elems op
  | reclaimCopy den id get mode sp copy elems seen disj =>
    exact .reclaimCopy ((brand_den fresh cl).trans den) id get mode sp copy elems seen disj
  | reclaimOwn den id get mode sp lin elems seen inner =>
    exact .reclaimOwn den id get mode sp lin elems seen inner
  | packCap ref sat lin caps own => exact .packCap ref sat lin caps own

private theorem brand_list {xs : CapPorts} {tid frame cur R}
    (fresh : Γ.freshNom .brand r = true) (cl : ∀ k c, (k,c) ∈ xs → c.closedIn Γ = true)
    (vis : CapListVis p s.heap g.pools g.atoms log R tid frame cur i (xs.map Prod.snd) w) :
    CapListVis p s.heap g.pools g.atoms log R tid frame cur (i.setNom .brand r n) (xs.map Prod.snd) w := by
  induction xs generalizing w with
  | nil => cases vis; exact .nil
  | cons h xs ih =>
    cases vis with
    | cons hd tl op =>
      exact .cons (brand_res (s := s) (g := g) fresh (cl h.1 h.2 (.head _)) hd)
        (ih (fun _ _ m => cl _ _ (.tail _ m)) tl) op

private theorem new_brand {k} (act : Active p types s g g.log t a.toActivation)
    (factor : ∃ rest, PCM.op a.frameWorld rest = some g.globalWorld)
    (edge : Verify.ghost env a.ctx (.brandNew r k) = some y) : Update p types s g t a y := by
  obtain ⟨_,test,bind⟩ := option_bind_some edge
  have fresh := passed test
  obtain ⟨freshId,free⟩ := fresh_brand g.globalWorld
  have allowed : ∀ f : Perm × Perm, PCM.op f.1 f.2 = some (g.globalWorld.lookup (.brand freshId)) →
      ∃ d, PCM.op (Perm.share .one) f.1 = some d := by
    rintro ⟨v,u⟩ op
    rw [free] at op
    change PCM.op v u = some Perm.empty at op
    cases v with
    | empty => exact ⟨_,rfl⟩
    | uninit => rw [Perm.exclusive_uninit _ _ op] at op; cases op
    | imm => cases perm_op_imm_left op
    | share => obtain ⟨_,bad⟩ := perm_op_share_left op; cases bad
    | atomic => obtain ⟨_,bad⟩ := perm_op_atomic_left op; cases bad
  obtain ⟨w,op,safe,fits⟩ := mint .brand allowed factor
  let i := a.inst.setNom .brand r freshId
  let x := {a.ctx with names := a.ctx.names.addNom .brand r}
  have wx : CtxWf x := ⟨act.context.floor,act.context.count,act.context.top,act.context.closed⟩
  have ed := EditOk.bind wx bind True.intro
  have token : CapVis p s.heap g.pools g.atoms g.log (OwnedEntry p s.heap g.pools g.atoms g.log)
      t.tid t.frameId t.curView i (.brand r) (.brandPerm freshId) := by
    refine .flat ?_ True.intro True.intro True.intro
    rw [denoteFlatCap,Inst.evalNom_set_same]; rfl
  have prod := brand_list (s := s) (g := g) (n := freshId) fresh
    (fun _ _ m => act.capsClosed _ _ (Ctx.mem_liveCaps.mp m)) act.resources
  refine ⟨i,w,⟨fun _ _ h => by rw [Ctx.val,ed.vs]; exact h,
    by rw [ed.names]; exact ScopeIncl.add ..,(InstStable.set_fresh _ freshId fresh).keeps⟩,ed.joins,ed.loop,fun _ _ _ _ h => ⟨ed.old _ _ h _root_.id, rfl⟩,safe,fits,?_⟩
  intro l le cur ty
  refine ⟨cur.func,ty,ed.wf wx,?_,?_,⟨?_,act.realizes.2⟩,?_,?_,?_,ed.stack (i := i) cur.stack⟩
  · intro j v val
    unfold Ctx.val at val
    rw [ed.vs] at val
    rw [ed.names]
    have cl := act.valsClosed _ _ val
    cases v <;> exact cl
  · intro j c cap
    rw [ed.names]
    rcases from_bind wx bind cap with rfl | old
    · exact NomScope.memNom_add_same _ _ _
    exact brand_closed (act.capsClosed _ _ old)
  · intro sort v mem
    by_cases same : sort = .brand ∧ v = r
    · obtain ⟨rfl,rfl⟩ := same
      exact ⟨_,Inst.evalNom_set_same ..⟩
    obtain ⟨z,get⟩ := act.realizes.1 _ _ mem
    refine ⟨z,(Inst.evalNom_set_other _ _ ?_).trans get⟩
    by_cases h : sort = .brand
    · exact .inr (fun hv => same ⟨h,hv⟩)
    exact .inl h
  · intro j v val
    unfold Ctx.val at val
    rw [ed.vs] at val
    obtain ⟨z,get,sat,vis⟩ := cur.regsSat _ _ val
    exact ⟨z,get,brand_val (s := s) (g := g) sat vis⟩
  · rw [Ctx.bindC_liveCaps bind wx.floor,List.map_cons]
    exact .cons (token.mono_log le (fun _ e => e.mono_log le))
      (prod.mono_log le (fun _ e => e.mono_log le)) op
  · intro j c cap
    rcases from_bind wx bind cap with rfl | old
    · exact True.intro
    exact brand_link (s := s) (g := g) (act.linked _ _ old)

end Brand

end Framing

section Pod
variable {heap : RawHeap} {loc off n : Nat} {u : ElemTy Nat} {ps : List Nat}

private theorem all_at {α} {xs : List α} {f : α → Bool} (ok : xs.all f = true) :
    ∀ x ∈ xs, f x = true := by
  induction xs with
  | nil => intro x m; cases m
  | cons a xs ih =>
    obtain ⟨hd,tl⟩ := (Bool.and_eq_true _ _).mp ok
    intro x m
    rcases List.mem_cons.mp m with rfl | m
    · exact hd
    exact ih tl _ m

private theorem all_intro {α} {xs : List α} {f : α → Bool} (ok : ∀ x ∈ xs, f x = true) :
    xs.all f = true := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    exact (Bool.and_eq_true _ _).mpr ⟨ok a (.head _),ih (fun _ m => ok _ (.tail _ m))⟩

inductive Plain (sc : Schema) : {P : Type} → ElemTy P → Prop where
  | bits {P : Type} {b a} : Plain sc (P := P) (.bits b a)
  | data {P : Type} {k ps cl arm} :
      sc.lookup? k = some cl → cl.disc = .unit → cl.arms = [arm] → arm.pads = [] →
      (∀ f ∈ arm.fields, Plain sc f.ty) → Plain sc (P := P) (.data k ps)

theorem plain_of_pod {P : Type} {ty : ElemTy P} (pod : ty.isPod p.schema = true) :
    Plain p.schema ty ∧ ty.isCopy p.schema p.packs = true := by
  unfold ElemTy.isPod at pod
  unfold ElemTy.isCopy
  generalize p.schema.length = fuel at pod ⊢
  induction fuel generalizing P ty with
  | zero =>
    cases ty with
    | bits => exact ⟨.bits,rfl⟩
    | _ => cases pod
  | succ n ih =>
    cases ty with
    | bits => exact ⟨.bits,rfl⟩
    | pack => cases pod
    | data k ps =>
      change (p.schema.lookup? k).any _ = true at pod
      cases lookup : p.schema.lookup? k with
      | none => rw [lookup] at pod; cases pod
      | some cl =>
        rw [lookup,Option.any_some] at pod
        obtain ⟨geom,fields⟩ := (Bool.and_eq_true _ _).mp pod
        change (match cl.disc,cl.arms with
          | .unit,[a] => a.pads.isEmpty
          | _,_ => false) = true at geom
        split at geom
        · rename_i arm disc arms
          have empty : arm.pads = [] := by cases pads : arm.pads <;> rw [pads] at geom <;> first | rfl | contradiction
          have children := all_at (all_at fields arm (by rw [arms]; exact .head _))
          refine ⟨.data lookup disc arms empty ?_,?_⟩
          · intro f m
            have hd := children f m
            cases eq : f.ty <;> rw [eq] at hd
            · exact .bits
            · apply (ih (ty := .data _ _) _).1
              cases n <;> exact hd
            · cases n <;> cases hd
          change (p.schema.lookup? k).any _ = true
          rw [lookup,Option.any_some]
          refine (Bool.and_eq_true _ _).mpr ⟨rfl,all_intro ?_⟩
          intro a mem
          apply all_intro
          intro f m
          have hd := all_at (all_at fields a mem) f m
          cases eq : f.ty <;> rw [eq] at hd
          · cases n <;> rfl
          · rename_i j qs
            have child := ih (ty := ElemTy.data j (P := DeclPool) qs) (by cases n <;> exact hd)
            cases n <;> exact child.2
          · cases n <;> cases hd
        contradiction

private def Initialized (heap : RawHeap) (loc lo hi : Nat) :=
  ∀ k, lo ≤ k → k < hi → ∃ b x, heap.getBlock loc = some b ∧ b.alive = true ∧
    b.bytes.length = b.size ∧ b.bytes[k]? = some (some x)

theorem unmap {α β} {v : Option α} {f : α → β} {b}
    (eq : v.map f = some b) : ∃ a, v = some a ∧ f a = b := by
  cases v with
  | none => cases eq
  | some a => exact ⟨_,rfl,Option.some.inj eq⟩

private theorem initialized_read {bs}
    (read : heap.readBytes loc off n = some bs) : Initialized heap loc off (off+n) := by
  unfold RawHeap.readBytes at read
  split at read
  · contradiction
  rename_i b get
  split at read
  · rename_i ok
    obtain ⟨live,bound,len⟩ := ok
    have le : n ≤ (b.bytes.drop off).length := by
      rw [List.length_drop,len]
      exact Nat.le_sub_of_add_le' bound
    have present : ∀ j < n, ∃ d, ((b.bytes.drop off).take n)[j]? = some (some d) := by
      generalize hx : (b.bytes.drop off).take n = xs at read ⊢
      have size := hx.symm.trans rfl
      have count := (congrArg List.length hx.symm).trans (List.length_take_of_le le)
      clear hx size
      rw [← count]
      clear count
      induction xs generalizing bs with
      | nil => intro j bad; cases bad
      | cons hd xs ih =>
        cases hd with
        | none => cases read
        | some d =>
          change Option.map (d :: ·) _ = some bs at read
          obtain ⟨_,tail,_⟩ := unmap read
          intro j lt
          cases j with
          | zero => exact ⟨_,rfl⟩
          | succ j => exact ih tail j (Nat.lt_of_succ_lt_succ lt)
    intro k lo hi
    have lt : k-off < n := Nat.lt_of_add_lt_add_left
      (show off+(k-off) < off+n by rw [Nat.add_sub_of_le lo]; exact hi)
    obtain ⟨d,h⟩ := present _ lt
    rw [List.getElem?_take,ite_eq_left lt,List.getElem?_drop,Nat.add_sub_of_le lo] at h
    exact ⟨b,d,get,live,len,h⟩
  contradiction

private theorem read_initialized (pos : 0 < n) (ok : Initialized heap loc off (off+n)) :
    ∃ bs, heap.readBytes loc off n = some bs := by
  obtain ⟨b,_,get,live,len,_⟩ := ok off (Nat.le_refl _) (Nat.lt_add_of_pos_right pos)
  have byte : ∀ k, off ≤ k → k < off+n → ∃ d, b.bytes[k]? = some (some d) := by
    intro k low high
    obtain ⟨_,x,h,_,_,found⟩ := ok k low high
    cases Option.some.inj (get.symm.trans h)
    exact ⟨_,found⟩
  have bound : off+n ≤ b.size := by
    rcases Nat.lt_or_ge b.size (off+n) with lt | ge
    · obtain ⟨_,miss⟩ := byte (off+n-1) (Nat.le_sub_of_add_le' (by rw [Nat.add_comm]; exact Nat.add_le_add_left pos off))
        (Nat.sub_lt (Nat.lt_of_le_of_lt (Nat.zero_le _) lt) (Nat.zero_lt_succ _))
      rw [List.getElem?_eq_none (by rw [len]; exact Nat.le_sub_of_add_le lt)] at miss
      cases miss
    exact ge
  have le : n ≤ (b.bytes.drop off).length := by
    rw [List.length_drop,len]; exact Nat.le_sub_of_add_le' bound
  have present : ∀ j < ((b.bytes.drop off).take n).length,
      ∃ d, ((b.bytes.drop off).take n)[j]? = some (some d) := by
    rw [List.length_take_of_le le]
    intro j lt
    rw [List.getElem?_take,ite_eq_left lt,List.getElem?_drop]
    exact byte _ (Nat.le_add_right _ _) (Nat.add_lt_add_left lt off)
  unfold RawHeap.readBytes
  rw [get]
  dsimp only
  rw [ite_eq_left ⟨live,bound,len⟩]
  generalize (b.bytes.drop off).take n = xs at present ⊢
  induction xs with
  | nil => exact ⟨[],rfl⟩
  | cons hd tail ih =>
    obtain ⟨d,hdEq⟩ := present 0 (Nat.zero_lt_succ _)
    cases Option.some.inj hdEq
    obtain ⟨bs,found⟩ := ih (fun j lt => present (j+1) (Nat.succ_lt_succ lt))
    exact ⟨d::bs,congrArg (Option.map (d :: ·)) found⟩

private theorem perm_at {α} {xs ys : List α} {x : α}
    (h : xs.Perm ys) (m : x ∈ xs) : x ∈ ys := by
  induction h with
  | nil => exact m
  | cons _ _ ih =>
    cases m with
    | head => exact .head _
    | tail _ hit => exact .tail _ (ih hit)
  | swap =>
    cases m with
    | head => exact .tail _ (.head _)
    | tail _ hit =>
      cases hit with
      | head => exact .head _
      | tail _ h => exact .tail _ (.tail _ h)
  | trans _ _ left right => exact right (left m)

private theorem covers_byte {limit lo xs k} (til : Tiling limit lo xs) (low : lo ≤ k)
    (high : k < limit) : ∃ x ∈ xs, x.1 ≤ k ∧ k < x.1 + x.2 := by
  induction til with
  | done => exact False.elim (Nat.not_lt_of_ge low high)
  | @next lo n xs _ _ ih =>
    rcases Nat.lt_or_ge k (lo+n) with lt | ge
    · exact ⟨_,.head _,low,lt⟩
    obtain ⟨x,m,h⟩ := ih ge
    exact ⟨x,.tail _ m,h⟩

private theorem field_size {f : FieldLayout} {x cl} (idx : index p = some env)
    (h : FieldAt env cl f x) (res : resolveElem (DeclPool.inst 0 ps) f.ty = some u) :
    u.byteSize? p.wordWidth p.schema = some x.2 := by
  have sz := h.size
  cases ty : f.ty <;> rw [ty] at sz res
  · cases res; exact sz
  · obtain ⟨_,_,eq⟩ := option_bind_some res
    cases eq
    rw [ElemTy.byteSize?,← index_layouts idx]
    exact sz
  obtain ⟨_,_,eq⟩ := option_bind_some res
  cases eq
  rw [← (index_sound idx).prog]; exact sz

variable {vh : ViewHeap} {pools : PoolTable} {atoms : AtomicTable}
    {R : View → PackEntry → Prop} {tid frame : Nat} {v : View} {ex : Bool} {w : WorldPerm}

private theorem field_vis {fs f} (m : f ∈ fs)
    (vis : FieldsVisible p vh pools atoms log R tid frame v ex loc off ps fs w) :
    ∃ u inner, resolveElem (DeclPool.inst 0 ps) f.ty = some u ∧
      ElemVisible p vh pools atoms log R tid frame v ex loc (off+f.off) u inner := by
  induction m generalizing w with
  | head => cases vis with | cons res elem _ _ => exact ⟨_,_,res,elem⟩
  | tail _ _ ih => cases vis with | cons _ _ rest _ => exact ih rest

private theorem plain_initialized {P : Type} {ty : ElemTy P} {resolve : P → Option Nat}
    (idx : index p = some env) (sc : schemaOK env = true)
    (pl : Plain p.schema ty) (res : resolveElem resolve ty = some u)
    (sz : u.byteSize? p.wordWidth p.schema = some n)
    (vis : ElemVisible p vh pools atoms log R tid frame v ex loc off u w) :
    Initialized vh.raw loc off (off+n) := by
  induction pl generalizing off u n w with
  | bits =>
    cases res; cases sz
    cases vis with | bits read => exact initialized_read read
  | @data _ k _ cl arm look disc arms pads _ ih =>
    obtain ⟨qs,_,eq⟩ := option_bind_some res
    cases eq
    rw [ElemTy.byteSize?,look] at sz
    cases sz
    cases vis with
    | data found _ j get fields =>
      cases Option.some.inj (look.symm.trans found)
      rw [disc] at j
      cases j
      rw [arms] at get
      cases get
      have valid := Static.layout_of_get idx sc ((index_layouts idx k).trans look)
      have ag : listGet cl.arms 0 = some arm := by rw [arms]; rfl
      obtain ⟨fs,len,atF,part⟩ := geometry_sound (layout_arm valid ag).1
      rw [disc,pads] at part
      change Partition cl.byteSize 0 (fs ++ []) at part
      rw [List.append_nil] at part
      obtain ⟨ordered,perm,til⟩ := part
      intro j low high
      have lt : j-off < cl.byteSize := Nat.lt_of_add_lt_add_left
        (show off+(j-off) < off+cl.byteSize by rw [Nat.add_sub_of_le low]; exact high)
      obtain ⟨x,m,lo,hi⟩ := covers_byte til (Nat.zero_le _) lt
      obtain ⟨i,getX⟩ := List.getElem?_of_mem (perm_at perm.symm m)
      obtain ⟨ltX,_⟩ := List.getElem?_eq_some_iff.mp getX
      have bound : i < arm.fields.length := by rw [← len]; exact ltX
      have getF := List.getElem?_eq_getElem bound
      obtain ⟨_,hit,fa⟩ := atF i _ getF
      cases Option.some.inj (getX.symm.trans hit)
      have mem := List.mem_of_getElem? getF
      obtain ⟨_,_,resolveF,elem⟩ := field_vis mem fields
      have init := ih _ mem resolveF (field_size idx fa resolveF) elem
      apply init j
      · rw [← fa.offset]
        exact Nat.le_trans (Nat.add_le_add_left lo _) (Nat.le_of_eq (Nat.add_sub_of_le low))
      rw [← fa.offset,Nat.add_assoc]
      have h := Nat.add_lt_add_left hi off
      rw [Nat.add_sub_of_le low] at h
      exact h

private theorem total_map {α β} {f : α → Option β} {xs : List α}
    (ok : ∀ x ∈ xs, ∃ y, f x = some y) : ∃ ys, xs.mapM f = some ys := by
  induction xs with
  | nil => exact ⟨[],rfl⟩
  | cons x xs ih =>
    obtain ⟨y,head⟩ := ok _ (.head _)
    obtain ⟨ys,tail⟩ := ih (fun _ m => ok _ (.tail _ m))
    rw [Verify.mapM_cons,head]
    exact ⟨y :: ys,congrArg (fun z : Option (List β) => z >>= fun l => some (y::l)) tail⟩

private theorem field_resolve {f : FieldLayout} {x cl} (fa : FieldAt env cl f x)
    (arity : ps.length = cl.poolArity) :
    ∃ u, resolveElem (DeclPool.inst 0 ps) f.ty = some u := by
  have avail {rs : List DeclPool}
      (ok : rs.all (fun | .static => true | .param k => decide (k < cl.poolArity)) = true) :
      ∃ qs, rs.mapM (DeclPool.inst 0 ps) = some qs := by
    apply total_map
    intro r m
    cases r with
    | static => exact ⟨_,rfl⟩
    | param k =>
      have lt : k < ps.length := by rw [arity]; exact of_decide_eq_true (all_at ok _ m)
      exact ⟨_,(listGet_eq ps k).trans (List.getElem?_eq_getElem lt)⟩
  have ok := fa.pools
  cases ty : f.ty <;> rw [ty] at ok
  · exact ⟨_,rfl⟩
  · obtain ⟨qs,mapped⟩ := avail ok
    rw [resolveElem,mapped]; exact ⟨_,rfl⟩
  obtain ⟨qs,mapped⟩ := avail ok
  rw [resolveElem,mapped]; exact ⟨_,rfl⟩

private theorem intro_fields {fs : List FieldLayout}
    (ok : ∀ f ∈ fs, ∃ u, resolveElem (DeclPool.inst 0 ps) f.ty = some u ∧
      ElemVisible p vh pools atoms log R tid frame v ex loc (off+f.off) u .empty) :
    FieldsVisible p vh pools atoms log R tid frame v ex loc off ps fs .empty := by
  induction fs with
  | nil => exact .nil
  | cons f fs ih =>
    obtain ⟨_,res,elem⟩ := ok _ (.head _)
    exact .cons res elem (ih (fun _ m => ok _ (.tail _ m))) (PCM.op_unit_left _)

private theorem initialized_plain {P : Type} {ty : ElemTy P} {resolve : P → Option Nat}
    (idx : index p = some env) (sc : schemaOK env = true)
    (pl : Plain p.schema ty) (res : resolveElem resolve ty = some u)
    (valid : validElem env ty = true) (sz : u.byteSize? p.wordWidth p.schema = some n) (pos : 0 < n)
    (init : Initialized vh.raw loc off (off+n)) :
    ElemVisible p vh pools atoms log R tid frame v ex loc off u .empty := by
  induction pl generalizing off u n with
  | bits =>
    cases res; cases sz
    obtain ⟨_,read⟩ := read_initialized pos init
    exact .bits read
  | @data _ k _ cl arm look disc arms pads _ ih =>
    obtain ⟨qs,mapped,eq⟩ := option_bind_some res
    cases eq
    rw [ElemTy.byteSize?,look] at sz
    cases sz
    have get := (index_layouts idx k).trans look
    rw [validElem,get,Option.any_some] at valid
    have arity := (mapM_inv mapped).1.trans (Nat.beq_eq.mp valid)
    have ag : listGet cl.arms 0 = some arm := by rw [arms]; rfl
    refine .data look arity (by rw [disc]; rfl) ag (intro_fields ?_)
    intro f m
    obtain ⟨fs,_,atF,ordered,perm,til⟩ :=
      geometry_sound (layout_arm (Static.layout_of_get idx sc get) ag).1
    obtain ⟨i,getF⟩ := List.getElem?_of_mem m
    obtain ⟨x,hit,fa⟩ := atF i _ getF
    obtain ⟨_,positive,bound⟩ := til.bounds.2 x
      (perm_at perm (List.mem_append_left _ (List.mem_of_getElem? hit)))
    obtain ⟨u',resolveF⟩ := field_resolve fa arity
    refine ⟨_,resolveF,ih f m resolveF fa.valid (field_size idx fa resolveF) positive ?_⟩
    intro j low high
    rw [← fa.offset,Nat.add_assoc] at high
    exact init j (Nat.le_trans (Nat.le_add_right _ _) low)
      (Nat.lt_of_lt_of_le high (Nat.add_le_add_left bound _))

theorem initialized_range {P : Type} {ty : ElemTy P} {resolve : P → Option Nat}
    {hi} (idx : index p = some env) (sc : schemaOK env = true)
    (pl : Plain p.schema ty) (res : resolveElem resolve ty = some u)
    (valid : validElem env ty = true) (sz : u.byteSize? p.wordWidth p.schema = some n) (pos : 0 < n)
    (low : off ≤ hi) (div : n ∣ hi-off) (init : Initialized vh.raw loc off hi) :
    ElemRangeVisible p vh pools atoms log R tid frame v ex ⟨loc,off,hi⟩ u .empty := by
  generalize eq : hi-off = fuel
  induction fuel using Nat.strongRecOn generalizing off with
  | ind fuel ih =>
    rcases Nat.eq_or_lt_of_le low with same | lt
    · subst hi; exact .nil
    have le : off+n ≤ hi := Nat.le_trans
      (Nat.add_le_add_left (Nat.le_of_dvd (Nat.sub_pos_of_lt lt) div) off) (Nat.le_of_eq (Nat.add_sub_of_le low))
    have dec : hi-(off+n) < fuel := by
      rw [← eq,Nat.sub_add_eq]; exact Nat.sub_lt (Nat.sub_pos_of_lt lt) pos
    refine .cons sz pos (initialized_plain idx sc pl res valid sz pos ?_)
      (ih _ dec le ?_ ?_ rfl) (PCM.op_unit_left _)
    · exact fun k a b => init k a (Nat.lt_of_lt_of_le b le)
    · rw [Nat.sub_add_eq]; exact Nat.dvd_sub div (Nat.dvd_refl _)
    exact fun k a b => init k (Nat.le_trans (Nat.le_add_right _ _) a) b

theorem range_initialized {P : Type} {ty : ElemTy P} {resolve : P → Option Nat}
    {hi} (idx : index p = some env) (sc : schemaOK env = true)
    (pl : Plain p.schema ty) (res : resolveElem resolve ty = some u)
    (vis : ElemRangeVisible p vh pools atoms log R tid frame v ex ⟨loc,off,hi⟩ u w) :
    Initialized vh.raw loc off hi := by
  intro k low high
  generalize eq : k-off = fuel
  induction fuel using Nat.strongRecOn generalizing off w with
  | ind fuel ih =>
    cases vis with
    | nil => exact False.elim (Nat.not_lt_of_ge low high)
    | @cons _ _ _ _ _ n _ _ _ bytes pos elem rest _ =>
      rcases Nat.lt_or_ge k (off+n) with lt | ge
      · exact plain_initialized idx sc pl res bytes elem k low lt
      have dec : k-(off+n) < fuel := by
        rw [← eq,Nat.sub_add_eq]
        exact Nat.sub_lt (Nat.sub_pos_of_lt (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right pos) ge)) pos
      exact ih _ dec rest ge rfl

private theorem byte_range {P : Type} {ty : ElemTy P} {resolve : P → Option Nat}
    {r : ByteRange} (idx : index p = some env) (sc : schemaOK env = true)
    (pl : Plain p.schema ty) (res : resolveElem resolve ty = some u) (le : r.lo ≤ r.hi)
    (vis : ElemRangeVisible p vh pools atoms log R tid frame v ex r u w) :
    ElemRangeVisible p vh pools atoms log R tid frame v false r (.bits (.int .u8) true) .empty := by
  exact initialized_range (ty := byte) (resolve := fun _ => some 0) (n := 1) idx sc .bits rfl
    (by change env.wordWidth.admitsInt .u8 = true; cases env.wordWidth <;> decide) rfl (Nat.zero_lt_succ _) le (Nat.one_dvd _) (range_initialized idx sc pl res vis)

private theorem uncast_derived {i : Inst} {ty : E} {r : ByteRange} {h : RawHeap} {b}
    (pod : ty.isPod p.schema = true) (res : resolveElem i.poolId ty = some u)
    (get : h.getBlock r.loc = some b) (le : r.lo ≤ r.hi) :
    RwDerived p h r u r (.bits (.int .u8) true) := by
  have pod' : u.isPod p.schema = true := by
    cases ty with
    | bits => cases res; rfl
    | _ =>
      obtain ⟨_,_,eq⟩ := option_bind_some res
      cases eq; exact pod
  exact .pod (a := 1) (s := 1) pod' rfl rfl (Nat.le_refl _) le
      (Nat.le_refl _) rfl ⟨_,get,Nat.zero_lt_succ _,Nat.mod_one _⟩ rfl (Nat.zero_lt_succ _) (Nat.mod_one _)

private theorem uncast_backing {i : Inst} {ty : E} {pid r}
    (idx : index p = some env) (sc : schemaOK env = true)
    (pod : ty.isPod p.schema = true) (res : resolveElem i.poolId ty = some u)
    (back : PoolPtrBackedWith p vh pools atoms log R pid r u v) :
    PoolPtrBackedWith p vh pools atoms log R pid r (.bits (.int .u8) true) v := by
  obtain ⟨_,get,_,le,_⟩ := back.block
  have pl := (plain_of_pod (p := p) pod).1
  refine ⟨back.block,fun e => ⟨rfl,byte_range idx sc pl res le (back.static e).2.1,
    (back.static e).2.2⟩,?_⟩
  intro pe find live
  have ok := back.dynamic pe find live
  cases mode : pe.mode <;> rw [mode] at ok
  · refine ⟨ok.1,?_,byte_range idx sc pl res le ok.2.2.1,ok.2.2.2⟩
    intro lt
    obtain ⟨slice,mem,derived⟩ := ok.2.1 lt
    exact ⟨slice,mem,.trans derived (uncast_derived pod res get le)⟩
  obtain ⟨⟨_,vis,_,⟨q,owner,sync,total,_,dom,look,alive,ro,prod,_⟩,_⟩,rest⟩ := ok
  exact ⟨⟨_,byte_range idx sc pl res le vis,fun _ => rfl,
    ⟨q,owner,sync,total,total,dom,look,alive,ro,prod,PCM.op_unit_left _⟩,WorldVisible.empty _ _⟩,rest⟩

private theorem pool_uncast {d r} (idx : index p = some env) (sc : schemaOK env = true)
    (act : Active p types s g g.log t a.toActivation)
    (edge : Verify.ghost env a.ctx (.uncastMem d r none) = some y) :
    ∃ rs ds, (∀ ft, Conc.ghost p.wordWidth ft s {t with expr := next} (.uncastMem d r none) =
      some (s,resume t next rs ds,.ghost)) ∧ Local p types s g t a y rs ds := by
  obtain ⟨v,val,h⟩ := option_bind_some edge
  cases v <;> try cases h
  rename_i ty owner l hi
  cases owner <;> try cases h
  obtain ⟨_,test,bind⟩ := option_bind_some h
  have pod : ty.isPod p.schema = true := by rw [← (index_sound idx).prog]; exact passed test
  obtain ⟨z,get,_⟩ := act.regsSat _ _ val
  refine ⟨t.regs.insert d z,t.deps.set d (t.deps.get r) (t.deps.get_le r),?_,
    local_bind bind (fun _ ne => dep_ne _ ne _ _) ?_ act⟩
  · intro ft
    rw [Conc.ghost,ThreadState.moves]
    dsimp only [List.length,List.zip,List.zipWith,List.foldlM,bind,Option.bind,guard,pure,
      Bool.true_eq,ite_true]
    rw [get]
    rfl
  intro l' cur
  obtain ⟨z',gz,sat,vis⟩ := cur.regsSat _ _ val
  cases Option.some.inj (get.symm.trans gz)
  rw [RegDep.get_set]
  obtain ⟨both,ends⟩ := (Bool.and_eq_true _ _).mp (cur.valsClosed _ _ val)
  refine ⟨(Bool.and_eq_true _ _).mpr ⟨(Bool.and_eq_true _ _).mpr
    ⟨rfl,((Bool.and_eq_true _ _).mp both).2⟩,ends⟩,?_⟩
  cases z with
  | ptr loc off =>
    obtain ⟨b,stop,_,_,getB,owner,lo,high,le,bound,_⟩ := sat
    obtain ⟨pid,_,u,id,left,right,res,back⟩ := vis
    cases Option.some.inj (high.symm.trans right)
    exact ⟨⟨b,stop,1,1,getB,owner,lo,high,le,bound,rfl,Nat.mod_one _,rfl,
      Nat.zero_lt_succ _,Nat.mod_one _⟩,pid,stop,_,id,left,high,rfl,
      fun live => uncast_backing idx sc pod res (back live)⟩
  | _ => cases sat

end Pod

section PoolNames
variable {Γ : NomScope} {i : Inst} {m : SortedMap Nat Nat} {pr : PoolRef} {pid : Nat}
    {ty : E} {u : ElemTy Nat} {w : WorldPerm} {cur : View}

private def adopt (i : Inst) (m : SortedMap Nat Nat) : Inst :=
  {i with noms := {i.noms with pool := m}}

private structure Extends (Γ : NomScope) (i : Inst) (m : SortedMap Nat Nat) : Prop where
  old : ∀ r n, Γ.memNom .pool r = true → i.noms.pool.find? r = some n → m.find? r = some n
  defined : ∀ r n, i.noms.pool.find? r = some n → ∃ k, m.find? r = some k

private theorem Extends.keeps (e : Extends Γ i m) : InstKeeps Γ i (adopt i m) := by
  refine ⟨?_,fun _ _ _ => id,fun _ _ => rfl⟩
  intro s k n cl hit
  cases s <;> first | exact hit | exact e.old _ _ cl hit

private theorem Extends.pool (e : Extends Γ i m) (cl : Γ.closedPoolRef pr = true)
    (id : i.poolId pr = some pid) : (adopt i m).poolId pr = some pid := by
  cases pr with
  | static => exact id
  | var r =>
    cases get : i.evalNom .pool r with
    | none => rw [Inst.poolId,Inst.evalPoolRef,get] at id; cases id
    | some n =>
      have hit : (adopt i m).evalNom .pool r = some n := e.old r n cl get
      rw [Inst.poolId,Inst.evalPoolRef,hit]
      rw [Inst.poolId,Inst.evalPoolRef,get] at id
      exact id

private theorem Extends.pools {ps qs} (e : Extends Γ i m) (cl : List.all ps Γ.closedPoolRef = true)
    (h : ps.mapM i.poolId = some qs) : ps.mapM (adopt i m).poolId = some qs := by
  induction ps generalizing qs with
  | nil => exact h
  | cons r rs ih =>
    obtain ⟨hd,tl⟩ := (Bool.and_eq_true _ _).mp cl
    rw [Verify.mapM_cons] at h ⊢
    obtain ⟨_,key,rest⟩ := option_bind_some h
    obtain ⟨_,ids,eq⟩ := option_bind_some rest
    rw [e.pool hd key,Option.bind_eq_bind,Option.bind_some,ih tl ids]
    exact eq

private theorem Extends.elem (e : Extends Γ i m) (cl : ty.closedIn Γ = true)
    (res : resolveElem i.poolId ty = some u) : resolveElem (adopt i m).poolId ty = some u := by
  cases ty with
  | bits => exact res
  | _ =>
    obtain ⟨_,ids,eq⟩ := option_bind_some res
    rw [resolveElem,e.pools cl ids]
    exact eq

private theorem Extends.ref {k ps pv en} (e : Extends Γ i m) (cl : List.all ps Γ.closedPoolRef = true)
    (r : LogRef log i k ps pv en) : LogRef log (adopt i m) k ps pv en := by
  obtain ⟨j,h,get,eq,ids⟩ := r
  exact ⟨j,h,get,eq,e.pools cl ids⟩

private theorem Extends.span {c l h r heap} (e : Extends Γ i m) (cl : ty.closedIn Γ = true)
    (sp : Span p heap i ty c l h r u) : Span p heap (adopt i m) ty c l h r u :=
  ⟨sp.1,e.elem cl sp.2.1,sp.2.2⟩

private theorem Extends.link {cap} (e : Extends Γ i m) (cl : CapTy.closedIn Γ cap = true)
    (lk : CapLinked p.wordWidth s.heap g.pools g.atoms i cur cap) :
    CapLinked p.wordWidth s.heap g.pools g.atoms (adopt i m) cur cap := by
  cases cap with
  | poolCap =>
    obtain ⟨_,key,more⟩ := lk
    exact ⟨_,e.pool ((Bool.and_eq_true _ _).mp cl).1 key,more⟩
  | poolDead =>
    obtain ⟨_,pe,key,more⟩ := lk
    exact ⟨_,pe,e.pool cl key,more⟩
  | reclaim =>
    obtain ⟨_,pe,_,r,key,get,res,more⟩ := lk
    simp only [CapTy.closedIn,Bool.and_eq_true] at cl
    obtain ⟨⟨⟨pool,elem⟩,_⟩,_⟩ := cl
    exact ⟨_,pe,_,r,e.pool pool key,get,e.elem elem res,more⟩
  | atomic atTy =>
    obtain ⟨k,b,r,get,br,loc,off,width,shape⟩ := lk
    refine ⟨k,b,r,get,br,loc,off,width,?_⟩
    cases atTy with
    | ptr =>
      obtain ⟨qs,ids,eq⟩ := shape
      exact ⟨qs,e.pools ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp cl).1).1 ids,eq⟩
    | _ => exact shape
  | _ => trivial

private theorem Extends.share {q} (_e : Extends Γ i m) (cl : ShareExpr.varsIn Γ.shares q = true) :
    (adopt i m).evalShare q = i.evalShare q := by
  have st : InstStable {shares := Γ.shares} (adopt i m) i :=
    ⟨fun sort n h => (by cases sort <;> cases h),fun _ _ => rfl,fun _ _ => rfl⟩
  exact st.evalShare cl

private theorem Extends.den {cap tid frame} (e : Extends Γ i m) (cl : CapTy.closedIn Γ cap = true)
    (den : denoteFlatCap p.wordWidth i tid frame cap = some w) :
    denoteFlatCap p.wordWidth (adopt i m) tid frame cap = some w := by
  cases cap <;> try exact den
  case effect effect => cases effect <;> exact den
  case poolDead =>
    obtain ⟨_,key,eq⟩ := option_bind_some den
    rw [denoteFlatCap,e.pool cl key]; exact eq
  case poolCap _ q _ =>
    obtain ⟨_,key,eq⟩ := option_bind_some den
    obtain ⟨pr,cl⟩ := (Bool.and_eq_true _ _).mp cl
    rw [denoteFlatCap,e.pool pr key,Option.bind_eq_bind,Option.bind_some]
    cases q with
    | imm => exact eq
    | share => dsimp only [Inst.readMode]; rw [e.share cl]; exact eq
  case «opaque» =>
    rw [denoteFlatCap,e.share cl]; exact den
  case atomic =>
    obtain ⟨_,br,rest⟩ := option_bind_some den
    obtain ⟨_,guard,rest⟩ := option_bind_some rest
    have same := e.share ((Bool.and_eq_true _ _).mp cl).2
    rw [denoteFlatCap,show (adopt i m).byteRange _ _ _ = _ from br,
      Option.bind_eq_bind,Option.bind_some,guard,Option.bind_eq_bind,Option.bind_some,same]
    exact rest
  case reclaim _ _ _ _ _ perm =>
    obtain ⟨_,br,rest⟩ := option_bind_some den
    obtain ⟨_,key,rest⟩ := option_bind_some rest
    simp only [CapTy.closedIn,Bool.and_eq_true] at cl
    rw [denoteFlatCap,show (adopt i m).byteRange _ _ _ = _ from br,
      Option.bind_eq_bind,Option.bind_some,e.pool cl.1.1.1 key,Option.bind_eq_bind,Option.bind_some]
    cases perm with
    | uninit => exact rest
    | read q =>
      cases q with
      | imm => exact rest
      | share =>
        dsimp only [Inst.flatMode,Inst.readMode]
        rw [e.share cl.2]; exact rest
  case mem ty _ _ _ perm =>
    cases perm with
    | uninit => cases ty <;> exact den
    | read q =>
      cases q with
      | imm => cases ty <;> exact den
      | share =>
        have same := e.share ((Bool.and_eq_true _ _).mp cl).2
        cases ty <;> first | exact den | (dsimp only [denoteFlatCap,ByteRange.flatWorld,Inst.flatMode,Inst.readMode]; rw [same]; exact den)
  all_goals
    rename_i perm
    cases perm with
    | uninit => exact den
    | read q =>
      cases q with
      | imm => exact den
      | share =>
        dsimp only [denoteFlatCap,ByteRange.flatWorld,Inst.flatMode,Inst.readMode]
        rw [e.share ((Bool.and_eq_true _ _).mp cl).2]; exact den

private theorem Extends.flat {cap tid frame} (e : Extends Γ i m) (cl : CapTy.closedIn Γ cap = true)
    (den : denoteFlatCap p.wordWidth i tid frame cap = some w) (sat : FlatSat p s.heap.raw i cap) :
    FlatSat p s.heap.raw (adopt i m) cap := by
  cases cap <;> try exact sat
  case mem ty _ _ _ perm =>
    cases perm with
    | uninit =>
      obtain ⟨r,u,sp⟩ := sat
      exact ⟨r,u,e.span ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp cl).1).1 sp⟩
    | read => exact sat
  case poolCap =>
    obtain ⟨_,key,_⟩ := option_bind_some den
    have key' := e.pool ((Bool.and_eq_true _ _).mp cl).1 key
    intro eq
    rw [Inst.poolId,eq] at key'
    cases key'
    apply sat
    rw [Inst.poolId] at key
    obtain ⟨r,get,eq'⟩ := unmap key
    cases r with
    | static => exact get
    | var => cases eq'
  case poolDead pr =>
    obtain ⟨n,h⟩ := sat
    have id := e.pool (pid := n+1) cl (by rw [Inst.poolId,h]; rfl)
    rw [Inst.poolId] at id
    obtain ⟨r,get,eq⟩ := unmap id
    cases r with
    | static => cases eq
    | var => exact ⟨_,get⟩
  case reclaim pr =>
    obtain ⟨⟨n,h⟩,rest⟩ := sat
    simp only [CapTy.closedIn,Bool.and_eq_true] at cl
    have id := e.pool (pid := n+1) cl.1.1.1 (by rw [Inst.poolId,h]; rfl)
    rw [Inst.poolId] at id
    obtain ⟨r,get,eq⟩ := unmap id
    cases r with
    | static => cases eq
    | var => exact ⟨⟨_,get⟩,rest⟩

private theorem Extends.res {cap tid frame R} (e : Extends Γ i m) (cl : CapTy.closedIn Γ cap = true)
    (vis : CapVis p s.heap g.pools g.atoms log R tid frame cur i cap w) :
    CapVis p s.heap g.pools g.atoms log R tid frame cur (adopt i m) cap w := by
  cases vis with
  | flat den sat lk ok =>
    exact .flat (e.den cl den) (e.flat (s := s) cl den sat) (e.link (s := s) (g := g) cl lk) ok
  | copy sp cp rd elems =>
    obtain ⟨both,sh⟩ := (Bool.and_eq_true _ _).mp cl
    refine .copy (e.span ((Bool.and_eq_true _ _).mp both).1 sp) cp ?_ elems
    rename_i q
    cases q with
    | imm => exact rd
    | share =>
      dsimp only [ByteRange.readWorld,Inst.readMode]
      rw [e.share sh]
      exact rd
  | own sp lin elems op =>
    exact .own (e.span ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp cl).1).1 sp) lin elems op
  | reclaimCopy den id get mode sp copy elems seen disj =>
    have cl' := cl
    simp only [CapTy.closedIn,Bool.and_eq_true] at cl'
    exact .reclaimCopy (e.den cl den) (e.pool cl'.1.1.1 id) get mode
      (e.span cl'.1.1.2 sp) copy elems seen disj
  | reclaimOwn den id get mode sp lin elems seen inner =>
    have cl' := cl
    simp only [CapTy.closedIn,Bool.and_eq_true] at cl'
    exact .reclaimOwn (e.den cl den) (e.pool cl'.1.1.1 id) get mode
      (e.span cl'.1.1.2 sp) lin elems seen inner
  | packCap ref sat lin caps own =>
    exact .packCap (e.ref ((Bool.and_eq_true _ _).mp cl).2 ref) sat lin caps own

private theorem Extends.list {xs : CapPorts} {tid frame R} (e : Extends Γ i m)
    (cl : ∀ k c, (k,c) ∈ xs → c.closedIn Γ = true)
    (vis : CapListVis p s.heap g.pools g.atoms log R tid frame cur i (xs.map Prod.snd) w) :
    CapListVis p s.heap g.pools g.atoms log R tid frame cur (adopt i m) (xs.map Prod.snd) w := by
  induction xs generalizing w with
  | nil => cases vis; exact .nil
  | cons h xs ih =>
    cases vis with
    | cons hd tl op =>
      exact .cons (e.res (s := s) (g := g) (cl h.1 h.2 (.head _)) hd)
        (ih (fun _ _ m => cl _ _ (.tail _ m)) tl) op

private theorem Extends.eval (e : Extends Γ i m) (cl : Γ.closedPoolRef pr = true)
    (id : i.poolId pr = some pid) : (adopt i m).evalPoolRef pr = i.evalPoolRef pr := by
  have id' := e.pool cl id
  obtain ⟨r,get,eq⟩ := unmap id
  obtain ⟨r',get',eq'⟩ := unmap id'
  have same := eq.trans eq'.symm
  rw [get,get']
  cases r <;> cases r' <;> cases same <;> rfl

private theorem closure_pools {ps args formals xs idx}
    (arg : ListMatches (ClosureArg formals ((pr,idx)::xs)) args ps)
    (cl : (Γ.closedPoolRef pr && xs.all (fun e => Γ.closedPoolRef e.1)) = true) :
    ps.all Γ.closedPoolRef = true := by
  induction args generalizing ps with
  | nil => cases ps <;> first | rfl | cases arg
  | cons a args ih =>
    cases ps with
    | nil => cases arg
    | cons q ps =>
      refine (Bool.and_eq_true _ _).mpr ⟨?_,ih arg.2⟩
      rcases arg.1 with ⟨_,rfl⟩ | ⟨_,_,_,_,m,_,rfl⟩
      · rfl
      exact all_at (xs := (pr,idx)::xs) (f := fun e => Γ.closedPoolRef e.1) cl _ m

private theorem Extends.value {v z eff} (e : Extends Γ i m) (cl : ValTy.closedIn Γ v = true)
    (sat : ConcValSat p s.heap.raw g.pools log i v z)
    (vis : ValVisible p s.heap g.pools g.atoms log i cur eff v z) :
    ConcValSat p s.heap.raw g.pools log (adopt i m) v z ∧
    ValVisible p s.heap g.pools g.atoms log (adopt i m) cur eff v z := by
  cases v
  case bits rep => cases rep <;> cases z <;> exact ⟨sat,vis⟩
  all_goals cases z <;> first | exact ⟨sat,vis⟩ | contradiction | skip
  case ptr.ptr ty owner _ _ _ _ =>
    cases owner with
    | cell => exact ⟨sat,vis⟩
    | pool =>
      obtain ⟨⟨ct,cp⟩,_⟩ := (by simpa only [ValTy.closedIn,Bool.and_eq_true] using cl : _ ∧ _)
      obtain ⟨_,stop,_,id,left,right,res,back⟩ := vis
      obtain ⟨b,h,a,n,get,own,rest⟩ := sat
      refine ⟨⟨b,h,a,n,get,?_,rest⟩,_,stop,_,e.pool cp id,left,right,e.elem ct res,back⟩
      change (match (adopt i m).evalPoolRef _ with
        | some .static => b.isStatic = true | some (.var _) => True | none => False)
      rw [e.eval cp id]; exact own
  case closure.ptr =>
    have cp := ((Bool.and_eq_true _ _).mp cl).1
    obtain ⟨_,t,ps,k,l,reps,pd,code,sig,impl,env,args,a,b,_,id,spec,res,al,back⟩ := vis
    obtain ⟨blk,get,lt,owner⟩ := sat
    refine ⟨⟨blk,get,lt,?_⟩,_,t,ps,k,l,reps,pd,code,sig,impl,env,args,a,b,_,e.pool cp id,
      spec,?_,al,back⟩
    · change (match (adopt i m).evalPoolRef _ with
        | some .static => blk.isStatic = true | some (.var _) => True | none => False)
      rw [e.eval cp id]; exact owner
    apply e.elem _ res
    exact closure_pools spec.argsMap cl
  all_goals
    obtain ⟨en,ref,eq,rest⟩ := vis
    simp only [ValTy.closedIn,Bool.and_eq_true] at cl
    have r := e.ref cl.1.2 ref.toLogRef
    refine ⟨⟨en,r.toDom,?_⟩,en,r.toDomAt,eq,?_⟩
    · first | exact eq | obtain ⟨_,_,_,lt⟩ := sat; exact ⟨eq,lt⟩
    split at rest
    · exact rest
    obtain ⟨_,id,fr⟩ := rest
    exact ⟨_,e.pool cl.2 id,fr⟩

private theorem Extends.active (e : Extends a.ctx.names a.inst m)
    (act : Active p types s g log t a.toActivation) :
    Active p types s g log t {a.toActivation with inst := adopt a.inst m} := by
  refine ⟨act.func,act.agreement,act.context,act.valsClosed,act.capsClosed,⟨?_,act.realizes.2⟩,?_,
    e.list (s := s) (g := g) (fun _ _ h => act.capsClosed _ _ (Ctx.mem_liveCaps.mp h)) act.resources,
    fun _ _ h => e.link (s := s) (g := g) (act.capsClosed _ _ h) (act.linked _ _ h),act.stack⟩
  · intro sort v mem
    obtain ⟨n,get⟩ := act.realizes.1 _ _ mem
    cases sort <;> first | exact ⟨n,get⟩ | exact e.defined _ n get
  intro r v val
  obtain ⟨z,get,sat,vis⟩ := act.regsSat _ _ val
  exact ⟨z,get,e.value (s := s) (g := g) (act.valsClosed _ _ val) sat vis⟩

private theorem fill_pools (i : Inst) (Γ : NomScope) (rs : List PoolRef) :
    ∃ m, Extends Γ i m ∧ ∀ r ∈ rs, ∃ n, (adopt i m).poolId r = some n := by
  suffices ∃ m : SortedMap Nat Nat, (∀ k n, i.noms.pool.find? k = some n → m.find? k = some n) ∧
      ∀ k, PoolRef.var k ∈ rs → ∃ n, m.find? k = some n by
    obtain ⟨m,kept,full⟩ := this
    refine ⟨m,⟨fun k n _ => kept k n,fun k n h => ⟨n,kept k n h⟩⟩,?_⟩
    intro r mem
    cases r with
    | static => exact ⟨_,rfl⟩
    | var k =>
      obtain ⟨n,get⟩ := full _ mem
      have hit : (adopt i m).evalNom .pool k = some n := get
      rw [Inst.poolId,Inst.evalPoolRef,hit]
      cases n <;> exact ⟨_,rfl⟩
  induction rs with
  | nil => exact ⟨i.noms.pool,fun _ _ => id,fun _ h => nomatch h⟩
  | cons r rs ih =>
    obtain ⟨m,kept,full⟩ := ih
    cases r with
    | static =>
      refine ⟨m,kept,fun k h => full _ ?_⟩
      cases h with | tail _ h => exact h
    | var x =>
      cases get : m.find? x with
      | some n =>
        refine ⟨m,kept,fun k h => ?_⟩
        cases h with
        | head => exact ⟨_,get⟩
        | tail _ h => exact full _ h
      | none =>
        refine ⟨m.insert x 0,fun k n h => ?_,fun k h => ?_⟩
        · have ne : k ≠ x := by intro eq; subst k; rw [kept _ _ h] at get; cases get
          exact (SortedMap.find?_insert_ne _ _ ne).trans (kept _ _ h)
        by_cases eq : k = x
        · subst k; exact ⟨_,SortedMap.find?_insert_same ..⟩
        have mem : PoolRef.var k ∈ rs := (List.mem_cons.mp h).resolve_left
          (fun same => eq (PoolRef.var.inj same))
        obtain ⟨n,found⟩ := full k mem
        exact ⟨n,(SortedMap.find?_insert_ne _ _ eq).trans found⟩

private theorem fill_element (i : Inst) (Γ : NomScope) (ty : E) :
    ∃ m u, Extends Γ i m ∧ resolveElem (adopt i m).poolId ty = some u := by
  cases ty with
  | bits => exact ⟨i.noms.pool,_,⟨fun _ _ _ => id,fun _ _ h => ⟨_,h⟩⟩,rfl⟩
  | data _ rs | pack _ rs _ =>
    obtain ⟨m,e,all⟩ := fill_pools i Γ rs
    obtain ⟨_,eq⟩ := total_map all
    refine ⟨m,?_,e,?_⟩
    all_goals first | (rw [resolveElem,eq]; rfl) | skip

end PoolNames

section CellCast
variable {i : Inst} {ty src : E} {u : ElemTy Nat} {c : CellVar} {l h : PosExpr}
    {perm : MemPerm} {w : WorldPerm} {heap : RawHeap} {z : RawVal}

private theorem found_loc {b loc} (get : RawHeap.getBlock heap loc = some b) : b.loc = loc := by
  let block (xs : List AllocBlock) := RawHeap.getBlock {blocks := xs} loc
  change block heap.blocks = some b at get
  generalize heap.blocks = xs at get
  induction xs with
  | nil => cases get
  | cons a xs ih =>
    change (if a.loc = loc then some a else block xs) = some b at get
    split at get
    · cases get; assumption
    exact ih get

private def CastAt (p : Prog) (heap : RawHeap) (i : Inst) (ty : E) (c : CellVar) (l h : PosExpr) :=
  ∀ r, i.byteRange c l h = some r → r.live heap →
    ∃ a n, ty.align? p.wordWidth p.schema = some a ∧ r.aligned heap a ∧
      ty.byteSize? p.wordWidth p.schema = some n ∧ 0 < n ∧ (r.hi-r.lo) % n = 0

private theorem cast_at {ar lr al n} (act : Active p types s g g.log t a.toActivation)
    (align : ty.align? p.wordWidth p.schema = some al) (size : ty.byteSize? p.wordWidth p.schema = some n)
    (av : a.ctx.val ar = some (.align c l al)) (lv : a.ctx.val lr = some (.len n l h)) :
    CastAt p s.heap.raw a.inst ty c l h := by
  obtain ⟨_,_,_,_,b,cell,left,get,pos,div⟩ := aligned act av
  obtain ⟨z,_,sat,_⟩ := act.regsSat _ _ lv
  cases z <;> try contradiction
  obtain ⟨off,lo,hi,positive,_⟩ := sat
  intro r br _
  obtain ⟨cell',left',right⟩ := byteRange_inv br
  rw [Option.some.inj (cell.symm.trans cell')] at get
  rw [Option.some.inj (left.symm.trans left')] at div
  cases Option.some.inj (left'.symm.trans lo)
  refine ⟨al,n,align,⟨b,get,pos,Nat.mod_eq_zero_of_dvd div⟩,size,positive,?_⟩
  rw [Option.some.inj (right.symm.trans hi),Nat.add_sub_cancel_left]
  exact Nat.mod_eq_zero_of_dvd (Nat.dvd_mul_right _ _)

private theorem cast_span {r old} (res : resolveElem i.poolId ty = some u)
    (atTy : CastAt p heap i ty c l h) (sp : Span p heap i src c l h r old) :
    Span p heap i ty c l h r u := by
  obtain ⟨al,n,align,ok,size,rest⟩ := atTy _ sp.1 sp.2.2.1
  refine ⟨sp.1,res,sp.2.2.1,al,n,?_,ok,(size_resolved res).trans size,rest⟩
  cases ty with
  | bits => cases res; exact align
  | _ =>
    obtain ⟨_,_,eq⟩ := option_bind_some res
    cases eq; exact align

private theorem cast_resource (idx : index p = some env) (sc : schemaOK env = true)
    (valid : validElem env ty = true) (res : resolveElem a.inst.poolId ty = some u)
    (atTy : CastAt p s.heap.raw a.inst ty c l h)
    (pods : ∀ q, perm = .read q → src.isPod p.schema = true ∧ ty.isPod p.schema = true)
    (cap : Resource p s g log t a (.mem src c l h perm) w) :
    Resource p s g log t a (.mem ty c l h perm) w ∧
      ∃ r, Span p s.heap.raw a.inst ty c l h r u := by
  cases cap with
  | flat den sat _ _ =>
    cases perm with
    | read => cases sat
    | uninit =>
      obtain ⟨r,_,old⟩ := sat
      have sp := cast_span res atTy old
      refine ⟨.flat ?_ ⟨_,_,sp⟩ True.intro True.intro,_,sp⟩
      cases src <;> cases ty <;> exact den
  | copy old _ rd vis =>
    have sp := cast_span res atTy old
    obtain ⟨sPod,tPod⟩ := pods _ rfl
    obtain ⟨pl,copy⟩ := plain_of_pod (p := p) tPod
    obtain ⟨_,n,_,_,size,pos,div⟩ := sp.2.2.2
    exact ⟨.copy sp copy rd (initialized_range idx sc pl res valid size pos (vacant vis).1
      (Nat.dvd_of_mod_eq_zero div) (range_initialized idx sc (plain_of_pod (p := p) sPod).1 old.2.1 vis)),_,sp⟩
  | own _ lin _ _ =>
    rw [(plain_of_pod (p := p) (pods _ rfl).1).2] at lin
    cases lin

private theorem cast_pointer {r} (sp : Span p s.heap.raw i ty c l h r u)
    (sat : ConcValSat p s.heap.raw g.pools log i (.ptr src (.cell c) l h) z) :
    ConcValSat p s.heap.raw g.pools log i (.ptr ty (.cell c) l h) z := by
  cases z <;> try contradiction
  obtain ⟨b,stop,_,_,get,own,left,right,le,bd,_⟩ := sat
  obtain ⟨br,res,_,al,n,align,⟨_,blk,_,ok⟩,size,pos,div⟩ := sp
  obtain ⟨cell,lo,hi⟩ := byteRange_inv br
  have eq := Option.some.inj (cell.symm.trans own)
  rw [found_loc get] at eq
  cases eq
  cases Option.some.inj (lo.symm.trans left)
  cases Option.some.inj (hi.symm.trans right)
  cases Option.some.inj (get.symm.trans blk)
  refine ⟨b,_,al,n,get,own,left,right,le,bd,?_,ok,(size_resolved res).symm.trans size,pos,div⟩
  cases ty with
  | bits => cases res; exact align
  | _ =>
    obtain ⟨_,_,eq⟩ := option_bind_some res
    cases eq; exact align

private def CastStep (p : Prog) (types : ProgTypes) (s : ConcState) (g : ConcGhost)
    (t : ThreadState) (a : ThreadGhost) (y : Ctx) (d ptr : Nat) :=
  ∃ z i, t.regs.find? ptr = some z ∧ Reframe p types s g t a y i a.frameWorld
    (t.regs.insert d z) (t.deps.set d (t.deps.get ptr) (t.deps.get_le ptr))

private theorem cast_bind {d ptr k j b}
    (idx : index p = some env) (sc : schemaOK env = true)
    (act : Active p types s g g.log t a.toActivation)
    (val : a.ctx.val ptr = some (.ptr src (.cell c) l h))
    (take : a.ctx.take k = some (.mem src c l h perm,x))
    (valid : validElem env ty = true) (closed : ty.closedIn x.names = true)
    (atTy : CastAt p s.heap.raw a.inst ty c l h)
    (pods : ∀ q, perm = .read q → src.isPod p.schema = true ∧ ty.isPod p.schema = true)
    (bv : x.bindV d (.ptr ty (.cell c) l h) = some b)
    (bc : b.bindC j (.mem ty c l h perm) = some y) :
    CastStep p types s g t a y d ptr := by
  obtain ⟨m,u,ext,res⟩ := fill_element a.inst a.ctx.names ty
  let a' := {a with inst := adopt a.inst m}
  have initial : Active p types s g g.log t a'.toActivation := ext.active act
  obtain ⟨z,get,sat,_⟩ := initial.regsSat _ _ val
  have ed := EditOk.take take True.intro
  have clv := act.valsClosed _ _ val
  have clc := act.capsClosed _ _ (Ctx.take_inv take).1
  have closed' := closed
  rw [ed.names] at closed'
  have cv : ValTy.closedIn x.names (.ptr ty (.cell c) l h) = true := by
    rw [ed.names]
    simp only [ValTy.closedIn,Bool.and_eq_true] at clv ⊢
    exact ⟨⟨closed',clv.1.2⟩,clv.2⟩
  have cc : CapTy.closedIn x.names (.mem ty c l h perm) = true := by
    rw [ed.names]
    simp only [CapTy.closedIn,Bool.and_eq_true] at clc ⊢
    exact ⟨⟨closed',clc.1.2⟩,clc.2⟩
  have wx := ed.wf act.context
  have wb := Ctx.bindV_wf wx bv cv
  have bind := EditOk.bind wb bc True.intro
  obtain ⟨_,_,out⟩ := option_bind_some bv
  cases out
  obtain ⟨_,_,hd,tl,op⟩ := extract_cap (a := a') (t := t) (s := s) (g := g) take initial.resources
  obtain ⟨cast,_,sp⟩ := cast_resource (a := a') (s := s) (t := t) (g := g) idx sc valid res atTy pods hd
  have ptrsat := cast_pointer (s := s) (g := g) sp sat
  have prod := insert_cap (a := a') (t := t) (s := s) (g := g) wb bc cast tl op
  refine ⟨z,a'.inst,get,ScopeStep.trans
    (y := x) (j := a.inst) (.same ed.vs ed.names) ((ScopeStep.bind bv).trans
      ⟨fun _ _ h => by rw [Ctx.val,bind.vs]; exact h,by rw [bind.names]; exact .refl _,
       by dsimp only; rw [ed.names]; exact ext.keeps⟩),bind.joins.trans ed.joins,bind.loop.trans ed.loop,
    fun _ _ _ _ h => ⟨from_take take (bind.old _ _ h id),rfl⟩,fun _ => .same,
    fun _ h => ⟨_,h⟩,?_⟩
  intro log le cur ty'
  have old : Active p types s g log t a'.toActivation := ext.active cur
  refine ⟨old.func,ty',bind.wf wb,?_,?_,old.realizes,?_,
    prod.mono_log le (fun _ e => e.mono_log le),?_,bind.stack (ed.stack old.stack)⟩
  · rw [bind.names]
    unfold Ctx.val
    rw [bind.vs]
    intro r v val'
    by_cases eq : r = d
    · subst r
      cases Option.some.inj ((Ctx.bindV_val_same bv).symm.trans val')
      exact cv
    have prior := (Ctx.bindV_val_ne bv eq).symm.trans val'
    unfold Ctx.val at prior
    rw [ed.vs] at prior
    rw [ed.names]
    exact old.valsClosed _ _ prior
  · intro r u cap
    rw [bind.names]
    rcases from_bind wb bc cap with rfl | prior
    · exact cc
    have pre := old.capsClosed _ _ (from_take take prior)
    rw [← ed.names] at pre
    exact pre
  · unfold Ctx.val
    rw [bind.vs]
    intro r v val'
    by_cases eq : r = d
    · subst r
      cases Option.some.inj ((Ctx.bindV_val_same bv).symm.trans val')
      exact ⟨z,SortedMap.find?_insert_same ..,ptrsat.mono_log le,by cases z <;> trivial⟩
    have prior := (Ctx.bindV_val_ne bv eq).symm.trans val'
    unfold Ctx.val at prior
    rw [ed.vs] at prior
    obtain ⟨u,get',ok,vis⟩ := old.regsSat _ _ prior
    refine ⟨_,(SortedMap.find?_insert_ne _ _ eq).trans get',ok,?_⟩
    dsimp only [resume,ThreadState.effView]
    rw [dep_ne _ eq]
    exact vis
  intro r cap hc
  rcases from_bind wb bc hc with rfl | prior
  · trivial
  exact old.linked _ _ (from_take take prior)

private theorem cast_checked {d ptr k j proofs} (idx : index p = some env)
    (sc : schemaOK env = true) (act : Active p types s g g.log t a.toActivation)
    (target : proofs = none → ty = byte)
    (edge : Verify.castMem env a.ctx ty d ptr k j proofs = some y) :
    CastStep p types s g t a y d ptr := by
  obtain ⟨v,val,hv⟩ := option_bind_some edge
  cases v <;> try cases hv
  rename_i src owner lo hi
  cases owner <;> try cases hv
  rename_i c
  obtain ⟨⟨cap,x⟩,take,rest⟩ := option_bind_some hv
  cases cap <;> try cases rest
  rename_i _ _ lo hi perm
  obtain ⟨_,test,tail⟩ := option_bind_some rest
  obtain ⟨both,cl⟩ := (Bool.and_eq_true _ _).mp (passed test)
  obtain ⟨eq,valid⟩ := (Bool.and_eq_true _ _).mp both
  obtain ⟨rfl,rfl,rfl,rfl⟩ := of_decide_eq_true eq
  have pods : ∀ q, perm = .read q → src.isPod p.schema = true ∧ ty.isPod p.schema = true := by
    rintro q rfl
    obtain ⟨_,guard,_⟩ := option_bind_some tail
    rw [← (index_sound idx).prog]
    exact (Bool.and_eq_true _ _).mp (passed guard)
  have cut : CastAt p s.heap.raw a.inst ty c lo hi ∧
      ∃ b, x.bindV d (.ptr ty (.cell c) lo hi) = some b ∧
        b.bindC j (.mem ty c lo hi perm) = some y := by
    cases perm
    case' read => obtain ⟨_,_,tail⟩ := option_bind_some tail
    all_goals
      cases proofs with
      | none =>
        have same := target rfl
        subst ty
        exact ⟨fun _ br live => (byte_span (p := p) br live).2.2.2,option_bind_some tail⟩
      | some pair =>
        obtain ⟨ar,lr⟩ := pair
        obtain ⟨_,align,left⟩ := option_bind_some tail
        obtain ⟨_,size,right⟩ := option_bind_some left
        obtain ⟨_,guard,bind⟩ := option_bind_some right
        obtain ⟨both,len⟩ := (Bool.and_eq_true _ _).mp (passed guard)
        have av := of_decide_eq_true ((Bool.and_eq_true _ _).mp both).2
        have lv := of_decide_eq_true len
        unfold Ctx.val at av lv
        rw [(Ctx.take_inv take).2.2.1] at av lv
        exact ⟨cast_at act ((index_alignOfElem idx ty).symm.trans align)
          ((index_sizeOfElem idx ty).symm.trans size) av lv,option_bind_some bind⟩
  obtain ⟨atTy,_,bv,bc⟩ := cut
  exact cast_bind idx sc act val take valid cl atTy pods bv bc

private theorem cast_move {d r z} (get : t.regs.find? r = some z) :
    ThreadState.moves {t with expr := next} [d] [r] =
      some (resume t next (t.regs.insert d z) (t.deps.set d (t.deps.get r) (t.deps.get_le r))) := by
  rw [ThreadState.moves]
  dsimp only [List.length,List.zip,List.zipWith,List.foldlM,bind,Option.bind,guard,pure,
    Bool.true_eq,ite_true]
  rw [get]
  rfl

end CellCast

section Components
variable {cs ds : List C} {ids : List Nat} {w x₁ x₂ : WorldPerm}

private abbrev Bundle (p : Prog) (s : ConcState) (g : ConcGhost) (log : PackLog)
    (t : ThreadState) (a : ThreadGhost) :=
  CapListVis p s.heap g.pools g.atoms log (OwnedEntry p s.heap g.pools g.atoms log)
    t.tid t.frameId t.curView a.inst

private theorem bundle_append (xs ys : List C) :
    Bundle p s g log t a (xs ++ ys) w ↔
      ∃ u v, Bundle p s g log t a xs u ∧ Bundle p s g log t a ys v ∧ PCM.op u v = some w := by
  induction xs generalizing w with
  | nil =>
    constructor
    · exact fun h => ⟨_,_,.nil,h,PCM.op_unit_left _⟩
    rintro ⟨_,v,hd,tl,op⟩
    cases hd
    cases Option.some.inj ((PCM.op_unit_left v).symm.trans op)
    exact tl
  | cons c xs ih =>
    constructor
    · intro h
      cases h with
      | cons hd tl op =>
        obtain ⟨_,_,left,right,join⟩ := ih.mp tl
        obtain ⟨_,sub,whole⟩ := PCM.op_assoc_left join op
        exact ⟨_,_,.cons hd left sub,right,whole⟩
    rintro ⟨_,_,hd,tl,op⟩
    cases hd with
    | cons h rest pair =>
      obtain ⟨_,sub,whole⟩ := PCM.op_assoc_right pair op
      exact .cons h (ih.mpr ⟨_,_,rest,tl,sub⟩) whole

private theorem zip_right (length : ids.length = cs.length) : (ids.zip cs).map Prod.snd = cs := by
  induction ids generalizing cs with
  | nil => cases cs <;> first | rfl | cases length
  | cons i ids ih =>
    cases cs with
    | nil => cases length
    | cons c cs => exact congrArg (c :: ·) (ih (Nat.succ.inj length))

private theorem take_many (h : x.consume ids cs = some y)
    (vis : Product p s g log t a x w) :
    ∃ u v, Bundle p s g log t a cs u ∧ Product p s g log t a y v ∧ PCM.op u v = some w := by
  obtain ⟨len,perm⟩ := Ctx.consume_liveCaps h
  have res := CapListVis_perm (project_caps perm) vis
  rw [List.map_append,zip_right len] at res
  exact (bundle_append (p := p) (s := s) (g := g) (t := t) (a := a) cs _).mp res

private theorem put_many (wf : CtxWf x) (h : x.bindCs ids cs = some y)
    (new : Bundle p s g log t a cs x₁) (rest : Product p s g log t a x x₂)
    (op : PCM.op x₁ x₂ = some w) : Product p s g log t a y w := by
  obtain ⟨len,perm⟩ := Ctx.bindCs_liveCaps h wf.floor
  apply CapListVis_perm (project_caps perm.symm)
  rw [List.map_append,zip_right len]
  exact (bundle_append (p := p) (s := s) (g := g) (t := t) (a := a) cs _).mpr ⟨_,_,new,rest,op⟩

private theorem EditOk.refl (x : Ctx) : EditOk x x :=
  ⟨rfl,rfl,rfl,rfl,id,fun _ _ h _ => h,fun _ _ h _ => h⟩

private theorem EditOk.consume (wf : CtxWf x) (h : x.consume ids cs = some y)
    (ok : ∀ c ∈ cs, ordinary c) : EditOk x y ∧
      ∀ k c, y.cap k = some c → x.cap k = some c := by
  have mem : ∀ q ∈ ids.zip cs, ordinary q.2 := by
    intro q m
    apply ok
    rw [← zip_right (Ctx.consume_liveCaps h).1]
    generalize ids.zip cs = pairs at m ⊢
    clear h ok
    induction m with
    | head => exact .head _
    | tail _ _ ih => exact .tail _ ih
  obtain ⟨_,_,run⟩ := option_bind_some h
  clear h
  generalize ids.zip cs = pairs at mem run
  induction pairs generalizing x with
  | nil => cases run; exact ⟨.refl _,fun _ _ => id⟩
  | cons hd tl ih =>
    rw [List.foldlM_cons] at run
    obtain ⟨_,edge,tail⟩ := option_bind_some run
    have take := Ctx.useC_iff.mp edge
    obtain ⟨ed,old⟩ := ih (Ctx.take_wf wf take) (fun _ m => mem _ (.tail _ m)) tail
    exact ⟨(EditOk.take take (mem _ (.head _))).trans ed,fun k c get => from_take take (old k c get)⟩

private theorem EditOk.bindMany (wf : CtxWf x) (h : x.bindCs ids cs = some y)
    (ok : ∀ c ∈ cs, ordinary c) : EditOk x y ∧
      ∀ k c, y.cap k = some c → c ∈ cs ∨ x.cap k = some c := by
  have len := (Ctx.bindCs_liveCaps h wf.floor).1
  obtain ⟨_,guard,run⟩ := option_bind_some h
  clear h guard
  have eq := zip_right len
  generalize ids.zip cs = pairs at eq run
  subst cs
  clear len
  induction pairs generalizing x with
  | nil => cases run; exact ⟨.refl _,fun _ _ h => .inr h⟩
  | cons hd tl ih =>
    rw [List.foldlM_cons] at run
    obtain ⟨_,edge,tail⟩ := option_bind_some run
    obtain ⟨ed,old⟩ := ih (Ctx.bindC_wf wf edge) tail (fun _ m => ok _ (.tail _ m))
    refine ⟨(EditOk.bind wf edge (ok _ (.head _))).trans ed,?_⟩
    intro k c get
    rcases old k c get with m | prior
    · exact .inl (.tail _ m)
    rcases from_bind wf edge prior with rfl | prev
    · exact .inl (.head _)
    exact .inr prev

theorem product_append (xs ys : List WorldPerm) :
    worldProduct (xs ++ ys) = some w ↔
      ∃ u v, worldProduct xs = some u ∧ worldProduct ys = some v ∧ PCM.op u v = some w := by
  induction xs generalizing w with
  | nil =>
    constructor
    · exact fun h => ⟨_,_,rfl,h,PCM.op_unit_left _⟩
    rintro ⟨_,v,hd,tl,op⟩
    cases hd
    cases Option.some.inj ((PCM.op_unit_left v).symm.trans op)
    exact tl
  | cons c xs ih =>
    rw [List.cons_append,worldProduct,worldProduct]
    constructor
    · intro h
      obtain ⟨_,tl,op⟩ := option_bind_some h
      obtain ⟨_,_,left,right,join⟩ := ih.mp tl
      obtain ⟨_,sub,whole⟩ := PCM.op_assoc_left join op
      exact ⟨_,_,by rw [left]; exact sub,right,whole⟩
    rintro ⟨_,_,hd,tl,op⟩
    obtain ⟨_,rest,pair⟩ := option_bind_some hd
    obtain ⟨_,sub,whole⟩ := PCM.op_assoc_right pair op
    rw [ih.mpr ⟨_,_,rest,tl,sub⟩]
    exact whole

private theorem product_reorder {α} {xs ys : List α} (f : α → WorldPerm) (perm : xs.Perm ys)
    (prod : worldProduct (xs.map f) = some w) : worldProduct (ys.map f) = some w := by
  induction perm generalizing w with
  | nil => exact prod
  | cons x _ ih =>
    rw [List.map_cons,worldProduct] at prod ⊢
    obtain ⟨_,rest,op⟩ := option_bind_some prod
    rw [ih rest]; exact op
  | swap =>
    rw [List.map_cons,List.map_cons,worldProduct,worldProduct] at prod ⊢
    obtain ⟨_,pair,op⟩ := option_bind_some prod
    obtain ⟨_,rest,sub⟩ := option_bind_some pair
    obtain ⟨_,x,y⟩ := PCM.op_assoc_swap sub op
    rw [rest,Option.bind_some,x]; exact y
  | trans _ _ left right => exact right (left prod)

private def pieceWorld (loc off : Nat) (m : Perm) (x : Interval) :=
  WorldPerm.slotRange loc (off+x.1) (off+(x.1+x.2)) m

private theorem tile_world (loc off : Nat) (m : Perm) {n lo xs} (part : Partition n lo xs) :
    worldProduct (xs.map (pieceWorld loc off m)) =
      some (WorldPerm.slotRange loc (off+lo) (off+n) m) := by
  obtain ⟨ordered,perm,til⟩ := part
  apply product_reorder _ perm.symm
  clear perm
  induction til with
  | done => rw [WorldPerm.slotRange_empty]; rfl
  | @next lo k xs _ rest ih =>
    rw [List.map_cons,worldProduct,ih]
    exact WorldPerm.slotRange_split (Nat.add_le_add_left (Nat.le_add_right _ _) _)
      (Nat.add_le_add_left rest.bounds.1 _)

private theorem regroup {u v x y a b r : WorldPerm}
    (xy : PCM.op x y = some a) (uv : PCM.op u v = some b)
    (whole : PCM.op a b = some r) :
    ∃ c d, PCM.op x u = some c ∧ PCM.op y v = some d ∧ PCM.op c d = some r := by
  obtain ⟨_,_,xr⟩ := PCM.op_assoc_right xy whole
  rename_i h
  obtain ⟨_,d,ud⟩ := PCM.op_assoc_swap uv h
  obtain ⟨_,c,cd⟩ := PCM.op_assoc_left ud xr
  exact ⟨_,_,c,d,cd⟩

private theorem untangle {u v x y a b r : WorldPerm}
    (xy : PCM.op x y = some a) (uv : PCM.op u v = some b)
    (whole : PCM.op a b = some r) :
    ∃ d, PCM.op y v = some d ∧ ∀ c, PCM.op x u = some c → PCM.op c d = some r := by
  obtain ⟨c,d,xu,yv,cd⟩ := regroup xy uv whole
  exact ⟨d,yv,fun _ h => by cases Option.some.inj (xu.symm.trans h); exact cd⟩

private theorem range_exact {heap pools atoms R tid frame v ex r u}
    (vis : ElemRangeVisible p heap pools atoms log R tid frame v ex r u w) :
    ElemRangeVisible p heap pools atoms log R tid frame v true r u w := by
  apply ElemRangeVisible.rec
    (motive_1 := fun _ l off u w _ => ElemVisible p heap pools atoms log R tid frame v true l off u w)
    (motive_2 := fun _ l off ps fs w _ => FieldsVisible p heap pools atoms log R tid frame v true l off ps fs w)
    (motive_3 := fun _ r u w _ => ElemRangeVisible p heap pools atoms log R tid frame v true r u w)
    (motive_4 := fun _ _ _ _ _ _ => True) (motive_5 := fun _ _ _ _ => True)
    (motive_6 := fun _ _ _ _ => True)
    (fun b => .bits b)
    (fun d ar disc arm _ fs => .data d ar disc arm fs)
    (fun get sat dom _ disc count sb rb caps hr _ =>
      .pack get sat dom (fun _ _ => dom.eq) disc count sb rb caps hr)
    .nil (fun res _ _ join e fs => .cons res e fs join) .nil
    (fun sz pos _ _ join e rs => .cons sz pos e rs join)
    _ _ _ _ _ _ _ _ _ _ vis
  all_goals intros; exact True.intro

private theorem singleton_vis {heap pools atoms R tid frame v ex loc off n u}
    (vis : ElemRangeVisible p heap pools atoms log R tid frame v ex ⟨loc,off,off+n⟩ u w)
    (sz : u.byteSize? p.wordWidth p.schema = some n) (pos : 0 < n) :
    ElemVisible p heap pools atoms log R tid frame v true loc off u w := by
  have tight := range_exact vis
  generalize eq : off+n = hi at tight
  cases tight with
  | nil => exact False.elim (Nat.ne_of_gt (Nat.lt_add_of_pos_right pos) eq)
  | cons bytes _ elem rest op =>
    cases Option.some.inj (sz.symm.trans bytes)
    rw [(vacant rest).2 eq] at op
    cases Option.some.inj ((PCM.op_unit_right _).symm.trans op)
    exact elem

private inductive Cartesian (sc : Schema) (pk : PackTable) : Nat → {P : Type} → ElemTy P → Prop where
  | bits {n P b a} : Cartesian sc pk n (P := P) (.bits b a)
  | pack {n P k ps reps} : (pk.lookup? k).any PackDecl.isCopy = true →
      Cartesian sc pk n (P := P) (.pack k ps reps)
  | data {n P k ps cl} : sc.lookup? k = some cl →
      (∀ a ∈ cl.arms, ∀ f ∈ a.fields, Cartesian sc pk n f.ty) →
      Cartesian sc pk (n+1) (P := P) (.data k ps)

private theorem copy_tree {P} (ty : ElemTy P) :
    ty.isCopy p.schema p.packs = true ↔ Cartesian p.schema p.packs p.schema.length ty := by
  unfold ElemTy.isCopy
  generalize p.schema.length = fuel
  induction fuel generalizing P ty with
  | zero =>
    cases ty with
    | bits => exact ⟨fun _ => .bits,fun _ => rfl⟩
    | pack => exact ⟨fun h => .pack h,fun h => by cases h; assumption⟩
    | data => constructor <;> intro h <;> cases h
  | succ n ih =>
    cases ty with
    | bits => exact ⟨fun _ => .bits,fun _ => rfl⟩
    | pack => exact ⟨fun h => .pack h,fun h => by cases h; assumption⟩
    | data k ps =>
      change (p.schema.lookup? k).any _ = true ↔ _
      constructor
      · intro ok
        cases look : p.schema.lookup? k with
        | none => rw [look] at ok; cases ok
        | some cl =>
          rw [look,Option.any_some] at ok
          refine .data look ?_
          intro arm mem f hit
          have hd := all_at (all_at ((Bool.and_eq_true _ _).mp ok).2 arm mem) f hit
          apply (ih f.ty).mp
          cases eq : f.ty <;> rw [eq] at hd <;> cases n <;> exact hd
      intro cart
      cases cart with
      | data look fields =>
        rw [look,Option.any_some]
        refine (Bool.and_eq_true _ _).mpr ⟨rfl,all_intro ?_⟩
        intro arm mem
        apply all_intro
        intro f hit
        have hd := (ih f.ty).mpr (fields _ mem _ hit)
        cases eq : f.ty <;> rw [eq] at hd <;> cases n <;> exact hd

private theorem Cartesian.more {P n} {ty : ElemTy P} (cart : Cartesian p.schema p.packs n ty) :
    Cartesian p.schema p.packs (n+1) ty := by
  induction cart with
  | bits => exact .bits
  | pack copy => exact .pack copy
  | data look _ ih => exact .data look ih

private theorem field_copy {k ps cl arm j f}
    (look : p.schema.lookup? k = some cl) (get : listGet cl.arms j = some arm) (mem : f ∈ arm.fields)
    (copy : ElemTy.isCopy p.schema p.packs (P := PoolRef) (.data k ps) = true) :
    f.ty.isCopy p.schema p.packs = true := by
  have cart := (copy_tree (p := p) _).mp copy
  apply (copy_tree (p := p) _).mpr
  generalize p.schema.length = n at cart ⊢
  cases cart with
  | data found fields =>
    cases Option.some.inj (look.symm.trans found)
    rw [listGet_eq] at get
    exact (fields arm (List.mem_of_getElem? get) f mem).more (p := p)

private theorem copy_empty {heap pools atoms R tid frame v ex loc off u}
    (vis : ElemVisible p heap pools atoms log R tid frame v ex loc off u w)
    (copy : u.isCopy p.schema p.packs = true) : w = .empty := by
  have cart := (copy_tree (p := p) _).mp copy
  clear copy
  generalize p.schema.length = n at cart
  induction n generalizing loc off u w with
  | zero =>
    cases vis with
    | bits => rfl
    | data => cases cart
    | pack _ sat _ _ _ _ _ _ _ _ =>
      apply sat.cartesian
      cases cart with
      | pack ok => rw [sat.decl,Option.any_some] at ok; exact ok
  | succ n ih =>
    cases vis with
    | bits => rfl
    | pack _ sat _ _ _ _ _ _ _ _ =>
      apply sat.cartesian
      cases cart with
      | pack ok =>
        rw [sat.decl,Option.any_some] at ok; exact ok
    | @data _ _ _ _ ps _ _ arm _ look _ _ get fields =>
      cases cart with
      | data found all =>
        cases Option.some.inj (look.symm.trans found)
        rw [listGet_eq] at get
        have ok := all _ (List.mem_of_getElem? get)
        clear all get
        generalize arm.fields = fs at fields ok
        induction fs generalizing w with
        | nil => cases fields; rfl
        | cons f fs rest =>
          cases fields with
          | cons res elem tail op =>
            have c := ok _ (.head _)
            have hd := ih elem (by
              cases ty : f.ty <;> rw [ty] at res c
              · cases res; exact .bits
              · obtain ⟨_,_,eq⟩ := option_bind_some res
                cases eq; cases c with | data lk child => exact .data lk child
              obtain ⟨_,_,eq⟩ := option_bind_some res
              cases eq; cases c with | pack cp => exact .pack cp)
            have tl := rest tail (fun _ m => ok _ (.tail _ m))
            rw [hd,tl] at op
            exact Option.some.inj (op.symm.trans (PCM.op_unit_left _))

end Components

section Layout
variable {cl : ContainerLayout} {arm : ArmLayout} {k : TypeId} {ps : List PoolRef}
    {c : CellVar} {l h : PosExpr} {perm : MemPerm} {i : Inst} {qs : List Nat}
    {tag : Option Nat} {f : FieldLayout} {w : WorldPerm} {loc off n : Nat}

private def fieldSpan (p : Prog) (f : FieldLayout) : Interval :=
  (f.off,(f.ty.byteSize? p.wordWidth p.schema).getD 0)

private def fieldCap (p : Prog) (ps : List PoolRef) (c : CellVar) (l : PosExpr)
    (m : MemPerm) (f : FieldLayout) : C :=
  .mem (fieldType ps f) c (l.shift f.off) (l.shift (f.off + (fieldSpan p f).2)) m

private def padCap (c : CellVar) (l : PosExpr) (m : MemPerm) (x : Interval) : C :=
  .pad c (l.shift x.1) (l.shift (x.1+x.2)) m

private def tagCap (ww : WordWidth) (cl : ContainerLayout) (k : TypeId) (c : CellVar) (l h : PosExpr)
    (m : MemPerm) (j : Nat) : C :=
  .tagTok k j c l h (discRange ww cl.disc j).1 (discRange ww cl.disc j).2 m

private def armCaps (p : Prog) (cl : ContainerLayout) (arm : ArmLayout) (k : TypeId)
    (ps : List PoolRef) (c : CellVar) (l h : PosExpr) (m : MemPerm) (tag : Option Nat) :=
  tag.toList.map (tagCap p.wordWidth cl k c l h m) ++ arm.fields.map (fieldCap p ps c l m) ++
    arm.pads.map (padCap c l m)

structure LayoutOf (p : Prog) (env : Env) (cl : ContainerLayout) (arm : ArmLayout)
    (k : TypeId) (ps : List PoolRef) (perm : MemPerm) (tag : Option Nat) : Prop where
  index : Verify.index p = some env
  valid : layout env cl = true
  look : p.schema.lookup? k = some cl
  arity : ps.length = cl.poolArity
  get : listGet cl.arms (tag.getD 0) = some arm
  disc : tag.isNone = decide (cl.disc = .unit)
  allowed : ∀ q, perm = .read q → q = .share .one ∨
    ElemTy.isCopy p.schema p.packs (P := PoolRef) (.data k ps) = true

theorem fields_index {fs : List Interval} {fields : List FieldLayout}
    (idx : index p = some env)
    (len : fs.length = fields.length)
    (atF : ∀ (j : Nat) f, fields[j]? = some f → ∃ x, fs[j]? = some x ∧ FieldAt env cl f x) :
    fs = fields.map (fieldSpan p) ∧ ∀ f ∈ fields, FieldAt env cl f (fieldSpan p f) := by
  induction fields generalizing fs with
  | nil => cases fs <;> first | exact ⟨rfl,fun _ m => nomatch m⟩ | cases len
  | cons hd tl ih =>
    cases fs with
    | nil => cases len
    | cons x xs =>
      obtain ⟨_,eq,fa⟩ := atF 0 hd rfl
      cases Option.some.inj eq
      obtain ⟨same,rest⟩ := ih (fs := xs) (Nat.succ.inj len) (fun j f => atF (j+1) f)
      have sz := (index_sizeOfElem idx hd.ty).symm.trans fa.size
      have ex : fieldSpan p hd = x := by rw [fieldSpan,sz,← fa.offset]; rfl
      refine ⟨by rw [List.map_cons,same,ex],?_⟩
      intro f m
      cases m with
      | head => rw [ex]; exact fa
      | tail _ mem => exact rest _ mem

private theorem LayoutOf.partition (o : LayoutOf p env cl arm k ps perm tag) :
    Partition cl.byteSize 0 (arm.fields.map (fieldSpan p) ++
      (arm.pads ++ discPieces (discRange p.wordWidth cl.disc (tag.getD 0)))) ∧
    ∀ f ∈ arm.fields, FieldAt env cl f (fieldSpan p f) := by
  obtain ⟨_,len,atF,part⟩ := geometry_sound (layout_arm o.valid o.get).1
  obtain ⟨rfl,fields⟩ := fields_index o.index len atF
  have ew : env.wordWidth = p.wordWidth := congrArg Prog.wordWidth (index_sound o.index).prog
  rw [ew] at part
  exact ⟨part,fields⟩

private theorem field_map {fields : List FieldLayout} {cs : List C} (idx : index p = some env)
    (run : fields.mapM (fun f => do
      let size ← env.sizeOfElem (fieldType ps f)
      return CapTy.mem (fieldType ps f) c (l.shift f.off) (l.shift (f.off+size)) perm) = some cs) :
    cs = fields.map (fieldCap p ps c l perm) := by
  induction fields generalizing cs with
  | nil => cases run; rfl
  | cons f fs ih =>
    rw [Verify.mapM_cons] at run
    obtain ⟨_,edge,rest⟩ := option_bind_some run
    obtain ⟨_,tail,eq⟩ := option_bind_some rest
    obtain ⟨n,sz,out⟩ := option_bind_some edge
    cases out; cases eq
    have size : f.ty.byteSize? p.wordWidth p.schema = some n := by
      rw [index_sizeOfElem idx,fieldType] at sz
      cases ty : f.ty <;> rw [ty] at sz <;> exact sz
    rw [List.map_cons,ih tail,fieldCap,fieldSpan,size]; rfl

theorem parse_pieces {one fs ds cs}
    (idx : index p = some env) (sc : schemaOK env = true)
    (run : pieces env x k ps c one perm tag fs ds = some cs) :
    ∃ cl arm l h, LayoutOf p env cl arm k ps perm tag ∧
      (ps.all x.names.closedPoolRef = true ∧ x.names.memNom .cell c = true) ∧
      x.val one = some (.isOne cl.byteSize l h) ∧ cs = armCaps p cl arm k ps c l h perm tag := by
  obtain ⟨cl,get,rest⟩ := option_bind_some run
  obtain ⟨_,guard,rest⟩ := option_bind_some rest
  obtain ⟨v,val,rest⟩ := option_bind_some rest
  cases v <;> try cases rest
  obtain ⟨_,size,rest⟩ := option_bind_some rest
  obtain ⟨arm,ag,rest⟩ := option_bind_some rest
  obtain ⟨_,_,rest⟩ := option_bind_some rest
  obtain ⟨_,fields,out⟩ := option_bind_some rest
  cases out
  have ok := passed guard
  simp only [Bool.and_eq_true] at ok
  obtain ⟨⟨⟨⟨valid,closed⟩,cell⟩,allow⟩,disc⟩ := ok
  rw [validElem,get,Option.any_some] at valid
  cases Nat.beq_eq.mp (passed size)
  refine ⟨cl,arm,_,_,⟨idx,Static.layout_of_get idx sc get,(index_layouts idx k).symm.trans get,
    Nat.beq_eq.mp valid,ag,of_decide_eq_true disc,?_⟩,⟨closed,cell⟩,val,?_⟩
  · rintro q rfl
    rw [← (index_sound idx).prog]
    rcases (Bool.or_eq_true _ _).mp allow with full | cp
    · exact .inl (of_decide_eq_true full)
    exact .inr cp
  have ew : env.wordWidth = p.wordWidth := congrArg Prog.wordWidth (index_sound idx).prog
  rw [field_map idx fields,ew]; rfl

private theorem in_map {α β} {xs : List α} {x} (f : α → β) (m : x ∈ xs) :
    f x ∈ xs.map f := by
  induction m with
  | head => exact .head _
  | tail _ _ ih => exact .tail _ ih

private theorem from_map {α β} {xs : List α} {f : α → β} {y} (m : y ∈ xs.map f) :
    ∃ x ∈ xs, f x = y := by
  induction xs with
  | nil => cases m
  | cons x xs ih =>
    cases m with
    | head => exact ⟨_,.head _,rfl⟩
    | tail _ tail =>
      obtain ⟨_,hit,eq⟩ := ih tail
      exact ⟨_,.tail _ hit,eq⟩

private theorem field_closed {Γ : NomScope} (closed : ps.all Γ.closedPoolRef = true) :
    (fieldType ps f).closedIn Γ = true := by
  have refs (rs : List DeclPool) :
      (rs.map (fun r => (r.inst .static ps).getD .static)).all Γ.closedPoolRef = true := by
    apply all_intro
    intro x m
    obtain ⟨r,_,rfl⟩ := from_map m
    cases r with
    | static => rfl
    | param k =>
      rw [DeclPool.inst,listGet_eq]
      cases get : ps[k]? with
      | none => rfl
      | some r => exact all_at closed _ (List.mem_of_getElem? get)
  unfold fieldType
  cases f.ty <;> first | rfl | exact refs _

private theorem field_resolved (ids : ps.mapM i.poolId = some qs) {u : ElemTy Nat}
    (res : resolveElem (DeclPool.inst 0 qs) f.ty = some u) :
    resolveElem i.poolId (fieldType ps f) = some u := by
  have arg {r n} (hit : DeclPool.inst 0 qs r = some n) :
      i.poolId ((r.inst .static ps).getD .static) = some n := by
    cases r with
    | static => cases hit; rfl
    | param k =>
      rw [DeclPool.inst,listGet_eq] at hit ⊢
      obtain ⟨bound,_⟩ := List.getElem?_eq_some_iff.mp hit
      rw [(mapM_inv ids).1] at bound
      have atP := List.getElem?_eq_getElem bound
      obtain ⟨_,get,key⟩ := (mapM_inv ids).2 _ _ atP
      rw [atP]
      cases Option.some.inj (hit.symm.trans get)
      exact key
  have args {rs us} (ok : List.mapM (DeclPool.inst 0 qs) rs = some us) :
      (rs.map (fun r => (r.inst .static ps).getD .static)).mapM i.poolId = some us := by
    induction rs generalizing us with
    | nil => exact ok
    | cons r rs ih =>
      rw [List.map_cons,Verify.mapM_cons]
      rw [Verify.mapM_cons] at ok
      obtain ⟨_,hit,rest⟩ := option_bind_some ok
      obtain ⟨_,tail,eq⟩ := option_bind_some rest
      rw [arg hit,Option.bind_eq_bind,Option.bind_some,ih tail]; exact eq
  unfold fieldType
  cases ty : f.ty <;> rw [ty] at res
  · exact res
  all_goals
    obtain ⟨_,hit,eq⟩ := option_bind_some res
    rw [ElemTy.mapPool,resolveElem,args hit]; exact eq

private theorem LayoutOf.bounds (o : LayoutOf p env cl arm k ps perm tag) {x}
    (mem : x ∈ arm.fields.map (fieldSpan p) ++
      (arm.pads ++ discPieces (discRange p.wordWidth cl.disc (tag.getD 0)))) :
    0 < x.2 ∧ x.1+x.2 ≤ cl.byteSize := by
  obtain ⟨_,per,til⟩ := o.partition.1
  exact (til.bounds.2 x (perm_at per mem)).2

theorem arm_ordinary {cap} (m : cap ∈ armCaps p cl arm k ps c l h perm tag) :
    ordinary cap ∧ ∀ heap pools atoms i cur, CapLinked p.wordWidth heap pools atoms i cur cap := by
  rcases List.mem_append.mp m with left | pad
  · rcases List.mem_append.mp left with tg | field
    · obtain ⟨_,_,rfl⟩ := from_map tg
      exact ⟨True.intro,fun _ _ _ _ _ => True.intro⟩
    obtain ⟨_,_,rfl⟩ := from_map field
    exact ⟨True.intro,fun _ _ _ _ _ => True.intro⟩
  obtain ⟨_,_,rfl⟩ := from_map pad
  exact ⟨True.intro,fun _ _ _ _ _ => True.intro⟩

theorem arm_closed {Γ : NomScope} {cap} (m : cap ∈ armCaps p cl arm k ps c l h perm tag)
    (closed : CapTy.closedIn Γ (.mem (.data k ps) c l h perm) = true) :
    cap.closedIn Γ = true := by
  have clp := ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp closed).1).1
  obtain ⟨⟨_,range⟩,mode⟩ := (by simpa only [CapTy.closedIn,Bool.and_eq_true] using closed : _ ∧ _)
  have shifted (n m : Nat) :
      CapTy.closedIn Γ (.pad c (l.shift n) (l.shift m) perm) = true := by
    obtain ⟨cell,ends⟩ := (Bool.and_eq_true _ _).mp range
    have low := ((Bool.and_eq_true _ _).mp ends).1
    have valid (d : Nat) : Γ.closedPosExpr (l.shift d) = true := by cases d <;> exact low
    exact (Bool.and_eq_true _ _).mpr ⟨(Bool.and_eq_true _ _).mpr
      ⟨cell,(Bool.and_eq_true _ _).mpr ⟨valid _,valid _⟩⟩,mode⟩
  rcases List.mem_append.mp m with left | pad
  · rcases List.mem_append.mp left with tg | field
    · obtain ⟨_,_,rfl⟩ := from_map tg
      exact (Bool.and_eq_true _ _).mpr ⟨range,mode⟩
    obtain ⟨f,_,rfl⟩ := from_map field
    exact (Bool.and_eq_true _ _).mpr ⟨(Bool.and_eq_true _ _).mpr
      ⟨field_closed clp,((Bool.and_eq_true _ _).mp (shifted f.off (f.off+(fieldSpan p f).2))).1⟩,mode⟩
  obtain ⟨_,_,rfl⟩ := from_map pad
  exact shifted _ _

private def CellPayload (p : Prog) (s : ConcState) (g : ConcGhost) (log : PackLog)
    (t : ThreadState) (_a : ThreadGhost) (loc off : Nat) (u : ElemTy Nat)
    (inner : WorldPerm) : MemPerm → Prop
  | .uninit => inner = .empty
  | .read _ => ElemVisible p s.heap g.pools g.atoms log (OwnedEntry p s.heap g.pools g.atoms log)
      t.tid t.frameId t.curView true loc off u inner

theorem mem_extent {ty} (cap : Resource p s g log t a (.mem ty c l h perm) w) :
    ∃ r u, Span p s.heap.raw a.inst ty c l h r u ∧
      (r.lo < r.hi → ∃ m, a.inst.flatMode perm = some m) := by
  cases cap with
  | flat _ sat _ _ =>
    cases perm with
    | read => cases sat
    | uninit =>
      obtain ⟨_,_,span⟩ := sat
      exact ⟨_,_,span,fun _ => ⟨_,rfl⟩⟩
  | copy span _ rd _ =>
    refine ⟨_,_,span,fun lt => ?_⟩
    rw [ByteRange.readWorld] at rd
    split at rd
    · rename_i eq; exact False.elim (Nat.ne_of_lt lt (Nat.beq_eq.mp eq))
    obtain ⟨_,id,_⟩ := unmap rd
    exact ⟨_,id⟩
  | own span _ _ _ => exact ⟨_,_,span,fun _ => ⟨_,rfl⟩⟩

private theorem cell_law {ty u m}
    (span : Span p s.heap.raw a.inst ty c l h ⟨loc,off,off+n⟩ u)
    (size : u.byteSize? p.wordWidth p.schema = some n) (pos : 0 < n)
    (allowed : ∀ q, perm = .read q → q = .share .one ∨ ty.isCopy p.schema p.packs = true)
    (mode : a.inst.flatMode perm = some m) :
    Resource p s g log t a (.mem ty c l h perm) w ↔
      ∃ inner, CellPayload p s g log t a loc off u inner perm ∧
        PCM.op (WorldPerm.slotRange loc off (off+n) m) inner = some w := by
  let r : ByteRange := ⟨loc,off,off+n⟩
  have ne : ¬ (r.lo == r.hi) = true := fun eq =>
    Nat.ne_of_lt (Nat.lt_add_of_pos_right pos) (Nat.beq_eq.mp eq)
  have read {q} (eq : perm = .read q) : r.readWorld a.inst q = some (r.world m) := by
    subst perm
    rw [ByteRange.readWorld,ite_eq_right ne]
    exact congrArg (Option.map r.world) mode
  have den (eq : perm = .uninit) :
      denoteFlatCap p.wordWidth a.inst t.tid t.frameId (.mem ty c l h .uninit) = some (r.world m) := by
    subst perm
    have flat : r.flatWorld a.inst .uninit = some (r.world m) := by
      rw [ByteRange.flatWorld,ite_eq_right ne]
      exact congrArg (Option.map r.world) mode
    cases ty <;> change (a.inst.byteRange c l h >>= fun q => q.flatWorld a.inst .uninit) = _
    all_goals rw [span.1]; exact flat
  constructor
  · intro cap
    cases cap with
    | flat hd sat _ _ =>
      cases perm with
      | read => cases sat
      | uninit =>
        cases Option.some.inj (hd.symm.trans (den rfl))
        exact ⟨.empty,rfl,PCM.op_unit_right _⟩
    | copy sp _ rd vis =>
      cases Option.some.inj (sp.1.symm.trans span.1)
      cases Option.some.inj (sp.2.1.symm.trans span.2.1)
      cases Option.some.inj (rd.symm.trans (read rfl))
      exact ⟨_,singleton_vis vis size pos,PCM.op_unit_right _⟩
    | own sp _ vis op =>
      cases Option.some.inj (sp.1.symm.trans span.1)
      cases Option.some.inj (sp.2.1.symm.trans span.2.1)
      cases mode
      exact ⟨_,singleton_vis vis size pos,op⟩
  rintro ⟨inner,payload,op⟩
  cases perm with
  | uninit =>
    cases (show inner = .empty from payload)
    cases Option.some.inj (op.symm.trans (PCM.op_unit_right _))
    exact .flat (den rfl) ⟨_,_,span⟩ True.intro True.intro
  | read q =>
    have vis : ElemRangeVisible p s.heap g.pools g.atoms log (OwnedEntry p s.heap g.pools g.atoms log)
        t.tid t.frameId t.curView true r u inner :=
      .cons size pos payload .nil (PCM.op_unit_right _)
    cases cp : ty.isCopy p.schema p.packs with
    | true =>
      have copy := (ElemTy.isCopy_resolveElem p.schema p.packs span.2.1).trans cp
      cases copy_empty payload copy
      cases Option.some.inj (op.symm.trans (PCM.op_unit_right _))
      exact .copy span cp (read rfl) vis.weaken_exact
    | false =>
      rcases allowed q rfl with rfl | bad
      · cases mode; exact .own span cp vis op
      rw [cp] at bad; cases bad

structure Room (heap : RawHeap) (i : Inst) (cl : ContainerLayout) (c : CellVar)
    (l h : PosExpr) (loc off : Nat) : Prop where
  cell : i.evalNom .cell c = some loc
  left : i.evalPos l = some off
  right : i.evalPos h = some (off+cl.byteSize)
  live : ByteRange.live ⟨loc,off,off+cl.byteSize⟩ heap
  aligned : ByteRange.aligned ⟨loc,off,off+cl.byteSize⟩ heap cl.align

variable {heap : RawHeap} {m : Perm}

private theorem LayoutOf.positive (o : LayoutOf p env cl arm k ps perm tag) :
    0 < cl.byteSize := by
  have ok := o.valid
  unfold layout at ok
  simp only [Bool.and_eq_true] at ok
  exact Nat.pos_of_ne_zero (by
    intro eq
    have ne := ok.1.1.1.2
    rw [eq] at ne
    cases ne)

private theorem Room.range (room : Room heap i cl c l h loc off) :
    i.byteRange c l h = some ⟨loc,off,off+cl.byteSize⟩ :=
  mk_range room.cell room.left room.right (Nat.le_add_right _ _)

private theorem Room.sub (room : Room heap i cl c l h loc off) {j n} (bd : j+n ≤ cl.byteSize) :
    i.byteRange c (l.shift j) (l.shift (j+n)) = some ⟨loc,off+j,off+(j+n)⟩ ∧
    ByteRange.live ⟨loc,off+j,off+(j+n)⟩ heap := by
  have le := Nat.add_le_add_left (Nat.le_add_right j n) off
  have high := Nat.add_le_add_left bd off
  obtain ⟨b,get,alive,_,bound⟩ := room.live
  exact ⟨mk_range room.cell (by rw [Inst.evalPos_shift,room.left]; rfl)
    (by rw [Inst.evalPos_shift,room.left]; rfl) le,
    b,get,fun lt => alive (Nat.lt_of_le_of_lt (Nat.le_add_right off j)
      (Nat.lt_of_lt_of_le lt high)),le,Nat.le_trans high bound⟩

private theorem LayoutOf.span (o : LayoutOf p env cl arm k ps perm tag)
    (room : Room heap i cl c l h loc off) (ids : ps.mapM i.poolId = some qs) :
    Span p heap i (.data k ps) c l h ⟨loc,off,off+cl.byteSize⟩ (.data k qs) := by
  refine ⟨room.range,by rw [resolveElem,ids]; rfl,room.live,cl.align,cl.byteSize,?_,
    room.aligned,?_,o.positive,?_⟩
  · rw [ElemTy.align?,o.look]; rfl
  · rw [ElemTy.byteSize?,o.look]; rfl
  exact (congrArg (· % cl.byteSize) (Nat.add_sub_cancel_left off cl.byteSize)).trans (Nat.mod_self _)

private theorem LayoutOf.field (o : LayoutOf p env cl arm k ps perm tag)
    (room : Room heap i cl c l h loc off) (ids : ps.mapM i.poolId = some qs)
    (mem : f ∈ arm.fields) :
    ∃ u, resolveElem (DeclPool.inst 0 qs) f.ty = some u ∧
      Span p heap i (fieldType ps f) c (l.shift f.off) (l.shift (f.off+(fieldSpan p f).2))
        ⟨loc,off+f.off,off+f.off+(fieldSpan p f).2⟩ u ∧
      u.byteSize? p.wordWidth p.schema = some (fieldSpan p f).2 ∧ 0 < (fieldSpan p f).2 := by
  have fa := o.partition.2 f mem
  obtain ⟨pos,bd⟩ := o.bounds (List.mem_append_left _ (in_map _ mem))
  obtain ⟨u,res⟩ := field_resolve fa ((mapM_inv ids).1.trans o.arity)
  have size := field_size o.index fa res
  have hit := room.sub (j := f.off) bd
  rw [← Nat.add_assoc] at hit
  obtain ⟨al,align,ne,div,offset⟩ := fa.aligned
  have align' : u.align? p.wordWidth p.schema = some al := by
    rw [index_alignOfElem o.index] at align
    cases ty : f.ty <;> rw [ty] at align res
    · cases res; exact align
    all_goals
      obtain ⟨_,_,eq⟩ := option_bind_some res
      cases eq; exact align
  obtain ⟨b,get,_,block⟩ := room.aligned
  refine ⟨u,res,⟨hit.1,field_resolved ids res,hit.2,al,_,align',⟨b,get,Nat.pos_of_ne_zero ne,?_⟩,
    size,pos,?_⟩,size,pos⟩
  · change (b.baseAddr+(off+f.off)) % al = 0
    rw [← Nat.add_assoc]
    exact Nat.mod_eq_zero_of_dvd (Nat.dvd_add
      (Nat.dvd_trans (Nat.dvd_of_mod_eq_zero div) (Nat.dvd_of_mod_eq_zero block))
      (Nat.dvd_of_mod_eq_zero offset))
  dsimp only
  rw [Nat.add_sub_cancel_left,Nat.mod_self]

private theorem field_law (o : LayoutOf p env cl arm k ps perm tag)
    (room : Room s.heap.raw a.inst cl c l h loc off) (ids : ps.mapM a.inst.poolId = some qs)
    (mode : a.inst.flatMode perm = some m) (mem : f ∈ arm.fields) :
    Resource p s g log t a (fieldCap p ps c l perm f) w ↔
      ∃ u inner, resolveElem (DeclPool.inst 0 qs) f.ty = some u ∧
        CellPayload p s g log t a loc (off+f.off) u inner perm ∧
        PCM.op (pieceWorld loc off m (fieldSpan p f)) inner = some w := by
  obtain ⟨u,res,span,size,pos⟩ := o.field room ids mem
  have allowed : ∀ q, perm = .read q → q = .share .one ∨
      (fieldType ps f).isCopy p.schema p.packs = true := by
    intro q eq
    rcases o.allowed _ eq with same | cp
    · exact .inl same
    right
    rw [fieldType,ElemTy.isCopy_mapPool]
    exact field_copy o.look o.get mem cp
  have law := cell_law (g := g) (t := t) (log := log) (w := w) (a := a) (s := s)
    span size pos allowed mode
  have align : pieceWorld loc off m (fieldSpan p f) =
      WorldPerm.slotRange loc (off+f.off) (off+f.off+(fieldSpan p f).2) m := by
    rw [pieceWorld,← Nat.add_assoc]; rfl
  rw [align]
  constructor
  · intro cap
    obtain ⟨_,vis,op⟩ := law.mp cap
    exact ⟨_,_,res,vis,op⟩
  rintro ⟨_,_,hit,vis,op⟩
  cases Option.some.inj (res.symm.trans hit)
  exact law.mpr ⟨_,vis,op⟩

private def FieldPayload (p : Prog) (s : ConcState) (g : ConcGhost) (log : PackLog)
    (t : ThreadState) (loc off : Nat) (qs : List Nat) (fs : List FieldLayout)
    (inner : WorldPerm) : MemPerm → Prop
  | .uninit => inner = .empty
  | .read _ => FieldsVisible p s.heap g.pools g.atoms log (OwnedEntry p s.heap g.pools g.atoms log)
      t.tid t.frameId t.curView true loc off qs fs inner

private theorem fields_law {fs : List FieldLayout} {outer}
    (o : LayoutOf p env cl arm k ps perm tag)
    (room : Room s.heap.raw a.inst cl c l h loc off) (ids : ps.mapM a.inst.poolId = some qs)
    (mode : a.inst.flatMode perm = some m) (sub : ∀ f ∈ fs, f ∈ arm.fields)
    (prod : worldProduct ((fs.map (fieldSpan p)).map (pieceWorld loc off m)) = some outer) :
    Bundle p s g log t a (fs.map (fieldCap p ps c l perm)) w ↔
      ∃ inner, FieldPayload p s g log t loc off qs fs inner perm ∧ PCM.op outer inner = some w := by
  induction fs generalizing outer w with
  | nil =>
    cases prod
    constructor
    · intro vis
      cases vis
      exact ⟨.empty,(by cases perm with | uninit => rfl | read => exact .nil),PCM.op_unit_left _⟩
    rintro ⟨inner,pay,op⟩
    have eq : inner = .empty := by
      cases perm with
      | uninit => exact pay
      | read => cases pay; rfl
    subst inner
    cases Option.some.inj (op.symm.trans (PCM.op_unit_left _))
    exact .nil
  | cons f fs ih =>
    rw [List.map_cons,List.map_cons,worldProduct] at prod
    obtain ⟨tail,rest,split⟩ := option_bind_some prod
    constructor
    · intro vis
      cases vis with
      | cons head more op =>
        obtain ⟨u,x,hit,elem,first⟩ := (field_law (s := s) (a := a) (g := g) (t := t) (log := log)
          o room ids mode (sub f (.head _))).mp head
        obtain ⟨y,children,last⟩ := (ih (fun _ m => sub _ (.tail _ m)) rest).mp more
        obtain ⟨z,join,whole⟩ := untangle first last op
        refine ⟨z,?_,whole _ split⟩
        cases perm with
        | uninit =>
          rw [show x = .empty from elem,show y = .empty from children] at join
          exact Option.some.inj (join.symm.trans (PCM.op_unit_left _))
        | read => exact .cons hit elem children join
    rintro ⟨inner,pay,op⟩
    have parts : ∃ u x y, resolveElem (DeclPool.inst 0 qs) f.ty = some u ∧
        CellPayload p s g log t a loc (off+f.off) u x perm ∧
        FieldPayload p s g log t loc off qs fs y perm ∧ PCM.op x y = some inner := by
      have resolution := o.field room ids (sub f (.head _))
      cases perm with
      | uninit =>
        obtain ⟨_,res,_⟩ := resolution
        cases (show inner = .empty from pay)
        exact ⟨_,_,_,res,rfl,rfl,PCM.op_unit_left _⟩
      | read =>
        cases pay with | cons hit elem children join => exact ⟨_,_,_,hit,elem,children,join⟩
    obtain ⟨_,_,_,hit,elem,children,join⟩ := parts
    obtain ⟨_,_,first,last,whole⟩ := regroup split join op
    exact .cons ((field_law (s := s) (a := a) (g := g) (t := t) (log := log)
      o room ids mode (sub f (.head _))).mpr ⟨_,_,hit,elem,first⟩)
      ((ih (fun _ m => sub _ (.tail _ m)) rest).mpr ⟨_,children,last⟩) whole

private theorem pads_law {pads : List Interval} {outer}
    (o : LayoutOf p env cl arm k ps perm tag)
    (room : Room s.heap.raw a.inst cl c l h loc off)
    (mode : a.inst.flatMode perm = some m) (sub : ∀ x ∈ pads, x ∈ arm.pads)
    (prod : worldProduct (pads.map (pieceWorld loc off m)) = some outer) :
    Bundle p s g log t a (pads.map (padCap c l perm)) w ↔ w = outer := by
  induction pads generalizing w outer with
  | nil =>
    cases prod
    exact ⟨fun h => by cases h; rfl,fun e => by cases e; exact .nil⟩
  | cons x xs ih =>
    rw [List.map_cons,worldProduct] at prod
    obtain ⟨tail,rest,split⟩ := option_bind_some prod
    have bound := o.bounds (List.mem_append_right _ (List.mem_append_left _ (sub x (.head _))))
    obtain ⟨br,live⟩ := room.sub bound.2
    have den : denoteFlatCap p.wordWidth a.inst t.tid t.frameId (padCap c l perm x) =
        some (pieceWorld loc off m x) := pad_world br mode
    constructor
    · intro vis
      cases vis with
      | cons hd tl op =>
        cases hd with
        | flat eq _ _ _ =>
          cases Option.some.inj (den.symm.trans eq)
          cases (ih (fun _ m => sub _ (.tail _ m)) rest).mp tl
          exact Option.some.inj (op.symm.trans split)
    intro eq
    subst w
    exact .cons (.flat den ⟨_,br,live⟩ True.intro True.intro)
      ((ih (fun _ m => sub _ (.tail _ m)) rest).mpr rfl) split

private theorem slice_drop {α} (xs : List α) (j n : Nat) :
    (xs.take n).drop j = (xs.drop j).take (n-j) := by
  induction j generalizing xs n with
  | zero => rfl
  | succ j ih =>
    cases n with
    | zero => rw [List.take_zero,List.drop_nil,Nat.zero_sub,List.take_zero]
    | succ n =>
      cases xs with
      | nil => rw [List.take_nil,List.drop_nil,List.take_nil]
      | cons x xs => rw [Nat.succ_sub_succ_eq_sub]; exact ih xs n

private theorem read_part {bs j len} (read : heap.readBytes loc off n = some bs)
    (le : j+len ≤ n) : heap.readBytes loc (off+j) len = some ((bs.drop j).take len) := by
  unfold RawHeap.readBytes at read ⊢
  cases get : heap.getBlock loc with
  | none => rw [get] at read; cases read
  | some b =>
    rw [get] at read
    dsimp only at read ⊢
    split at read
    · rename_i ok
      have bound : off+j+len ≤ b.size := by
        rw [Nat.add_assoc]; exact Nat.le_trans (Nat.add_le_add_left le off) ok.2.1
      rw [ite_eq_left ⟨ok.1,bound,ok.2.2⟩]
      have raw : (b.bytes.drop off).take n = bs.map some := by
        generalize (b.bytes.drop off).take n = xs at read ⊢
        induction xs generalizing bs with
        | nil => cases read; rfl
        | cons hd tl ih =>
          cases hd with
          | none => cases read
          | some x =>
            change Option.map (x :: ·) _ = some bs at read
            obtain ⟨_,tail,rfl⟩ := unmap read
            rw [List.map_cons,← ih tail]
      have sub := congrArg (fun xs => (xs.drop j).take len) raw
      rw [slice_drop,List.take_take,Nat.min_eq_left (Nat.le_sub_of_add_le' le),
        List.drop_drop,← List.map_drop,← List.map_take] at sub
      rw [sub]
      generalize (bs.drop j).take len = data
      induction data with
      | nil => rfl
      | cons x xs ih => exact congrArg (Option.map (x :: ·)) ih
    contradiction

private theorem slot_nz {rep x word} (ty : rep = SlotRep.ptr ∨ rep = .word true)
    (hit : heap.slotWord ww rep x = some word) : word.toNat ≠ 0 := by
  rcases ty with rfl | rfl
  · cases x <;> try cases hit
    obtain ⟨_,_,rest⟩ := option_bind_some hit
    obtain ⟨_,test,out⟩ := option_bind_some rest
    cases out
    have ok := passed test
    simp only [Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨⟨_,pos⟩,lt⟩ := ok
    rw [uint64_toNat_ofNat_lt (Nat.lt_of_lt_of_le lt ww.maxAddr_le_u64)]
    exact Nat.ne_of_gt (Nat.lt_of_lt_of_le pos (Nat.le_add_right _ _))
  cases x <;> try cases hit
  rw [RawHeap.slotWord] at hit
  split at hit
  · contradiction
  rename_i nz
  cases hit
  exact fun eq => nz ((Bool.or_eq_true _ _).mpr (.inl ((Bool.and_eq_true _ _).mpr ⟨rfl,Nat.beq_eq.mpr eq⟩)))

private theorem slots_nz {reps vs bs j rep}
    (get : listGet reps j = some rep)
    (ty : rep = SlotRep.ptr ∨ rep = .word true)
    (slots : heap.slotBytes ww reps vs = some bs) :
    ww.byteWidth*j+ww.byteWidth ≤ reps.length*ww.byteWidth ∧ decodeBytesNat ((bs.drop (ww.byteWidth*j)).take ww.byteWidth) ≠ 0 := by
  induction reps generalizing j vs bs with
  | nil => cases j <;> cases get
  | cons r rs ih =>
    cases vs with
    | nil => cases slots
    | cons x xs =>
      obtain ⟨word,hit,rest⟩ := option_bind_some slots
      obtain ⟨tail,sub,out⟩ := option_bind_some rest
      cases out
      have len : (encodeWidth ww.intWidth word).length = ww.byteWidth := encodeWidth_length ..
      rw [List.length_cons,Nat.succ_mul rs.length]
      cases j with
      | zero =>
        cases get
        rw [Nat.mul_zero,Nat.zero_add,List.drop_zero,← len,List.take_left]
        refine ⟨by rw [len]; exact Nat.le_add_left _ _,?_⟩
        rw [encodeWidth,decodeBytesNat_encodeBytesNat,Nat.mod_eq_of_lt
          (show word.toNat < 256 ^ ww.intWidth.byteWidth from RawHeap.slotWord_bound hit)]
        exact slot_nz ty hit
      | succ j =>
        obtain ⟨bd,nz⟩ := ih (j := j) get sub
        rw [Nat.mul_succ]
        refine ⟨Nat.add_le_add_right bd _,?_⟩
        rw [Nat.add_comm (ww.byteWidth*j),← List.drop_drop (j := ww.byteWidth) (i := ww.byteWidth*j),
          show (List.drop ww.byteWidth (encodeWidth ww.intWidth word ++ tail)) = tail from
            len ▸ List.drop_left]
        exact nz

private theorem any_true {α} {xs : List α} {f : α → Bool} (ok : xs.any f = true) :
    ∃ x ∈ xs, f x = true := by
  induction xs with
  | nil => cases ok
  | cons x xs ih =>
    rcases (Bool.or_eq_true _ _).mp ok with hd | tl
    · exact ⟨_,.head _,hd⟩
    obtain ⟨_,m,h⟩ := ih tl
    exact ⟨_,.tail _ m,h⟩

private def NonzeroAt (ww : WordWidth) (heap : RawHeap) (loc off : Nat) :=
  ∃ bs, heap.readBytes loc off ww.byteWidth = some bs ∧ decodeBytesNat bs ≠ 0

private theorem slot_nonzero_at {reps vs bs j}
    (check : j % ww.byteWidth == 0 && (match listGet reps (j / ww.byteWidth) with
      | some .ptr | some (.word true) => true | _ => false) = true)
    (slots : heap.slotBytes ww reps vs = some bs)
    (read : heap.readBytes loc off (reps.length*ww.byteWidth) = some bs) :
    NonzeroAt ww heap loc (off+j) := by
  obtain ⟨aligned,rule⟩ := (Bool.and_eq_true _ _).mp check
  have eq := Nat.div_add_mod j ww.byteWidth
  rw [Nat.beq_eq.mp aligned,Nat.add_zero] at eq
  have nz : ∃ rep, listGet reps (j/ww.byteWidth) = some rep ∧ (rep = .ptr ∨ rep = .word true) := by
    split at rule
    · exact ⟨_,by assumption,.inl rfl⟩
    · exact ⟨_,by assumption,.inr rfl⟩
    contradiction
  obtain ⟨_,get,ty⟩ := nz
  obtain ⟨bound,ok⟩ := slots_nz get ty slots
  rw [eq] at bound ok
  exact ⟨_,read_part read bound,ok⟩

private theorem elem_nonzero {vh pools atoms R tid frame v ex u j fuel}
    (idx : index p = some env)
    (test : elemHasNonZeroAt env fuel f.ty j = true)
    (res : resolveElem (DeclPool.inst 0 qs) f.ty = some u)
    (vis : ElemVisible p vh pools atoms log R tid frame v ex loc off u w) :
    NonzeroAt p.wordWidth vh.raw loc (off+j) := by
  have same := (index_sound idx).prog
  subst p
  induction fuel generalizing f qs off u j w with
  | zero =>
    cases ty : f.ty <;> rw [ty] at test res <;> try cases test
    obtain ⟨_,_,eq⟩ := option_bind_some res
    cases eq
    cases vis with
    | pack _ _ _ _ _ _ slots read _ _ => exact slot_nonzero_at test slots read
  | succ fuel ih =>
    cases ty : f.ty <;> rw [ty] at test res
    · cases test
    · obtain ⟨_,_,eq⟩ := option_bind_some res
      cases eq
      cases vis with
      | @data _ _ _ t _ cl _ arm _ look _ disc get fields =>
        rw [elemHasNonZeroAt,index_layouts idx,look,Option.any_some] at test
        split at test
        · rename_i arm' unit arms
          rw [unit] at disc
          cases disc
          rw [arms] at get
          cases get
          obtain ⟨child,m,h⟩ := any_true test
          obtain ⟨lt,hit⟩ := (Bool.and_eq_true _ _).mp h
          obtain ⟨_,_,resolveF,elem⟩ := field_vis m fields
          have nz := ih hit resolveF elem
          rw [Nat.add_assoc,Nat.add_sub_of_le (of_decide_eq_true lt)] at nz
          exact nz
        contradiction
    obtain ⟨_,_,eq⟩ := option_bind_some res
    cases eq
    cases vis with
    | pack _ _ _ _ _ _ slots read _ _ => exact slot_nonzero_at test slots read

theorem niche_disc {vh pools atoms R tid frame v ex d}
    (idx : index p = some env)
    (geo : geometry env cl arm 1 = true) (disc : cl.disc = .nicheZero d)
    (fields : FieldsVisible p vh pools atoms log R tid frame v ex loc off qs arm.fields w) :
    vh.raw.discArm p.wordWidth loc off cl.disc = some 1 := by
  unfold geometry at geo
  have some_of_is {α} {r : Option α} (h : r.isSome = true) : ∃ x, r = some x := by
    cases r with | none => cases h | some => exact ⟨_,rfl⟩
  obtain ⟨_,eq⟩ := some_of_is geo
  ·
    obtain ⟨_,_,tail⟩ := option_bind_some eq
    obtain ⟨_,_,rest⟩ := option_bind_some tail
    rw [disc] at rest
    dsimp only [nat_beq_self,ite_true] at rest
    obtain ⟨child,m,h⟩ := any_true (passed rest)
    obtain ⟨lt,hit⟩ := (Bool.and_eq_true _ _).mp h
    obtain ⟨_,_,resolveF,elem⟩ := field_vis m fields
    obtain ⟨bs,read,nz⟩ := elem_nonzero idx hit resolveF elem
    rw [Nat.add_assoc,Nat.add_sub_of_le (of_decide_eq_true lt)] at read
    rw [disc,RawHeap.discArm,read,Option.bind_eq_bind,Option.bind_some,ite_eq_right nz]
    rfl

private def TagReads (ww : WordWidth) (heap : RawHeap) (cl : ContainerLayout) (loc off j : Nat)
    (perm : MemPerm) :=
  perm = .uninit ∨ (∃ d, cl.disc = .nicheZero d ∧ j = 1) ∨
    heap.discArm ww loc off cl.disc = some j

private theorem LayoutOf.disc_bound (o : LayoutOf p env cl arm k ps perm tag) :
    let d := discRange p.wordWidth cl.disc (tag.getD 0)
    d.1+d.2 ≤ cl.byteSize := by
  have posCase {n : Nat} {d} (eq : discRange p.wordWidth cl.disc (tag.getD 0) = (d,n)) (ne : n ≠ 0) :
      d+n ≤ cl.byteSize := by
    refine (o.bounds (x := (d,n)) (List.mem_append_right _ (List.mem_append_right _ ?_))).2
    rw [eq,discPieces,ite_eq_right ne]
    exact .head _
  dsimp only
  cases disc : cl.disc with
  | unit => exact Nat.zero_le _
  | tag d w => exact posCase (by rw [disc]) (Nat.ne_of_gt w.byteWidth_pos)
  | nicheZero d =>
    have ok := o.valid
    unfold layout at ok
    rw [disc] at ok
    have len : cl.arms.length = 2 := Nat.beq_eq.mp
      ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp
        ((Bool.and_eq_true _ _).mp ok).1).2).1).1
    have lt : 0 < cl.arms.length := by rw [len]; decide
    obtain ⟨_,_,_,ordered,per,til⟩ := geometry_sound (layout_arm o.valid
      ((listGet_eq cl.arms 0).trans (List.getElem?_eq_getElem lt))).1
    have bd := (til.bounds.2 (d,p.wordWidth.byteWidth) (perm_at per
      (List.mem_append_right _ (List.mem_append_right _ (by
        have ew : env.wordWidth = p.wordWidth := congrArg Prog.wordWidth (index_sound o.index).prog
        rw [disc,ew]
        cases p.wordWidth <;> exact .head _))))).2.2
    rw [discRange]
    dsimp only
    split
    · exact bd
    exact Nat.le_trans (Nat.le_add_right _ _) bd

private theorem tag_den {j} (o : LayoutOf p env cl arm k ps perm (some j))
    (room : Room s.heap.raw a.inst cl c l h loc off) (mode : a.inst.flatMode perm = some m) :
    denoteFlatCap p.wordWidth a.inst t.tid t.frameId (tagCap p.wordWidth cl k c l h perm j) =
      some (pieceWorld loc off m (discRange p.wordWidth cl.disc j)) := by
  have bd := Nat.add_le_add_left o.disc_bound off
  rw [← Nat.add_assoc] at bd
  rw [tagCap,denoteFlatCap,room.range,Option.bind_eq_bind,Option.bind_some,guard]
  dsimp only [Option.getD] at bd ⊢
  rw [ite_eq_left bd]
  dsimp only [bind,pure,Option.bind]
  rw [pieceWorld,← Nat.add_assoc]
  split
  · rename_i eq
    rw [Nat.beq_eq.mp eq,Nat.add_zero,WorldPerm.slotRange_empty]
  rw [mode]; rfl

private theorem tag_law {outer}
    (o : LayoutOf p env cl arm k ps perm tag)
    (room : Room s.heap.raw a.inst cl c l h loc off) (mode : a.inst.flatMode perm = some m)
    (prod : worldProduct ((discPieces (discRange p.wordWidth cl.disc (tag.getD 0))).map (pieceWorld loc off m)) =
      some outer) :
    Bundle p s g log t a (tag.toList.map (tagCap p.wordWidth cl k c l h perm)) w ↔
      w = outer ∧ TagReads p.wordWidth s.heap.raw cl loc off (tag.getD 0) perm := by
  have disc := o.disc
  cases tag with
  | none =>
    have unit : cl.disc = .unit := of_decide_eq_true disc.symm
    rw [unit] at prod
    cases prod
    constructor
    · intro vis
      cases vis
      exact ⟨rfl,.inr (.inr (by rw [unit]; rfl))⟩
    rintro ⟨rfl,_⟩; exact .nil
  | some j =>
    have non : cl.disc ≠ .unit := fun e => by rw [e] at disc; cases disc
    let d := discRange p.wordWidth cl.disc j
    have val : pieceWorld loc off m d = outer := by
      change worldProduct ((discPieces d).map _) = some outer at prod
      rw [discPieces] at prod
      split at prod
      · rename_i eq
        cases prod
        rw [pieceWorld,eq,Nat.add_zero,WorldPerm.slotRange_empty]
      exact Option.some.inj ((PCM.op_unit_right _).symm.trans prod)
    have den := tag_den (t := t) (s := s) (a := a) o room mode
    rw [show discRange p.wordWidth cl.disc j = d from rfl,val] at den
    constructor
    · intro vis
      cases vis with
      | cons hd tl op =>
        cases tl
        cases Option.some.inj (op.symm.trans (PCM.op_unit_right _))
        cases hd with
        | flat eq sat _ _ =>
          refine ⟨Option.some.inj (eq.symm.trans den),?_⟩
          obtain ⟨_,_,_,br,_,_,_,_,look,_,_,_,_,body⟩ := sat
          cases Option.some.inj (room.range.symm.trans br)
          cases Option.some.inj (o.look.symm.trans look)
          rcases body with un | ⟨shape,j1,_⟩ | read
          · exact .inl un
          · exact .inr (.inl ⟨_,shape,j1⟩)
          exact .inr (.inr read)
    rintro ⟨rfl,seen⟩
    obtain ⟨b,get,live,low,high⟩ := room.live
    have armGet : listGet cl.arms j = some arm := o.get
    rw [listGet_eq] at armGet
    obtain ⟨lt,_⟩ := List.getElem?_eq_some_iff.mp armGet
    refine .cons (.flat den ⟨_,cl,b,room.range,get,fun _ => live (Nat.lt_add_of_pos_right o.positive),
      low,high,o.look,room.aligned,lt,non,?_,?_⟩ True.intro True.intro) .nil (PCM.op_unit_right _)
    · cases shape : cl.disc with
      | unit => contradiction
      | tag => exact ⟨rfl,rfl⟩
      | nicheZero =>
        have ok := o.valid
        unfold layout at ok
        rw [shape] at ok
        have len : cl.arms.length = 2 := Nat.beq_eq.mp
          ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp
            ((Bool.and_eq_true _ _).mp ok).1).2).1).1
        rw [len] at lt
        refine ⟨rfl,?_⟩
        cases j with
        | zero => exact .inl ⟨rfl,rfl⟩
        | succ n =>
          cases Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (Nat.lt_of_succ_lt_succ lt))
          exact .inr ⟨rfl,rfl⟩
    rcases seen with un | ⟨d,shape,one⟩ | read
    · exact .inl un
    · change j = 1 at one
      subst j
      rw [shape]
      exact .inr (.inl ⟨rfl,rfl,rfl⟩)
    exact .inr (.inr read)

private theorem payload_join {inner} (o : LayoutOf p env cl arm k ps perm tag)
    (ids : ps.mapM a.inst.poolId = some qs)
    (disc : TagReads p.wordWidth s.heap.raw cl loc off (tag.getD 0) perm)
    (pay : FieldPayload p s g log t loc off qs arm.fields inner perm) :
    CellPayload p s g log t a loc off (.data k qs) inner perm := by
  cases perm with
  | uninit => exact pay
  | read q =>
    refine .data o.look ((mapM_inv ids).1.trans o.arity) ?_ o.get pay
    rcases disc with bad | ⟨_,shape,armEq⟩ | read
    · contradiction
    · have geo := (layout_arm o.valid o.get).1
      rw [armEq] at geo ⊢
      exact niche_disc o.index geo shape pay
    exact read

private theorem payload_split {inner} (o : LayoutOf p env cl arm k ps perm tag)
    (allowed : tag = none ∨ perm = .uninit)
    (pay : CellPayload p s g log t a loc off (.data k qs) inner perm) :
    TagReads p.wordWidth s.heap.raw cl loc off (tag.getD 0) perm ∧
    FieldPayload p s g log t loc off qs arm.fields inner perm := by
  cases perm with
  | uninit => exact ⟨.inl rfl,pay⟩
  | read q =>
    cases allowed.resolve_right (fun h => nomatch h)
    have unit : cl.disc = .unit := of_decide_eq_true o.disc.symm
    cases pay with
    | data look _ read get fs =>
      cases Option.some.inj (o.look.symm.trans look)
      rw [unit] at read
      cases read
      cases Option.some.inj (o.get.symm.trans get)
      exact ⟨.inr (.inr (by rw [unit]; rfl)),fs⟩

theorem arm_law (o : LayoutOf p env cl arm k ps perm tag)
    (room : Room s.heap.raw a.inst cl c l h loc off) (ids : ps.mapM a.inst.poolId = some qs)
    (mode : a.inst.flatMode perm = some m) :
    Bundle p s g log t a (armCaps p cl arm k ps c l h perm tag) w ↔
      TagReads p.wordWidth s.heap.raw cl loc off (tag.getD 0) perm ∧
      ∃ inner, FieldPayload p s g log t loc off qs arm.fields inner perm ∧
        PCM.op (WorldPerm.slotRange loc off (off+cl.byteSize) m) inner = some w := by
  have prod := tile_world loc off m o.partition.1
  rw [List.map_append,List.map_append,Nat.add_zero] at prod
  obtain ⟨fw,others,fields,rest,op⟩ := (product_append _ _).mp prod
  obtain ⟨pw,tw,pads,disc,op'⟩ := (product_append _ _).mp rest
  unfold armCaps
  rw [List.append_assoc]
  have swap : (armCaps p cl arm k ps c l h perm tag).Perm
      (arm.fields.map (fieldCap p ps c l perm) ++ (arm.pads.map (padCap c l perm) ++
        tag.toList.map (tagCap p.wordWidth cl k c l h perm))) := by
    unfold armCaps
    rw [List.append_assoc]
    exact List.perm_append_comm.trans (by rw [List.append_assoc])
  constructor
  · intro all
    rw [← List.append_assoc] at all
    have vis := CapListVis_perm swap all
    obtain ⟨_,_,left,right,join⟩ :=
      (bundle_append (p := p) (s := s) (g := g) (t := t) (a := a) _ _).mp vis
    obtain ⟨_,_,pv,tv,combine⟩ :=
      (bundle_append (p := p) (s := s) (g := g) (t := t) (a := a) _ _).mp right
    obtain ⟨inner,pay,field⟩ :=
      (fields_law (s := s) (g := g) (a := a) (t := t) o room ids mode (fun _ => id) fields).mp left
    cases (pads_law (s := s) (g := g) (a := a) (t := t) o room mode (fun _ => id) pads).mp pv
    obtain ⟨eq,read⟩ := (tag_law (s := s) (g := g) (a := a) (t := t) o room mode disc).mp tv
    cases eq
    cases Option.some.inj (combine.symm.trans op')
    rw [PCM.op_comm] at field
    obtain ⟨_,total,whole⟩ := PCM.op_assoc_right field join
    cases Option.some.inj (total.symm.trans op)
    rw [PCM.op_comm] at whole
    exact ⟨read,inner,pay,whole⟩
  rintro ⟨read,inner,pay,join⟩
  rw [← List.append_assoc]
  apply CapListVis_perm swap.symm
  rw [PCM.op_comm] at join
  obtain ⟨_,sub,whole⟩ := PCM.op_assoc_left op join
  rw [PCM.op_comm] at sub
  apply (bundle_append (s := s) (g := g) (a := a) (t := t) _ _).mpr
  refine ⟨_,_,(fields_law (s := s) (g := g) (a := a) (t := t) o room ids mode
    (fun _ => id) fields).mpr ⟨_,pay,sub⟩,?_,whole⟩
  exact (bundle_append (s := s) (g := g) (a := a) (t := t) _ _).mpr
    ⟨_,_,(pads_law (s := s) (g := g) (a := a) (t := t) o room mode (fun _ => id) pads).mpr rfl,
      (tag_law (s := s) (g := g) (a := a) (t := t) o room mode disc).mpr ⟨rfl,read⟩,op'⟩

private theorem is_one {one n} (act : Active p types s g log t a.toActivation)
    (val : a.ctx.val one = some (.isOne n l h)) :
    ∃ off, a.inst.evalPos l = some off ∧ a.inst.evalPos h = some (off+n) := by
  obtain ⟨z,_,sat,_⟩ := act.regsSat _ _ val
  cases z <;> try contradiction
  obtain ⟨off,left,right,_⟩ := sat
  rw [Nat.mul_one] at right
  exact ⟨_,left,right⟩

theorem parent_law (o : LayoutOf p env cl arm k ps perm tag)
    (room : Room s.heap.raw a.inst cl c l h loc off) (ids : ps.mapM a.inst.poolId = some qs)
    (mode : a.inst.flatMode perm = some m) :
    Resource p s g log t a (.mem (.data k ps) c l h perm) w ↔
      ∃ inner, CellPayload p s g log t a loc off (.data k qs) inner perm ∧
        PCM.op (WorldPerm.slotRange loc off (off+cl.byteSize) m) inner = some w :=
  cell_law (o.span room ids) (by rw [ElemTy.byteSize?,o.look]; rfl) o.positive o.allowed mode

private theorem split_layout (o : LayoutOf p env cl arm k ps perm tag)
    (allowed : tag = none ∨ perm = .uninit)
    (one : ∃ off, a.inst.evalPos l = some off ∧ a.inst.evalPos h = some (off+cl.byteSize))
    (cap : Resource p s g log t a (.mem (.data k ps) c l h perm) w) :
    Bundle p s g log t a (armCaps p cl arm k ps c l h perm tag) w := by
  obtain ⟨off,left,right⟩ := one
  obtain ⟨⟨loc,lo,hi⟩,_,⟨br,res,live,_,_,align,ok,_⟩,mode⟩ := mem_extent cap
  obtain ⟨cell,lo',hi'⟩ := byteRange_inv br
  have loEq : lo = off := Option.some.inj (lo'.symm.trans left)
  have hiEq : hi = off+cl.byteSize := Option.some.inj (hi'.symm.trans right)
  subst lo hi
  obtain ⟨qs,ids,eq⟩ := option_bind_some res
  cases eq
  rw [ElemTy.align?,o.look] at align
  cases align
  have room : Room s.heap.raw a.inst cl c l h loc off := ⟨cell,left,right,live,ok⟩
  obtain ⟨_,flat⟩ := mode (Nat.lt_add_of_pos_right o.positive)
  obtain ⟨inner,pay,join⟩ :=
    (parent_law (s := s) (g := g) (a := a) (t := t) o room ids flat).mp cap
  obtain ⟨read,children⟩ := payload_split o allowed pay
  exact (arm_law (s := s) (g := g) (a := a) (t := t) o room ids flat).mpr
    ⟨read,inner,children,join⟩

private theorem in_bundle {cap cs} (mem : cap ∈ cs) (vis : Bundle p s g log t a cs w) :
    ∃ x, Resource p s g log t a cap x := by
  induction mem generalizing w with
  | head => cases vis with | cons hd _ _ => exact ⟨_,hd⟩
  | tail _ _ ih => cases vis with | cons _ tl _ => exact ih tl

private def Occupied (heap : RawHeap) (i : Inst) (c : CellVar) (perm : MemPerm) (stop : Nat) :=
  ∃ loc b m, i.evalNom .cell c = some loc ∧ heap.getBlock loc = some b ∧
    b.alive = true ∧ stop ≤ b.size ∧ i.flatMode perm = some m

private theorem sub_occupied {r : ByteRange} {d n}
    (left : i.evalPos l = some off) (pos : 0 < n)
    (br : i.byteRange c (l.shift d) (l.shift (d+n)) = some r)
    (live : r.live heap) (paid : r.lo < r.hi → ∃ m, i.flatMode perm = some m) :
    Occupied heap i c perm (off+(d+n)) := by
  obtain ⟨cell,lo,hi⟩ := byteRange_inv br
  rw [Inst.evalPos_shift,left,Option.map_some] at lo hi
  have lt : r.lo < r.hi := by
    rw [← Option.some.inj lo,← Option.some.inj hi]
    exact Nat.add_lt_add_left (Nat.lt_add_of_pos_right pos) _
  obtain ⟨b,get,alive,_,bd⟩ := live
  obtain ⟨m,mode⟩ := paid lt
  exact ⟨_,b,m,cell,get,alive lt,(Option.some.inj hi).symm ▸ bd,mode⟩

private theorem pad_occupied {x : Interval} (left : a.inst.evalPos l = some off)
    (pos : 0 < x.2) (cap : Resource p s g log t a (padCap c l perm x) w) :
    Occupied s.heap.raw a.inst c perm (off+(x.1+x.2)) := by
  cases cap with
  | flat den sat _ _ =>
    obtain ⟨r,br,live⟩ := sat
    refine sub_occupied left pos br live ?_
    intro lt
    rw [padCap,denoteFlatCap,br,Option.bind_eq_bind,Option.bind_some,ByteRange.flatWorld] at den
    split at den
    · rename_i eq; exact False.elim (Nat.ne_of_lt lt (Nat.beq_eq.mp eq))
    obtain ⟨_,mode,_⟩ := unmap den
    exact ⟨_,mode⟩

private theorem tag_occupied {j} (left : a.inst.evalPos l = some off)
    (pos : 0 < (discRange p.wordWidth cl.disc j).2)
    (cap : Resource p s g log t a (tagCap p.wordWidth cl k c l h perm j) w) :
    Occupied s.heap.raw a.inst c perm (off+((discRange p.wordWidth cl.disc j).1+(discRange p.wordWidth cl.disc j).2)) := by
  cases cap with
  | flat den sat _ _ =>
    obtain ⟨_,_,b,br,get,live,_,bound,_⟩ := sat
    obtain ⟨cell,lo,_⟩ := byteRange_inv br
    rw [tagCap,denoteFlatCap,br,Option.bind_eq_bind,Option.bind_some] at den
    obtain ⟨_,guard,tail⟩ := option_bind_some den
    split at tail
    · rename_i eq; exact False.elim (Nat.ne_of_gt pos (Nat.beq_eq.mp eq))
    obtain ⟨_,mode,_⟩ := option_bind_some tail
    refine ⟨_,b,_,cell,get,live pos,?_,mode⟩
    rw [Option.some.inj (left.symm.trans lo),← Nat.add_assoc]
    unfold _root_.guard at guard
    split at guard
    · exact Nat.le_trans (by assumption) bound
    contradiction

private theorem arm_occupied (o : LayoutOf p env cl arm k ps perm tag)
    (left : a.inst.evalPos l = some off)
    (vis : Bundle p s g log t a (armCaps p cl arm k ps c l h perm tag) w) :
    Occupied s.heap.raw a.inst c perm (off+cl.byteSize) := by
  obtain ⟨_,per,til⟩ := o.partition.1
  obtain ⟨x,hit,_,high⟩ := covers_byte til (Nat.zero_le (cl.byteSize-1))
    (Nat.sub_lt o.positive (Nat.zero_lt_succ _))
  obtain ⟨_,pos,bound⟩ := til.bounds.2 x hit
  have eq := Nat.le_antisymm bound (Nat.le_of_pred_lt high)
  rw [← eq]
  rcases List.mem_append.mp (perm_at per.symm hit) with fields | rest
  · obtain ⟨f,mem,rfl⟩ := from_map fields
    obtain ⟨_,cap⟩ := in_bundle (List.mem_append_left _ (List.mem_append_right _ (in_map _ mem))) vis
    obtain ⟨_,_,span,paid⟩ := mem_extent cap
    exact sub_occupied left pos span.1 span.2.2.1 paid
  rcases List.mem_append.mp rest with pads | disc
  · obtain ⟨_,cap⟩ := in_bundle (List.mem_append_right _ (in_map _ pads)) vis
    exact pad_occupied left pos cap
  rw [discPieces] at disc
  split at disc
  · cases disc
  have same := List.mem_singleton.mp disc
  subst x
  cases tag with
  | none =>
    have unit : cl.disc = .unit := of_decide_eq_true o.disc.symm
    rw [unit] at pos; cases pos
  | some j =>
    obtain ⟨_,cap⟩ := in_bundle (List.mem_append_left _ (List.mem_append_left _
      (in_map _ (show j ∈ (some j).toList from .head _)))) vis
    exact tag_occupied left pos cap

private def AlignRule (env : Env) (cl : ContainerLayout) (arm : ArmLayout)
    (ps : List PoolRef) (tag : Option Nat) :=
  tag.isSome = true ∨ cl.align = 1 ∨ ∃ f ∈ arm.fields, env.alignOfElem (fieldType ps f) = some cl.align

private theorem join_layout (o : LayoutOf p env cl arm k ps perm tag)
    (align : AlignRule env cl arm ps tag) (ids : ps.mapM a.inst.poolId = some qs)
    (one : ∃ off, a.inst.evalPos l = some off ∧ a.inst.evalPos h = some (off+cl.byteSize))
    (vis : Bundle p s g log t a (armCaps p cl arm k ps c l h perm tag) w) :
    Resource p s g log t a (.mem (.data k ps) c l h perm) w := by
  obtain ⟨off,left,right⟩ := one
  obtain ⟨loc,b,m,cell,get,live,bd,mode⟩ := arm_occupied o left vis
  have aligned : ByteRange.aligned ⟨loc,off,off+cl.byteSize⟩ s.heap.raw cl.align := by
    rcases align with tg | unit | ⟨f,mem,al⟩
    · cases tag with
      | none => cases tg
      | some j =>
        obtain ⟨_,cap⟩ := in_bundle (List.mem_append_left _ (List.mem_append_left _
          (in_map _ (show j ∈ (some j).toList from .head _)))) vis
        cases cap with
        | flat _ sat _ _ =>
          obtain ⟨_,_,_,br,_,_,_,_,look,ok,_⟩ := sat
          cases Option.some.inj (o.look.symm.trans look)
          cases Option.some.inj ((mk_range cell left right (Nat.le_add_right _ _)).symm.trans br)
          exact ok
    · rw [unit]; exact ⟨_,get,Nat.zero_lt_succ _,Nat.mod_one _⟩
    obtain ⟨_,cap⟩ := in_bundle (List.mem_append_left _ (List.mem_append_right _ (in_map _ mem))) vis
    obtain ⟨_,_,⟨br,res,_,al',_,found,⟨b',blk,positive,ok⟩,_⟩,_⟩ := mem_extent cap
    obtain ⟨cell',start,_⟩ := byteRange_inv br
    rw [Inst.evalPos_shift,left,Option.map_some] at start
    rw [← Option.some.inj (cell.symm.trans cell')] at blk
    cases Option.some.inj (get.symm.trans blk)
    have fa := o.partition.2 f mem
    obtain ⟨_,hit,_,_,offset⟩ := fa.aligned
    have same : env.alignOfElem f.ty = some cl.align := by
      unfold fieldType at al
      cases ty : f.ty <;> rw [ty] at al <;> exact al
    cases Option.some.inj (same.symm.trans hit)
    have name : al' = cl.align := by
      rw [index_alignOfElem o.index] at al
      cases ty : fieldType ps f <;> rw [ty] at res al
      · cases res; exact Option.some.inj (found.symm.trans al)
      all_goals
        obtain ⟨_,_,eq⟩ := option_bind_some res
        cases eq; exact Option.some.inj (found.symm.trans al)
    subst al'
    rw [← Option.some.inj start,← Nat.add_assoc] at ok
    refine ⟨b,get,positive,?_⟩
    exact Nat.mod_eq_zero_of_dvd ((Nat.dvd_add_iff_left (Nat.dvd_of_mod_eq_zero offset)).mpr
      (Nat.dvd_of_mod_eq_zero ok))
  have room : Room s.heap.raw a.inst cl c l h loc off :=
    ⟨cell,left,right,⟨b,get,fun _ => live,Nat.le_add_right _ _,bd⟩,aligned⟩
  obtain ⟨seen,inner,fields,op⟩ :=
    (arm_law (s := s) (g := g) (a := a) (t := t) o room ids mode).mp vis
  exact (parent_law (s := s) (g := g) (a := a) (t := t) o room ids mode).mpr
    ⟨inner,payload_join o ids seen fields,op⟩

private theorem split_checked {src one fs ds tags}
    (idx : index p = some env) (sc : schemaOK env = true)
    (act : Active p types s g g.log t a.toActivation)
    (edge : Verify.splitFields env a.ctx src one fs ds tags = some y) :
    Local p types s g t a y t.regs t.deps := by
  obtain ⟨⟨cap,x⟩,take,rest⟩ := option_bind_some edge
  cases cap <;> try cases rest
  rename_i ty c l h perm
  cases ty <;> try cases rest
  obtain ⟨_,guard,rest⟩ := option_bind_some rest
  obtain ⟨_,look,rest⟩ := option_bind_some rest
  obtain ⟨_,test,rest⟩ := option_bind_some rest
  obtain ⟨_,pieces,bind⟩ := option_bind_some rest
  obtain ⟨cl,arm,_,_,o,_,val,rfl⟩ := parse_pieces idx sc pieces
  cases Option.some.inj (look.symm.trans ((index_layouts idx _).trans o.look))
  cases Option.some.inj ((of_decide_eq_true (passed test)).symm.trans val)
  have allowed : tags.map (·.2.1) = none ∨ perm = .uninit := by
    cases tags with
    | none => exact .inl rfl
    | some z => exact .inr (of_decide_eq_true ((Bool.and_eq_true _ _).mp (passed guard)).2)
  have ed := EditOk.take take True.intro
  have wx := ed.wf act.context
  obtain ⟨add,origin⟩ := EditOk.bindMany wx bind (fun _ m => (arm_ordinary m).1)
  have cl := act.capsClosed _ _ (Ctx.take_inv take).1
  unfold Ctx.val at val
  rw [ed.vs] at val
  have single := is_one act val
  refine local_caps (ed.trans add) ?_ ?_ ?_
  · intro j u cap
    rcases origin _ _ cap with m | old
    · exact arm_closed m cl
    exact act.capsClosed _ _ (from_take take old)
  · intro j u cap
    rcases origin _ _ cap with m | old
    · exact (arm_ordinary m).2 ..
    exact act.linked _ _ (from_take take old)
  intro log cur
  obtain ⟨_,_,hd,tl,op⟩ := extract_cap (a := a) (t := t) (s := s) (g := g) take cur.resources
  exact put_many wx bind (split_layout o allowed single hd) tl op

private theorem mode_closed {Γ : NomScope} (o : LayoutOf p env cl arm k ps perm tag)
    (closed : ∀ cap ∈ armCaps p cl arm k ps c l h perm tag, CapTy.closedIn Γ cap = true) :
    perm.closedIn Γ = true := by
  obtain ⟨_,per,til⟩ := o.partition.1
  obtain ⟨_,hit,_⟩ := covers_byte til (Nat.zero_le _) o.positive
  rcases List.mem_append.mp (perm_at per.symm hit) with fields | rest
  · obtain ⟨_,mem,_⟩ := from_map fields
    exact ((Bool.and_eq_true _ _).mp
      (closed _ (List.mem_append_left _ (List.mem_append_right _ (in_map _ mem))))).2
  rcases List.mem_append.mp rest with pads | disc
  · exact ((Bool.and_eq_true _ _).mp (closed _ (List.mem_append_right _ (in_map _ pads)))).2
  cases tag with
  | none =>
    have unit : cl.disc = .unit := of_decide_eq_true o.disc.symm
    rw [unit] at disc; cases disc
  | some j =>
    exact ((Bool.and_eq_true _ _).mp (closed _ (List.mem_append_left _
      (List.mem_append_left _ (in_map _ (show j ∈ (some j).toList from .head _)))))).2

private theorem join_checked {one fs ds tags dst}
    (idx : index p = some env) (sc : schemaOK env = true)
    (act : Active p types s g g.log t a.toActivation)
    (edge : Verify.joinFields env a.ctx k c perm fs ds one dst ps tags = some y) :
    Update p types s g t a y := by
  obtain ⟨v,val,rest⟩ := option_bind_some edge
  cases v <;> try cases rest
  rename_i n l0 h0
  obtain ⟨cl0,look,rest⟩ := option_bind_some rest
  obtain ⟨arm0,ag,rest⟩ := option_bind_some rest
  obtain ⟨_,guard,rest⟩ := option_bind_some rest
  obtain ⟨_,pieces,rest⟩ := option_bind_some rest
  obtain ⟨x,consume,bind⟩ := option_bind_some rest
  obtain ⟨cl,arm,l,h,o,⟨cp,cell⟩,single,rfl⟩ := parse_pieces idx sc pieces
  cases Option.some.inj (look.symm.trans ((index_layouts idx _).trans o.look))
  cases Option.some.inj (ag.symm.trans o.get)
  cases Option.some.inj (val.symm.trans single)
  have align : AlignRule env cl0 arm0 ps (tags.map Prod.fst) := by
    rcases (Bool.or_eq_true _ _).mp (passed guard) with both | someField
    · rcases (Bool.or_eq_true _ _).mp both with tg | unit
      · exact .inl (by cases tags <;> exact tg)
      exact .inr (.inl (Nat.beq_eq.mp unit))
    obtain ⟨f,mem,hit⟩ := any_true someField
    refine .inr (.inr ⟨f,mem,?_⟩)
    cases eq : env.alignOfElem (fieldType ps f) with
    | none => rw [eq] at hit; cases hit
    | some al => rw [eq] at hit; exact congrArg some (Nat.beq_eq.mp hit)
  obtain ⟨ed,old⟩ := EditOk.consume act.context consume (fun _ m => (arm_ordinary m).1)
  have wx := ed.wf act.context
  have add := ed.trans (EditOk.bind wx bind True.intro)
  have mode : perm.closedIn a.ctx.names = true := by
    apply mode_closed (c := c) (l := l0) (h := h0) o
    intro cap mem
    obtain ⟨len,per⟩ := Ctx.consume_liveCaps consume
    rw [← zip_right len] at mem
    obtain ⟨⟨j,u⟩,hit,rfl⟩ := from_map mem
    exact act.capsClosed j u (Ctx.mem_liveCaps.mp (perm_at per.symm (List.mem_append_left _ hit)))
  have cv := act.valsClosed _ _ single
  obtain ⟨m,_,ext,res⟩ := fill_element a.inst a.ctx.names (.data k ps)
  obtain ⟨_,ids,_⟩ := option_bind_some res
  let a' := {a with inst := adopt a.inst m}
  refine ⟨a'.inst,a.frameWorld,
    ⟨fun _ _ h => by rw [Ctx.val,add.vs]; exact h,by rw [add.names]; exact .refl _,ext.keeps⟩,add.joins,add.loop,fun _ _ _ _ h => ⟨add.old _ _ h id,rfl⟩,
    fun _ => .same,fun _ op => ⟨_,op⟩,?_⟩
  intro log _ cur agree
  have pre : Active p types s g log t a'.toActivation := ext.active cur
  obtain ⟨_,_,hd,tl,op⟩ := take_many (a := a') (s := s) (t := t) (g := g) consume pre.resources
  have out := join_layout (a := a') (s := s) (g := g) (t := t) o align ids (is_one pre single) hd
  refine ⟨pre.func,agree,add.wf act.context,?_,?_,pre.realizes,?_,insert_cap wx bind out tl op,?_,
    add.stack pre.stack⟩
  · rw [add.names]
    unfold Ctx.val
    rw [add.vs]
    exact pre.valsClosed
  · rw [add.names]
    intro j u cap
    rcases from_bind wx bind cap with rfl | prior
    · exact (Bool.and_eq_true _ _).mpr ⟨(Bool.and_eq_true _ _).mpr
        ⟨cp,(Bool.and_eq_true _ _).mpr ⟨cell,cv⟩⟩,mode⟩
    exact pre.capsClosed _ _ (old _ _ prior)
  · unfold Ctx.val
    rw [add.vs]
    exact pre.regsSat
  intro j u cap
  rcases from_bind wx bind cap with rfl | prior
  · trivial
  exact pre.linked _ _ (old _ _ prior)

end Layout

/-! Transport under changes of pool authority and atomic phase. A step
specifies which PCM factors survive, including the worlds of retained loans.
The coinductive entry relation below only needs entries in the current log. -/
section Transport

private def Backwards (before after : PoolTable) (i : Inst) :=
  ∀ r k, i.poolId r = some k → PoolLive after k → PoolLive before k

private def ApartFromOwned (pe : PoolEntry) (r : ByteRange) :=
  ∀ e ∈ pe.roOwned, ∀ k, r.lo ≤ k → k < r.hi → e.range.loc = r.loc →
    k < e.range.lo ∨ e.range.hi ≤ k

private structure Transfer (p : Prog) (h h' : ViewHeap) (b b' : PoolTable) (a a' : AtomicTable)
    (log : PackLog) (keep : WorldPerm → Prop) : Prop where
  raw : h'.raw = h.raw
  unit : keep .empty
  part : ∀ {x y w}, PCM.op x y = some w → keep w → keep x ∧ keep y
  dom : ∀ x y, PoolDominates b x y → PoolDominates b' x y
  entry : ∀ k e, listGet log k = some e → Backwards b b' e.armInst
  flat : ∀ {tid frame v i c w}, keep w → denoteFlatCap p.wordWidth i tid frame c = some w →
    FlatSat p h.raw i c → CapLinked p.wordWidth h b a i v c → CapLinked p.wordWidth h' b' a' i v c
  copy : ∀ {tid frame v i pr ty c l u q w pid pe sync r et},
    keep w → denoteFlatCap p.wordWidth i tid frame (.reclaim pr ty c l u (.read q)) = some w →
    i.poolId pr = some pid → b.find? pid = some pe → pe.mode = .ro sync →
    Span p h.raw i ty c l u r et → RangeVisible h r v → ApartFromOwned pe r →
      ∃ pe', b'.find? pid = some pe' ∧ pe'.mode = .ro sync ∧
        RangeVisible h' r v ∧ ApartFromOwned pe' r
  own : ∀ {tid frame v i pr ty c l u w pid pe sync r et inner elems},
    keep w → denoteFlatCap p.wordWidth i tid frame (.reclaim pr ty c l u (.read (.share .one))) = some w →
    i.poolId pr = some pid → b.find? pid = some pe → pe.mode = .ro sync →
    Span p h.raw i ty c l u r et →
    RoOwnedRange p h b a log (OwnedEntry p h b a log) tid frame v pe r et elems inner →
    RangeVisible h r v → WorldVisible h inner v →
      ∃ pe', b'.find? pid = some pe' ∧ pe'.mode = .ro sync ∧
        RangeVisible h' r v ∧ WorldVisible h' inner v ∧ keep inner ∧
        ∀ e ∈ elems, e ∈ pe'.roOwned
  frozen : ∀ {pid w v}, PoolLive b' pid → FrozenWorld b pid w → WorldVisible h w v →
    FrozenWorld b' pid w ∧ WorldVisible h' w v ∧ keep w
  static : ∀ {r : ByteRange} {v blk}, h.raw.getBlock r.loc = some blk → blk.isStatic = true →
    RangeVisible h r v → RangeVisible h' r v
  mode : ∀ {pid pe}, b'.find? pid = some pe → PoolLive b pid →
    ∃ old, b.find? pid = some old ∧ pe.mode = old.mode
  pool : ∀ {pid pe}, b'.find? pid = some pe → pe.alive = true → PoolLive b pid →
    ∃ old, b.find? pid = some old ∧ old.alive = true ∧ pe.mode = old.mode ∧
      pe.lastWriteView = old.lastWriteView ∧
      (∀ k, old.rwBytes.lookup k = .share .one → pe.rwBytes.lookup k = .share .one) ∧
      (∀ r ∈ old.rwSlices, r ∈ pe.rwSlices)
  covered : ∀ {pid q owner l k}, PoolLive b' pid → PoolDominates b pid q →
    b.find? q = some owner → owner.alive = true →
    ((owner.mode = .rw ∧ owner.rwBytes.lookup (.slot l k) = .share .one) ∨
      ∃ w ∈ owner.worlds, (w.lookup (.slot l k)).isReadable = true) →
    h'.maxTs l k ≤ h.maxTs l k ∧
      ∃ pe, b'.find? q = some pe ∧ pe.alive = true ∧
        ((pe.mode = .rw ∧ pe.rwBytes.lookup (.slot l k) = .share .one) ∨
          ∃ w ∈ pe.worlds, (w.lookup (.slot l k)).isReadable = true)

variable {h h' : ViewHeap} {b b' : PoolTable} {at₀ at₁ : AtomicTable}
    {keep : WorldPerm → Prop} {tid frame : Nat} {v : View} {i : Inst} {w : WorldPerm}
    {R : View → PackEntry → Prop}

private def EntryLift (p : Prog) (h : ViewHeap) (b : PoolTable) (atoms : AtomicTable)
    (log : PackLog) (R : View → PackEntry → Prop) :=
  ∀ {v k e}, listGet log k = some e → OwnedEntry p h b atoms log v e → R v e

private theorem Transfer.sat {e pd a} (tr : Transfer p h h' b b' at₀ at₁ log keep)
    (sat : ConcEntrySat p h.raw b log e pd a) : ConcEntrySat p h'.raw b' log e pd a := by
  rw [tr.raw]
  exact sat.mono_pools tr.dom

private theorem Transfer.caps {cs} (tr : Transfer p h h' b b' at₀ at₁ log keep)
    (lift : EntryLift p h b at₀ log R)
    (vis : CapListVis p h b at₀ log (OwnedEntry p h b at₀ log) tid frame v i cs w) :
    keep w → CapListVis p h' b' at₁ log R tid frame v i cs w := by
  apply CapListVis.rec
    (motive_1 := fun ex l o u x _ => keep x → ElemVisible p h' b' at₁ log R tid frame v ex l o u x)
    (motive_2 := fun ex l o ps fs x _ => keep x → FieldsVisible p h' b' at₁ log R tid frame v ex l o ps fs x)
    (motive_3 := fun ex r u x _ => keep x → ElemRangeVisible p h' b' at₁ log R tid frame v ex r u x)
    (motive_4 := fun _ r u es x _ => keep x → ∀ pe', (∀ e ∈ es, e ∈ pe'.roOwned) →
      RoOwnedRange p h' b' at₁ log R tid frame v pe' r u es x)
    (motive_5 := fun i c x _ => keep x → CapVis p h' b' at₁ log R tid frame v i c x)
    (motive_6 := fun i cs x _ => keep x → CapListVis p h' b' at₁ log R tid frame v i cs x)
    (fun read _ => .bits (tr.raw.symm ▸ read))
    (fun d ar disc arm _ fs ok => .data d ar (tr.raw.symm ▸ disc) arm (fs ok))
    (fun get sat dom exactEq disc count sb rb _ hr caps ok =>
      .pack get (tr.sat sat) dom exactEq disc count (tr.raw.symm ▸ sb) (tr.raw.symm ▸ rb)
        (caps ok) (lift get hr))
    (fun _ => .nil)
    (fun res _ _ op e fs ok => .cons res (e (tr.part op ok).1) (fs (tr.part op ok).2) op)
    (fun _ => .nil)
    (fun sz pos _ _ op e rs ok => .cons sz pos (e (tr.part op ok).1) (rs (tr.part op ok).2) op)
    (fun _ _ _ => .nil)
    (fun sz pos _ er iv _ _ op e rs ok pe sub =>
      .cons sz pos (sub _ (.head _)) er iv (e (tr.part op ok).1)
        (rs (tr.part op ok).2 pe (fun _ m => sub _ (.tail _ m))) op)
    (fun d sat cl nr ok => .flat d (tr.raw.symm ▸ sat) (tr.flat ok d sat cl) nr)
    (fun sp copy rw _ ers _ => .copy (tr.raw.symm ▸ sp) copy rw (ers tr.unit))
    (fun sp lin _ op ers ok => .own (tr.raw.symm ▸ sp) lin (ers (tr.part op ok).2) op)
    _ _ _ (fun _ => .nil)
    (fun _ _ op hd tl ok => .cons (hd (tr.part op ok).1) (tl (tr.part op ok).2) op) vis
  · intro _ _ _ _ _ _ _ _ _ _ _ _ _ den id get mode sp copy _ seen disj elems ok
    obtain ⟨_,find,ro,rv,apart⟩ := tr.copy ok den id get mode sp seen disj
    exact .reclaimCopy den id find ro (tr.raw.symm ▸ sp) copy (elems tr.unit) rv apart
  · intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ den id get mode sp lin range seen world rr ok
    obtain ⟨_,find,ro,rv,wv,good,sub⟩ := tr.own ok den id get mode sp range seen world
    exact .reclaimOwn den id find ro (tr.raw.symm ▸ sp) lin (rr good _ sub) rv wv
  · intro _ _ _ _ _ _ _ ref sat lin _ own caps ok
    have ⟨_,_,get,_⟩ := ref
    exact .packCap ref (tr.sat sat) lin (caps ok) (lift get own)

private theorem Transfer.range {r u ex} (tr : Transfer p h h' b b' at₀ at₁ log keep)
    (lift : EntryLift p h b at₀ log R)
    (vis : ElemRangeVisible p h b at₀ log (OwnedEntry p h b at₀ log) tid frame v ex r u w) :
    keep w → ElemRangeVisible p h' b' at₁ log R tid frame v ex r u w := by
  apply ElemRangeVisible.rec
    (motive_1 := fun ex l o u x _ => keep x → ElemVisible p h' b' at₁ log R tid frame v ex l o u x)
    (motive_2 := fun ex l o ps fs x _ => keep x → FieldsVisible p h' b' at₁ log R tid frame v ex l o ps fs x)
    (motive_3 := fun ex r u x _ => keep x → ElemRangeVisible p h' b' at₁ log R tid frame v ex r u x)
    (motive_4 := fun _ _ _ _ _ _ => True) (motive_5 := fun _ _ _ _ => True)
    (motive_6 := fun _ _ _ _ => True)
    (fun read _ => .bits (tr.raw.symm ▸ read))
    (fun d ar disc arm _ fs ok => .data d ar (tr.raw.symm ▸ disc) arm (fs ok))
    (fun get sat dom exactEq disc count sb rb caps hr _ ok =>
      .pack get (tr.sat sat) dom exactEq disc count (tr.raw.symm ▸ sb) (tr.raw.symm ▸ rb)
        (tr.caps lift caps ok) (lift get hr))
    (fun _ => .nil)
    (fun res _ _ op e fs ok => .cons res (e (tr.part op ok).1) (fs (tr.part op ok).2) op)
    (fun _ => .nil)
    (fun sz pos _ _ op e rs ok => .cons sz pos (e (tr.part op ok).1) (rs (tr.part op ok).2) op)
    _ _ _ _ _ _ _ _ _ _ vis
  all_goals intros; exact True.intro

private theorem Transfer.back {pid r u} (tr : Transfer p h h' b b' at₀ at₁ log keep)
    (lift : EntryLift p h b at₀ log R) (live : PoolLive b pid) (alive : PoolLive b' pid)
    (back : PoolPtrBacked p h b at₀ log pid r u v) :
    PoolPtrBackedWith p h' b' at₁ log R pid r u v := by
  obtain ⟨⟨blk,get,life,low,high,static,rw⟩,permanent,dynamic⟩ := back
  refine ⟨⟨blk,tr.raw.symm ▸ get,life,low,high,static,?_⟩,?_,?_⟩
  · intro pe find mode lt
    obtain ⟨prior,key,same⟩ := tr.mode find live
    exact rw _ key (same.symm.trans mode) lt
  · intro eq
    obtain ⟨cp,vis,seen⟩ := permanent eq
    exact ⟨cp,tr.range lift vis tr.unit,tr.static get (static eq) seen⟩
  intro pe find on
  obtain ⟨old,look,was,eq,wr,bytes,slices⟩ := tr.pool find on live
  have before := dynamic old look was
  rw [eq,wr]
  cases mode : old.mode <;> rw [mode] at before
  · obtain ⟨covered,derive,vis,seen⟩ := before
    refine ⟨fun k lo hi => bytes _ (covered k lo hi),?_,tr.range lift vis tr.unit,⟨?_⟩⟩
    · intro lt
      obtain ⟨slice,mem,path⟩ := derive lt
      exact ⟨_,slices slice mem,tr.raw.symm ▸ path⟩
    intro k lo hi
    have le := (tr.covered alive (.refl _) look was (.inl ⟨mode,covered k lo hi⟩)).1
    exact Nat.le_trans le (seen.caught k lo hi)
  obtain ⟨⟨inner,vis,empty,fr,wv⟩,covered,seen⟩ := before
  obtain ⟨frozen,world,ok⟩ := tr.frozen alive fr wv
  refine ⟨⟨_,tr.range lift vis ok,empty,frozen,world⟩,?_,⟨?_⟩⟩
  · intro k lo hi
    rcases covered k lo hi with ⟨bl,hit,st⟩ | ⟨q,owner,dom,key,up,byte⟩
    · exact .inl ⟨bl,tr.raw.symm ▸ hit,st⟩
    obtain ⟨_,key',up',byte'⟩ := (tr.covered alive dom key up byte).2
    exact .inr ⟨q,_,tr.dom _ _ dom,key',up',byte'⟩
  intro k lo hi
  rcases covered k lo hi with ⟨bl,hit,st⟩ | ⟨q,owner,dom,key,up,byte⟩
  · exact (tr.static hit st seen).caught k lo hi
  exact Nat.le_trans (tr.covered alive dom key up byte).1 (seen.caught k lo hi)

private theorem Transfer.pointer {eff ty x} (tr : Transfer p h h' b b' at₀ at₁ log keep)
    (lift : EntryLift p h b at₀ log R) (back : Backwards b b' i)
    (vis : PointerVisible p h b at₀ log i v eff ty x) :
    PointerVisibleWith p h' b' at₁ log R i v eff ty x := by
  cases ty with
  | ptr ty owner =>
    cases owner with
    | cell => trivial
    | pool =>
      cases x with
      | ptr =>
        obtain ⟨_,_,_,id,lo,hi,res,seen⟩ := vis
        exact ⟨_,_,_,id,lo,hi,res,fun live =>
          tr.back lift (back _ _ id live) live (seen (back _ _ id live))⟩
      | _ => trivial
  | closure =>
    cases x with
    | ptr =>
      obtain ⟨_,t,ps,cl,k,reps,pd,code,sig,impl,env,args,a,z,u,id,spec,res,al,seen⟩ := vis
      exact ⟨_,t,ps,cl,k,reps,pd,code,sig,impl,env,args,a,z,u,id,spec,res,tr.raw.symm ▸ al,
        fun live => tr.back lift (back _ _ id live) live (seen (back _ _ id live))⟩
    | _ => trivial
  | _ => trivial

private theorem Transfer.pack {pid k e} (tr : Transfer p h h' b b' at₀ at₁ log keep)
    (lift : EntryLift p h b at₀ log R) (get : listGet log k = some e) (live : PoolLive b' pid)
    (frozen : FrozenPack p h b at₀ log v pid e) :
    FrozenPackWith p h' b' at₁ log R v pid e := by
  obtain ⟨⟨_,_,sat,caps⟩,fr,wv,own⟩ := frozen
  obtain ⟨frozen,world,ok⟩ := tr.frozen live fr wv
  exact ⟨⟨_,_,tr.sat sat,tr.caps lift caps ok⟩,frozen,world,lift get own⟩

private theorem Transfer.owned (tr : Transfer p h h' b b' at₀ at₁ log keep) :
    EntryLift p h b at₀ log (OwnedEntry p h' b' at₁ log) := by
  let S : View → PackEntry → Prop :=
    fun v e => (∃ k, listGet log k = some e) ∧ OwnedEntry p h b at₀ log v e
  have lift : EntryLift p h b at₀ log S := fun get own => ⟨⟨_,get⟩,own⟩
  intro v k e get own
  refine ⟨S,?_,lift get own⟩
  rintro w en ⟨⟨j,hit⟩,prior⟩
  have back := tr.entry j en hit
  obtain ⟨_,_,sat,slots⟩ := prior.unfold
  refine ⟨_,_,tr.sat sat,?_⟩
  intro j ty x gt gx
  obtain ⟨ptr,tag,slot⟩ := slots j ty x gt gx
  refine ⟨tr.pointer lift back ptr,?_,?_⟩
  · intro pid ps pv owner eq
    obtain ⟨inner,n,hx,ref,arm,pay,frozen⟩ := tag _ _ _ _ eq
    have ⟨_,_,_,key,_⟩ := ref
    refine ⟨inner,n,hx,ref.toLogRef.toDomAt,arm,fun ho => lift key (pay ho),?_⟩
    intro r hr
    obtain ⟨id,look,fr⟩ := frozen r hr
    exact ⟨id,look,fun live => tr.pack lift key live (fr (back _ _ look live))⟩
  intro pid ps pv idx dep owner eq
  obtain ⟨inner,ref,val,pay,frozen⟩ := slot _ _ _ _ _ _ eq
  have ⟨_,_,_,key,_⟩ := ref
  refine ⟨inner,ref.toLogRef.toDomAt,val,fun ho => lift key (pay ho),?_⟩
  intro r hr
  obtain ⟨id,look,fr⟩ := frozen r hr
  exact ⟨id,look,fun live => tr.pack lift key live (fr (back _ _ look live))⟩

private theorem Transfer.visible {eff ty x} (tr : Transfer p h h' b b' at₀ at₁ log keep)
    (back : Backwards b b' i) (vis : ValVisible p h b at₀ log i v eff ty x) :
    ValVisible p h' b' at₁ log i v eff ty x := by
  cases ty with
  | packTag k ps pv owner =>
    cases x with
    | word =>
      obtain ⟨e,ref,arm,extra⟩ := vis
      have ⟨_,_,_,get,_⟩ := ref
      refine ⟨e,ref.toLogRef.toDomAt,arm,?_⟩
      cases owner with
      | own => exact tr.owned get extra
      | ro =>
        obtain ⟨id,key,fr⟩ := extra
        exact ⟨id,key,fun live => tr.pack tr.owned get live (fr (back _ _ key live))⟩
    | _ => cases vis
  | packSlot k ps pv j d owner =>
    obtain ⟨e,ref,val,extra⟩ := vis
    have ⟨_,_,_,get,_⟩ := ref
    refine ⟨e,ref.toLogRef.toDomAt,val,?_⟩
    cases owner with
    | own => exact tr.owned get extra
    | ro =>
      obtain ⟨id,key,fr⟩ := extra
      exact ⟨id,key,fun live => tr.pack tr.owned get live (fr (back _ _ key live))⟩
  | ptr | closure => exact tr.pointer tr.owned back vis
  | _ => trivial

private theorem cap_link {cap}
    (vis : CapVis p h b at₀ log R tid frame v i cap w) : CapLinked p.wordWidth h b at₀ i v cap := by
  cases vis with
  | flat _ _ lk _ => exact lk
  | reclaimCopy _ id get mode sp _ _ _ _ | reclaimOwn _ id get mode sp _ _ _ _ =>
    exact ⟨_,_,_,_,id,get,sp.2.1,sp.1,by rw [mode]; trivial⟩
  | _ => trivial

private theorem list_link {cs}
    (vis : CapListVis p h b at₀ log R tid frame v i cs w) :
    ∀ c ∈ cs, CapLinked p.wordWidth h b at₀ i v c := by
  intro c mem
  induction mem generalizing w with
  | head => cases vis with | cons hd _ _ => exact cap_link hd
  | tail _ _ ih => cases vis with | cons _ tl _ => exact ih tl

private theorem context_link
    (vis : CapListVis p h b at₀ log R tid frame v i (x.liveCaps.map Prod.snd) w) :
    ∀ j c, x.cap j = some c → CapLinked p.wordWidth h b at₀ i v c :=
  fun _ _ hit => list_link vis _ (in_map Prod.snd (Ctx.mem_liveCaps.mpr hit))

private theorem matches_map {α β} {xs : List α} {ys : List β} {f g : α → β → Prop}
    (sat : ListMatches f xs ys) (step : ∀ x y, y ∈ ys → f x y → g x y) :
    ListMatches g xs ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> exact sat
  | cons x xs ih =>
    cases ys with
    | nil => cases sat
    | cons y ys =>
      exact ⟨step x y (.head _) sat.1,ih sat.2 (fun u v m => step u v (.tail _ m))⟩

structure Carry (p : Prog) (h h' : ViewHeap) (b b' : PoolTable)
    (a a' : AtomicTable) (l l' : PackLog) (ok : Inst → Prop) (keep : WorldPerm → Prop) : Prop where
  val : ∀ {i cur eff ty x}, ok i → ConcValSat p h.raw b l i ty x →
    ValVisible p h b a l i cur eff ty x →
    ConcValSat p h'.raw b' l' i ty x ∧ ValVisible p h' b' a' l' i cur eff ty x
  caps : ∀ {tid frame v i cs w}, keep w →
    CapListVis p h b a l (OwnedEntry p h b a l) tid frame v i cs w →
    CapListVis p h' b' a' l' (OwnedEntry p h' b' a' l') tid frame v i cs w

private theorem Transfer.carry (tr : Transfer p h h' b b' at₀ at₁ log keep) :
    Carry p h h' b b' at₀ at₁ log log (Backwards b b') keep := by
  refine ⟨?_,fun ok vis => tr.caps tr.owned vis ok⟩
  intro i cur eff ty x back sat vis
  exact ⟨tr.raw.symm ▸ sat.mono_pools tr.dom,tr.visible back vis⟩

private theorem carry_log {log'} (le : PackLogExt log log') :
    Carry p h h b b at₀ at₀ log log' (fun _ => True) (fun _ => True) :=
  ⟨fun _ sat vis => ⟨sat.mono_log le,vis.mono_log le⟩,
    fun _ caps => caps.mono_log le (fun _ e => e.mono_log le)⟩

private def ResultAt (p : Prog) (h : ViewHeap) (l : PackLog) (b : PoolTable) (a : AtomicTable)
    (tid frame : Nat) (cur : View) (vs : List RawVal) (w : WorldPerm) (rs : RetSpec)
    (ok : Inst → Prop) :=
  ∃ i, InstExt rs.inst rs.ex i ∧ ok i ∧ ListMatches (fun t x => ConcValSat p h.raw b l i t x ∧
    ValVisible p h b a l i cur cur t x) rs.vals vs ∧
    CapListVis p h b a l (OwnedEntry p h b a l) tid frame cur i rs.resources w

variable {log' : PackLog} {ok : Inst → Prop}

private theorem Carry.result {vs rs} (carry : Carry p h h' b b' at₀ at₁ log log' ok keep)
    (safe : keep w) (sat : ResultAt p h log b at₀ tid frame v vs w rs ok) :
    RetSpec.Satisfies p h' log' b' at₁ tid frame v rs vs w := by
  obtain ⟨i,ext,key,vals,caps⟩ := sat
  have prod := carry.caps safe caps
  exact ⟨i,ext,matches_map vals (fun _ _ _ hd => carry.val key hd.1 hd.2),prod,list_link prod,fun _ _ => trivial⟩

private theorem Carry.act {fid regs eff stk a}
    (carry : Carry p h h' b b' at₀ at₁ log log' ok keep)
    (wf : ActivationWf p types h log b at₀ tid frame fid regs v eff stk a)
    (key : ok a.inst) (safe : keep a.frameWorld) :
    ActivationWf p types h' log' b' at₁ tid frame fid regs v eff stk a := by
  have caps := carry.caps safe wf.resources
  refine ⟨wf.func,wf.agreement,wf.context,wf.valsClosed,wf.capsClosed,wf.realizes,?_,caps,
    context_link caps,wf.stack⟩
  intro r ty get
  obtain ⟨z,reg,sat,vis⟩ := wf.regsSat _ _ get
  exact ⟨_,reg,carry.val key sat vis⟩

theorem Carry.saved {fs gs} {u : ThreadState}
    (carry : Carry p h h' b b' at₀ at₁ log log' ok keep)
    (wf : ListMatches (FrameWf p types env h log b at₀ t) fs gs)
    (each : ∀ f ∈ gs, ok f.inst ∧ keep f.frameWorld)
    (bytes : ∀ w, keep w → BytesVisible h w t.curView → BytesVisible h' w u.curView)
    (same : t.tid = u.tid) (cur : t.curView.le u.curView) (acq : t.acqView.le u.acqView) :
    ListMatches (FrameWf p types env h' log' b' at₁ u) fs gs := by
  apply matches_map wf
  intro f a mem fr
  obtain ⟨key,safe⟩ := each a mem
  have pre := carry.act fr.saved key safe
  refine ⟨?_,fr.control,bytes _ safe fr.readable,View.trans fr.acquired acq,fr.resumedLink,fr.verified⟩
  rw [← same]
  have caps := pre.resources.map_R cur (fun _ own => own.mono cur)
  refine ⟨pre.func,pre.agreement,pre.context,pre.valsClosed,pre.capsClosed,pre.realizes,?_,caps,
    context_link caps,pre.stack⟩
  intro r ty val
  obtain ⟨_,get,sat,vis⟩ := pre.regsSat _ _ val
  exact ⟨_,get,sat,vis.mono cur (View.join_le (View.trans cur (View.left _ _)) (View.right _ _))⟩

private theorem product_member {xs : List WorldPerm} {x}
    (mem : x ∈ xs) (prod : worldProduct xs = some w) : ∃ rest, PCM.op x rest = some w := by
  induction mem generalizing w with
  | head =>
    obtain ⟨_,_,op⟩ := option_bind_some prod
    exact ⟨_,op⟩
  | tail _ _ ih =>
    obtain ⟨_,tl,op⟩ := option_bind_some prod
    obtain ⟨_,sub⟩ := ih tl
    obtain ⟨_,_,whole⟩ := PCM.op_assoc_swap sub op
    exact ⟨_,whole⟩

structure Ready (p : Prog) (env : Env) (s : ConcState) (g : ConcGhost) (log : PackLog)
    (t : ThreadState) (a : ThreadGhost) (ok : Inst → Prop) : Prop where
  active : t.completed = none → ok a.inst ∧ HandleMatches env s g.threads a.toActivation ∧
    ∀ f ∈ a.saved, ok f.inst ∧ HandleMatches env s g.threads f.toActivation
  result : ∀ vs, t.completed = some vs → t.joined = false →
    ResultAt p s.heap log g.pools g.atoms t.tid t.frameId t.curView vs a.retWorld
      a.rootRet ok

theorem ready_of_all (old : g.ThreadAt p types env s log tid)
    (get : s.threads.find? tid = some t) (look : g.threads.find? tid = some a)
    (every : ∀ i, ok i) : Ready p env s g log t a ok := by
  unfold ConcGhost.ThreadAt at old
  rw [get,look] at old
  cases old with
  | some pair =>
    obtain ⟨_,_,wf,handles⟩ := pair
    refine ⟨fun on => ⟨every _,(handles on).1,
      fun f m => ⟨every _,(handles on).2 f m⟩⟩,?_⟩
    intro vs done live
    have body := wf.body
    unfold ThreadBodyWf at body
    rw [done] at body
    have ret := body.2.2.2
    rw [live] at ret
    obtain ⟨i,ext,vals,caps,_⟩ := ret.2
    exact ⟨i,ext,every _,vals,caps⟩

structure Frames (p : Prog) (env : Env) (s s' : ConcState) (g g' : ConcGhost)
    (log log' : PackLog) (ok : Inst → Prop) (keep : WorldPerm → Prop) : Prop where
  carry : Carry p s.heap s'.heap g.pools g'.pools g.atoms g'.atoms log log' ok keep
  max : s.heap.maxView.le s'.heap.maxView
  ids : s.nextTid ≤ s'.nextTid
  bytes : ∀ w v, keep w → BytesVisible s.heap w v → BytesVisible s'.heap w v
  child : ∀ j u bg, s.threads.find? j = some u → g.threads.find? j = some bg →
    u.joined = false → ∃ u' bg', s'.threads.find? j = some u' ∧ g'.threads.find? j = some bg' ∧
      u'.joined = false ∧ bg'.rootRet = bg.rootRet

variable {s' : ConcState} {g' : ConcGhost}

theorem Frames.handles {a} (fr : Frames p env s s' g g' log log' ok keep)
    (ready : HandleMatches env s g.threads a) :
    HandleMatches env s' g'.threads a := by
  intro k v fn σ cap
  obtain ⟨j,u,bg,sig,id,ht,hg,live,child,ret⟩ := ready k v fn σ cap
  obtain ⟨u',bg',get,look,up,result⟩ := fr.child j u bg ht hg live
  refine ⟨j,u',bg',sig,id,get,look,up,child,?_⟩
  rw [result]; exact ret

theorem Frames.thread (fr : Frames p env s s' g g' log log' ok keep)
    (get : s.threads.find? tid = some t) (look : g.threads.find? tid = some a)
    (same : s'.threads.find? tid = some t) (same' : g'.threads.find? tid = some a)
    (old : g.ThreadAt p types env s log tid) (ready : Ready p env s g log t a ok)
    (safe : keep a.threadWorld)
    (sub : ∀ w r, PCM.op w r = some a.threadWorld → keep w) :
    g'.ThreadAt p types env s' log' tid := by
  unfold ConcGhost.ThreadAt at old ⊢
  rw [get,look] at old
  rw [same,same']
  cases old with
  | some pair =>
    obtain ⟨id,bound,wf,_⟩ := pair
    refine .some ⟨id,Nat.lt_of_lt_of_le bound fr.ids,⟨⟨wf.views.release,wf.views.current,
      View.trans wf.views.acquire fr.max,fr.bytes _ _ safe wf.views.readable⟩,wf.used,?_⟩,
      fun on => ⟨fr.handles (ready.active on).2.1,
        fun f m => fr.handles ((ready.active on).2.2 f m).2⟩⟩
    have body := wf.body
    unfold ThreadBodyWf at body ⊢
    cases done : t.completed with
    | none =>
      rw [done] at body
      obtain ⟨live,act,check,ctrl,stack,ret,prod⟩ := body
      have factor : ∀ w ∈ a.frameWorld :: a.saved.map (fun f => f.frameWorld), keep w := by
        intro w mem
        obtain ⟨_,op⟩ := product_member mem prod
        exact sub _ _ op
      refine ⟨live,fr.carry.act act (ready.active done).1 (factor _ (.head _)),check,ctrl,
        fr.carry.saved stack ?_ (fun _ => fr.bytes _ _) rfl (View.refl _) (View.refl _),ret,prod⟩
      intro f m
      exact ⟨((ready.active done).2.2 f m).1,factor _ (.tail _ (in_map (fun f => f.frameWorld) m))⟩
    | some vs =>
      rw [done] at body
      obtain ⟨stack,hw,saved,res⟩ := body
      refine ⟨stack,hw,saved,?_⟩
      cases joined : t.joined <;> rw [joined] at res
      · exact ⟨res.1,fr.carry.result (res.1 ▸ safe) (ready.result vs done joined)⟩
      exact res

private theorem thread_log (le : PackLogExt log log') (old : g.ThreadAt p types env s log tid) :
    g.ThreadAt p types env s log' tid := by
  have fr : Frames p env s s g g log log' (fun _ => True) (fun _ => True) :=
    ⟨carry_log le,View.refl _,Nat.le_refl _,fun _ _ _ => id,
      fun _ _ _ get look live => ⟨_,_,get,look,live,rfl⟩⟩
  have rel := old
  unfold ConcGhost.ThreadAt at rel
  cases get : s.threads.find? tid <;> cases look : g.threads.find? tid <;> rw [get,look] at rel
  · unfold ConcGhost.ThreadAt
    rw [get,look]; exact .none
  · cases rel
  · cases rel
  exact fr.thread get look get look old (ready_of_all old get look (fun _ => True.intro))
    True.intro (fun _ _ _ => True.intro)

private theorem encoding_log {msg ty elem}
    (le : PackLogExt log log') (sat : AtomicEncoding p h log b at₀ msg ty elem) :
    AtomicEncoding p h log' b at₀ msg ty elem := by
  cases ty with
  | ptr =>
    obtain ⟨k,e,pd,a,r,eq,get,shape,id,dom,disc,rep,sb,own,live⟩ := sat
    refine ⟨k,e,pd,a,r,eq,le.lookup get,shape.mono_log le,id,dom,disc,rep,sb,own.mono_log le,?_⟩
    intro all
    obtain ⟨dec,ptr,values⟩ := live all
    exact ⟨dec,ptr,fun j v x gt gx => (values j v x gt gx).mono_log le⟩
  | _ => exact sat

private theorem heap_log (le : PackLogExt log log') (hist : ConcPackLogWf p b log')
    (old : ConcHeapSat p s log b at₀ w) : ConcHeapSat p s log' b at₀ w := by
  have loan := old.loans
  have atomic := old.atomic
  refine ⟨old.toFreshKeys,old.consistent,old.code,hist,old.heap,⟨loan.static,loan.staticCap,?_,loan.authority,
    loan.destroyed,loan.present,loan.tickets,loan.writes,loan.frozen,?_⟩,
    ⟨atomic.generation,atomic.activeGen,atomic.active,atomic.objects,atomic.latest,atomic.shape,?_⟩,
    old.atomicSlots,old.positive,old.water,old.fence,old.sc,old.sliceInitBound,old.fieldOriginsBound,old.featSound⟩
  · intro d m
    obtain ⟨_,get,vis⟩ := loan.permanent d m
    exact ⟨_,get,fun tid frame => (vis tid frame).mono_log le (fun _ e => e.mono_log le)⟩
  · intro pid pe get
    have entry := loan.entries pid pe get
    cases mode : pe.mode <;> rw [mode] at entry
    · refine ⟨entry.1,entry.2.1,entry.2.2.1,?_⟩
      intro alive r m
      have sat := entry.2.2.2 alive r m
      exact ⟨sat.view,sat.block,sat.copy,sat.covered,
        fun tid frame => (sat.initialized tid frame).mono_log le (fun _ e => e.mono_log le)⟩
    exact entry
  intro k a get msg m same
  obtain ⟨len,rel,sat⟩ := atomic.messages k a get msg m same
  exact ⟨len,rel,encoding_log le sat⟩

theorem close_model (hist : ConcHeapSat p s g.log g.pools g.atoms g.globalWorld)
    (sep : g.Separated) (aw : g.AtomicWitness s)
    (threads : ∀ tid, g.ThreadAt p types env s g.log tid) :
    ConcGhost.Valid p types s env g :=
  ⟨hist.history,sep,aw,fun _ le ok => heap_log le ok hist,fun _ le k => thread_log le (threads k)⟩

private theorem Transfer.encoding {msg ty elem} (tr : Transfer p h h' b b' at₀ at₁ log keep)
    (sat : AtomicEncoding p h log b at₀ msg ty elem)
    (back : ∀ k ps, ty = .ptr k ps → ∀ q ∈ ps, PoolLive b' q → PoolLive b q) :
    AtomicEncoding p h' log b' at₁ msg ty elem := by
  cases ty with
  | ptr =>
    obtain ⟨k,e,pd,a,r,eq,get,shape,id,dom,disc,rep,sb,own,live⟩ := sat
    refine ⟨k,e,pd,a,r,eq,get,tr.sat shape,id,dom,disc,rep,tr.raw.symm ▸ sb,tr.owned get own,?_⟩
    intro all
    obtain ⟨dec,ptr,values⟩ := live (fun q m => back _ _ rfl q m (all q m))
    exact ⟨tr.raw.symm ▸ dec,tr.raw.symm ▸ ptr,
      fun j v x gt gx => tr.visible (tr.entry k e get) (values j v x gt gx)⟩
  | _ => exact sat

private def Factor (x y : WorldPerm) := ∃ z, PCM.op x z = some y

private theorem Factor.trans {x y z} (xy : Factor x y) (yz : Factor y z) : Factor x z := by
  obtain ⟨_,first⟩ := xy
  obtain ⟨_,second⟩ := yz
  obtain ⟨_,_,op⟩ := PCM.op_assoc_right first second
  exact ⟨_,op⟩

private theorem Factor.right {x y z : WorldPerm} (op : PCM.op x y = some z) : Factor y z :=
  ⟨x,(PCM.op_comm _ _).trans op⟩

private theorem Factor.lookup {x y : WorldPerm} (part : Factor x y) {k}
    (used : x.lookup k ≠ .empty) : y.lookup k ≠ .empty := by
  obtain ⟨_,op⟩ := part
  have join := SortedFinMap.op_lookup op k
  intro zero
  rw [zero] at join
  cases eq : x.lookup k <;> rw [eq] at join
  · exact used eq
  · rw [Perm.exclusive_uninit _ _ join] at join; cases join
  · obtain ⟨_,bad⟩ := perm_op_share_left join; cases bad
  · obtain ⟨_,bad⟩ := perm_op_atomic_left join; cases bad
  cases perm_op_imm_left join


private theorem lookup_join {x y z : WorldPerm} {k} (op : PCM.op x y = some z)
    (used : z.lookup k ≠ .empty) : x.lookup k ≠ .empty ∨ y.lookup k ≠ .empty := by
  by_cases zero : x.lookup k = .empty
  · right
    intro empty
    have eq := SortedFinMap.op_lookup op k
    rw [zero,empty] at eq
    exact used (Option.some.inj eq.symm)
  exact .inl zero

private theorem full_part {x y : WorldPerm} {k} (part : Factor x y)
    (full : x.lookup k = .share .one) : y.lookup k = .share .one := by
  obtain ⟨_,op⟩ := part
  have eq := SortedFinMap.op_lookup op k
  rw [full] at eq
  rw [Perm.exclusive_share_one _ _ eq,PCM.op_unit_right] at eq
  exact Option.some.inj eq.symm

private theorem atomic_part {x y : WorldPerm} {k d obj}
    (sub : Factor x y) (slot : x.lookup k = .atomic d obj) :
    ∃ d', y.lookup k = .atomic d' obj := by
  obtain ⟨_,op⟩ := sub
  have seen := SortedFinMap.op_lookup op k
  rw [slot] at seen
  exact perm_op_atomic_left seen

private theorem atomic_origin {x y z : WorldPerm} {k d obj}
    (op : PCM.op x y = some z) (slot : z.lookup k = .atomic d obj) :
    (∃ d', x.lookup k = .atomic d' obj) ∨ ∃ d', y.lookup k = .atomic d' obj := by
  have seen := SortedFinMap.op_lookup op k
  rw [slot] at seen
  cases eq : x.lookup k <;> rw [eq] at seen
  · rw [Perm.op_empty_left] at seen; exact .inr ⟨d,Option.some.inj seen⟩
  · rw [Perm.exclusive_uninit _ _ seen] at seen; cases seen
  · obtain ⟨_,bad⟩ := perm_op_share_left seen; cases bad
  · obtain ⟨_,same⟩ := perm_op_atomic_left seen; cases same; exact .inl ⟨_,rfl⟩
  cases perm_op_imm_left seen

private theorem Factor.causal {x y : WorldPerm} (part : Factor x y) {n k}
    (h : AtomicOrDead n k (x.lookup k)) : AtomicOrDead n k (y.lookup k) := by
  cases k <;> try exact False.elim h
  · generalize eq : x.lookup _ = v at h
    cases v <;> try exact False.elim h
    obtain ⟨_,atY⟩ := atomic_part part eq
    rw [atY]; exact h
  exact part.lookup h

private theorem causal_join {x y z : WorldPerm} (op : PCM.op x y = some z) {n k}
    (h : AtomicOrDead n k (z.lookup k)) :
    AtomicOrDead n k (x.lookup k) ∨ AtomicOrDead n k (y.lookup k) := by
  cases k <;> try exact False.elim h
  · generalize eq : z.lookup _ = v at h
    cases v <;> try exact False.elim h
    rcases atomic_origin op eq with ⟨_,atX⟩ | ⟨_,atY⟩
    · left; rw [atX]; exact h
    right; rw [atY]; exact h
  exact lookup_join op h

private theorem Flow.extend {gw x y f z u : WorldPerm} (flow : Flow g b' gw x y)
    (old : PCM.op x f = some z) (new : PCM.op y f = some u) : Flow g b' gw z u := by
  have left : Factor x z := ⟨_,old⟩
  have right : Factor y u := ⟨_,new⟩
  have close {pid} (dead : ClosedPool g b' x y pid) : ClosedPool g b' z u pid :=
    ⟨full_part left dead.1,right.lookup dead.2.1,dead.2.2⟩
  refine ⟨?_,flow.exit,flow.slots,fun pid zero ne => close (flow.dead pid zero ne),
    flow.stay,?_,?_,?_,?_⟩
  · intro m
    have eq := SortedFinMap.op_lookup new (.threadHandle m)
    rw [flow.handles] at eq
    exact Option.some.inj (eq.symm.trans (SortedFinMap.op_lookup old _))
  · intro n k atom
    rcases causal_join new atom with changed | kept
    · rcases flow.origin changed with prev | ⟨l,i,eq,full⟩ | ⟨pid,pe,eq,full,hit,on⟩ |
        ⟨pid,pe,w,dead,hit,off,mem,src⟩
      · exact .inl (left.causal prev)
      · exact .inr (.inl ⟨l,i,eq,full_part left full⟩)
      · exact .inr (.inr (.inl ⟨pid,pe,eq,full_part left full,hit,on⟩))
      exact .inr (.inr (.inr ⟨pid,pe,w,left.lookup dead,hit,off,mem,src⟩))
    exact .inl ((Factor.right old).causal kept)
  · intro n pid e w k hit mem atom
    rcases flow.poolOrigin hit mem atom with prev | ⟨src,cap⟩
    · exact .inl prev
    exact .inr ⟨left.causal src,left.lookup cap⟩
  · intro n k track used
    rcases lookup_join old used with part | kept
    · rcases flow.actor track part with keep | imm | ⟨pid,pe,cap,hit,on,stock⟩ | ⟨pid,eq,dead⟩
      · exact .inl (right.lookup keep)
      · have eq := SortedFinMap.op_lookup old k
        rw [imm] at eq
        exact .inr (.inl (perm_op_imm_left eq))
      · exact .inr (.inr (.inl ⟨pid,pe,left.lookup cap,hit,on,stock⟩))
      exact .inr (.inr (.inr ⟨pid,eq,close dead⟩))
    exact .inl ((Factor.right new).lookup kept)
  intro pid pe k hit held
  rcases flow.pool hit held with keep | dead | ⟨off,cap,back⟩
  · exact .inl keep
  · exact .inr (.inl (close dead))
  exact .inr (.inr ⟨off,left.lookup cap,right.lookup back⟩)

private def schedule (t : ThreadState) (next : Expr) (rs : RegEnv) (v ac : View) (ds : RegDep ac)
    (stores : {w : View // w.le v}) :=
  {t with expr := next, regs := rs, curView := v, acqView := ac, deps := ds, storeView := stores.val, storeBound := stores.property}

private def reviseModel (g : ConcGhost) (tid : Nat) (a : ThreadGhost)
    (b : PoolTable) (atoms : AtomicTable) (tw pw gw : WorldPerm) :=
  {revise g tid a tw gw with pools := b, atoms, poolWorld := pw}

private structure FrameRest (g : ConcGhost) (tid : Nat) (a : ThreadGhost) (rest : WorldPerm) : Prop where
  frame : PCM.op a.frameWorld rest = some g.threadWorld
  stackPart : ∀ w, worldProduct (a.saved.map (fun f => f.frameWorld)) = some w → Factor w rest
  saved : ∀ f ∈ a.saved, Factor f.frameWorld rest
  others : ∀ j bg, j ≠ tid → g.threads.find? j = some bg → Factor bg.threadWorld rest
  change : ∀ x tw, PCM.op x rest = some tw →
    ∃ th, worldProduct (x :: a.saved.map (fun f => f.frameWorld)) = some th ∧
      ∀ a' : ThreadGhost, a'.threadWorld = th →
        threadProduct (SortedMap.mapWithKeyList (replaceThread tid a') g.threads.entries) = some tw

private theorem frame_rest (sep : g.Separated) (look : g.threads.find? tid = some a)
    (prod : worldProduct (a.frameWorld :: a.saved.map (fun f => f.frameWorld)) = some a.threadWorld) :
    ∃ rest, FrameRest g tid a rest := by
  obtain ⟨r,old,hole⟩ := thread_hole g.threads.sorted
    ((SortedMap.find?_eq_some_iff_mem ..).mp look) sep.threads
  obtain ⟨stack,sp,fr⟩ := option_bind_some prod
  obtain ⟨rest,pair,total⟩ := PCM.op_assoc_right fr old
  refine ⟨rest,total,fun _ e => (Option.some.inj (sp.symm.trans e)) ▸ (show Factor stack rest from ⟨_,pair⟩),?_,?_,?_⟩
  · intro f m
    exact Factor.trans (product_member (in_map (fun f : FrameGhost => f.frameWorld) m) sp) ⟨_,pair⟩
  · intro j bg ne found
    let a' := {a with threadWorld := WorldPerm.empty}
    let gs := revise g tid a' .empty .empty
    have product : worldProduct gs.Components = some r := (hole a').trans (PCM.op_unit_left _)
    have mem : (j,bg) ∈ gs.threads.entries :=
      (SortedMap.find?_eq_some_iff_mem ..).mp ((revise_ne ne).trans found)
    exact Factor.trans (product_member (in_map (fun x : Nat × ThreadGhost => x.2.threadWorld) mem)
      product) (Factor.right pair)
  intro x tw op
  obtain ⟨th,join,whole⟩ := PCM.op_assoc_left pair op
  refine ⟨th,?_,fun a' eq => (hole a').trans (eq.symm ▸ whole)⟩
  rw [worldProduct,sp]; exact join

private structure ThreadEdit (a : ThreadGhost) (y : Ctx) (i : Inst) : Prop where
  scope : ScopeStep a.ctx a.inst y i
  joins : y.joins = a.ctx.joins
  loop : y.loop = a.ctx.loop
  handles : ∀ k v fn σ, y.cap k = some (.threadHandle v fn σ) →
    a.ctx.cap k = some (.threadHandle v fn σ) ∧ i.evalNom .handle v = a.inst.evalNom .handle v

private theorem EditOk.thread (ed : EditOk a.ctx y) : ThreadEdit a y a.inst :=
  ⟨.same ed.vs ed.names,ed.joins,ed.loop,fun _ _ _ _ h => ⟨ed.old _ _ h id,rfl⟩⟩

private def Prepared (p : Prog) (env : Env) (s : ConcState) (g : ConcGhost) (b : PoolTable) :=
  ∀ tid t a, s.threads.find? tid = some t → g.threads.find? tid = some a →
    Ready p env s g g.log t a (Backwards g.pools b)

private theorem prepared (old : ConcGhost.Valid p types s env g)
    (le : ∀ k, PoolLive b k → PoolLive g.pools k) : Prepared p env s g b :=
  fun tid _ _ get look => ready_of_all (old.threads _ (packLogExt_refl _) tid)
    get look (fun _ _ k _ => le k)

private theorem make_frames {u : ThreadState}
    (tr : Transfer p s.heap s'.heap g.pools g'.pools g.atoms g'.atoms g.log keep)
    (bytes : ∀ w v, keep w → BytesVisible s.heap w v → BytesVisible s'.heap w v)
    (max : s.heap.maxView.le s'.heap.maxView) (ids : s.nextTid ≤ s'.nextTid)
    (live : u.joined = false) (prior : g.threads.find? tid = some a)
    (get : s'.threads.find? tid = some u) (look : ∃ a', g'.threads.find? tid = some a' ∧ a'.rootRet = a.rootRet)
    (other : ∀ j, j ≠ tid → s'.threads.find? j = s.threads.find? j ∧
      g'.threads.find? j = g.threads.find? j) :
    Frames p env s s' g g' g.log g.log (Backwards g.pools g'.pools) keep := by
  refine ⟨tr.carry,max,ids,bytes,?_⟩
  intro j t bg ht hg joined
  by_cases eq : j = tid
  · subst j
    rw [prior] at hg; cases hg
    obtain ⟨a',found,same⟩ := look
    exact ⟨_,_,get,found,live,same⟩
  obtain ⟨st,gt⟩ := other j eq
  exact ⟨_,_,st.trans ht,gt.trans hg,joined,rfl⟩

private theorem other_threads {rest}
    (old : ConcGhost.Valid p types s env g) (r : FrameRest g tid a rest)
    (tr : Transfer p s.heap s'.heap g.pools g'.pools g.atoms g'.atoms g.log keep)
    (safe : keep rest) (ready : Prepared p env s g g'.pools)
    (fr : Frames p env s s' g g' g.log g.log (Backwards g.pools g'.pools) keep)
    (other : ∀ j, j ≠ tid → s'.threads.find? j = s.threads.find? j ∧
      g'.threads.find? j = g.threads.find? j)
    (here : g'.ThreadAt p types env s' g.log tid) :
    ∀ j, g'.ThreadAt p types env s' g.log j := by
  intro j
  by_cases eq : j = tid
  · subst j; exact here
  obtain ⟨st,gt⟩ := other j eq
  have prior := old.threads _ (packLogExt_refl _) j
  have rel := prior
  unfold ConcGhost.ThreadAt at rel
  cases ht : s.threads.find? j <;> cases hg : g.threads.find? j <;> rw [ht,hg] at rel
  · unfold ConcGhost.ThreadAt
    rw [st,gt,ht,hg]; exact .none
  · cases rel
  · cases rel
  obtain ⟨_,part⟩ := r.others _ _ eq hg
  have kept := (tr.part part safe).1
  exact fr.thread ht hg (st.trans ht) (gt.trans hg) prior (ready _ _ _ ht hg) kept
    (fun _ _ op => (tr.part op kept).1)

private theorem commit_run {c : SchedChoice} {mmio ext limit op ft rs ev}
    {ac cur : View} {ds : RegDep ac} {stores : {w : View // w.le cur}} {fw th tw pw gw rest}
    (choice : AdmissibleChoice p s c)
    (get : s.threads.find? c.tid = some t) (expr : t.expr = .step (.ghost op) next)
    (old : ConcGhost.Valid p types s env g)
    (look : g.threads.find? c.tid = some a) (ty : types.get t.funcId = some ft)
    (edge : Verify.ghost env a.ctx op = some y)
    (flow : Flow g b' gw a.frameWorld fw) (raw : h'.raw = s.heap.raw)
    (action : GhostAction s.heap t a ev h'.msgs)
    (runOp : Conc.ghost p.wordWidth ft s {t with expr := next} op =
      some ({s with heap := h'},schedule t next rs cur ac ds stores,ev))
    (r : FrameRest g c.tid a rest)
    (tr : Transfer p s.heap h' g.pools b' g.atoms at₁ g.log keep)
    (safe : keep rest) (ready : Prepared p env s g b')
    (bytes : ∀ w v, keep w → BytesVisible s.heap w v → BytesVisible h' w v)
    (max : s.heap.maxView.le h'.maxView)
    (current : t.curView.le cur) (acquire : t.acqView.le ac)
    (edit : ThreadEdit a y i)
    (active : ActivationWf p types h' g.log b' at₁ t.tid t.frameId t.funcId rs cur
      (fun r => cur.join (ds.get r)) t.hwStack {a.toActivation with ctx := y,inst := i,frameWorld := fw})
    (views : ViewWf h' (schedule t next rs cur ac ds stores) th)
    (prod : worldProduct (fw :: a.saved.map (fun f => f.frameWorld)) = some th)
    (heap : ConcHeapSat p {s with heap := h'} g.log b' at₁ gw)
    (sep : (reviseModel g c.tid {a with ctx := y,inst := i,frameWorld := fw,threadWorld := th}
      b' at₁ tw pw gw).Separated)
    (aw : (reviseModel g c.tid {a with ctx := y,inst := i,frameWorld := fw,threadWorld := th}
      b' at₁ tw pw gw).AtomicWitness (put {s with heap := h'} c.tid (schedule t next rs cur ac ds stores))) :
    let u := schedule t next rs cur ac ds stores
    let a' := {a with ctx := y, inst := i, frameWorld := fw, threadWorld := th}
    let s' := put {s with heap := h'} c.tid u
    let g' := reviseModel g c.tid a' b' at₁ tw pw gw
    stepConc p types mmio ext limit s c = .ok s' ⟨c.tid,ev⟩ ∧
      GhostStep p types s env g c s' g' ⟨c.tid,ev⟩ := by
  let u := schedule t next rs cur ac ds stores
  let a' := {a with ctx := y, inst := i, frameWorld := fw, threadWorld := th}
  let s' := put {s with heap := h'} c.tid u
  let g' := reviseModel g c.tid a' b' at₁ tw pw gw
  have trans : Conc.transition p ft mmio ext limit s t c = some ({s with heap := h'},u,ev) := by
    rw [Conc.transition,expr]
    exact runOp
  obtain ⟨id,done,live⟩ := selected choice get
  have other : ∀ j, j ≠ c.tid → s'.threads.find? j = s.threads.find? j ∧
      g'.threads.find? j = g.threads.find? j :=
    fun _ ne => ⟨SortedMap.find?_insert_ne _ _ ne,revise_ne (tw := tw) (gw := gw) ne⟩
  have hu : s'.threads.find? c.tid = some u := SortedMap.find?_insert_same ..
  have ha : g'.threads.find? c.tid = some a' := revise_same (tw := tw) (gw := gw) look
  have actorFlow : Flow g b' gw a.threadWorld th := by
    have body := (thread_at old (packLogExt_refl _) get look).2.2.1.body
    unfold ThreadBodyWf at body
    rw [done] at body
    obtain ⟨_,_,_,_,_,_,prior⟩ := body
    obtain ⟨_,saved,op⟩ := option_bind_some prior
    rw [worldProduct,saved] at prod
    exact flow.extend op prod
  refine ⟨run choice get ty trans,
    flow_step ?_ choice.1 look ha get hu done other actorFlow raw rfl rfl action⟩
  have fr := make_frames (env := env) (u := u) (g' := g') (s' := s') tr bytes max (Nat.le_refl _)
    live look hu ⟨_,ha,rfl⟩ other
  refine close_model (g := g') (s := s') ?_ sep aw
    (other_threads (g := g) (g' := g') (s := s) (s' := s') old r tr safe ready fr other ?_)
  · exact ⟨heap.toFreshKeys.insert get rfl,heap.consistent,heap.code,heap.history,heap.heap,heap.loans,heap.atomic,heap.atomicSlots,
      heap.positive,heap.water,heap.fence,heap.sc,heap.sliceInitBound,heap.fieldOriginsBound,heap.featSound⟩
  obtain ⟨_,lt,thread,_⟩ := thread_at old (packLogExt_refl _) get look
  have body := thread.body
  unfold ThreadBodyWf at body
  rw [done] at body
  obtain ⟨_,prior,⟨ft₀,find,trace,z,verify⟩,ctrl,stack,ret,_⟩ := body
  rw [expr] at trace verify
  obtain ⟨_,edge',_,tail⟩ := trace.step_inv
  change Verify.step env a.ctx (.ghost op) = some y at edge
  rw [edge] at edge'
  cases edge'
  rw [verifyExpr,edge] at verify
  have keys := (ready _ _ _ get look).active done
  unfold ConcGhost.ThreadAt
  rw [hu,ha]
  refine .some ⟨id,lt,⟨views,thread.used,?_⟩,fun _ =>
    ⟨fr.handles (keys.2.1.rebind prior.capsClosed edit.scope.keeps
      (fun _ _ _ _ h => (edit.handles _ _ _ _ h).1)),fun f m => fr.handles (keys.2.2 f m).2⟩⟩
  have idle : u.completed = none := done
  unfold ThreadBodyWf
  rw [idle]
  refine ⟨live,active,⟨ft₀,find,tail,z,verify⟩,?_,fr.carry.saved stack ?_ ?_ rfl
    current acquire,ret.mono (ctrl ft₀ find) edit.scope prior.realizes,prod⟩
  · exact fun ft h => (ctrl ft h).advance edit.scope edit.joins edit.loop active.realizes
  · intro f m
    obtain ⟨_,part⟩ := r.saved f m
    exact ⟨(keys.2.2 f m).1,(tr.part part safe).1⟩
  exact fun _ kept seen => (bytes _ _ kept seen).mono heap.consistent current

private theorem commit {c : SchedChoice} {mmio ext limit op ft rs ev}
    {ac cur : View} {ds : RegDep ac} {stores : {w : View // w.le cur}} {fw th tw pw gw rest}
    (choice : AdmissibleChoice p s c)
    (get : s.threads.find? c.tid = some t) (expr : t.expr = .step (.ghost op) next)
    (old : ConcGhost.Valid p types s env g)
    (look : g.threads.find? c.tid = some a) (ty : types.get t.funcId = some ft)
    (edge : Verify.ghost env a.ctx op = some y)
    (flow : Flow g b' gw a.frameWorld fw) (raw : h'.raw = s.heap.raw)
    (action : GhostAction s.heap t a ev h'.msgs)
    (runOp : Conc.ghost p.wordWidth ft s {t with expr := next} op =
      some ({s with heap := h'},schedule t next rs cur ac ds stores,ev))
    (r : FrameRest g c.tid a rest)
    (tr : Transfer p s.heap h' g.pools b' g.atoms at₁ g.log keep)
    (safe : keep rest) (ready : Prepared p env s g b')
    (bytes : ∀ w v, keep w → BytesVisible s.heap w v → BytesVisible h' w v)
    (max : s.heap.maxView.le h'.maxView)
    (current : t.curView.le cur) (acquire : t.acqView.le ac)
    (edit : ThreadEdit a y i)
    (active : ActivationWf p types h' g.log b' at₁ t.tid t.frameId t.funcId rs cur
      (fun r => cur.join (ds.get r)) t.hwStack {a.toActivation with ctx := y,inst := i,frameWorld := fw})
    (views : ViewWf h' (schedule t next rs cur ac ds stores) th)
    (prod : worldProduct (fw :: a.saved.map (fun f => f.frameWorld)) = some th)
    (heap : ConcHeapSat p {s with heap := h'} g.log b' at₁ gw)
    (sep : (reviseModel g c.tid {a with ctx := y,inst := i,frameWorld := fw,threadWorld := th}
      b' at₁ tw pw gw).Separated)
    (aw : (reviseModel g c.tid {a with ctx := y,inst := i,frameWorld := fw,threadWorld := th}
      b' at₁ tw pw gw).AtomicWitness (put {s with heap := h'} c.tid (schedule t next rs cur ac ds stores))) :
    ∃ s' ev g', stepConc p types mmio ext limit s c = .ok s' ev ∧
      GhostStep p types s env g c s' g' ev := by
  obtain ⟨run,gs⟩ := commit_run (mmio := mmio) (ext := ext) (limit := limit)
    choice get expr old look ty edge flow raw action runOp r tr safe ready bytes max current acquire
    edit active views prod heap sep aw
  exact ⟨_,_,_,run,gs⟩

end Transport

section Authority
variable {b b' : PoolTable} {w wt pw gw : WorldPerm} {pid : Nat} {pe : PoolEntry}
    {h : ViewHeap} {atoms : AtomicTable}

private theorem pool_factor (total : b.totalWorld = some pw) (get : b.find? pid = some pe) :
    ∃ x, worldProduct pe.worlds = some x ∧ Factor x pw := by
  have mem := (SortedMap.find?_eq_some_iff_mem ..).mp get
  unfold PoolTable.totalWorld at total
  generalize b.entries = xs at mem total
  induction mem generalizing pw with
  | head =>
    rw [List.flatMap_cons] at total
    obtain ⟨_,_,hd,_,op⟩ := (product_append _ _).mp total
    exact ⟨_,hd,_,op⟩
  | tail _ _ ih =>
    rw [List.flatMap_cons] at total
    obtain ⟨_,_,_,tl,op⟩ := (product_append _ _).mp total
    obtain ⟨_,prod,sub⟩ := ih tl
    exact ⟨_,prod,sub.trans (Factor.right op)⟩

private theorem loan_factor {sync e} (total : b.totalWorld = some pw)
    (get : b.find? pid = some pe) (mode : pe.mode = .ro sync) (mem : e ∈ pe.roOwned) :
    Factor e.world pw := by
  obtain ⟨_,prod,part⟩ := pool_factor total get
  rw [PoolEntry.worlds,mode] at prod
  exact Factor.trans (product_member (.tail _ (in_map RoOwnedElem.world mem)) prod) part

private theorem owned_factor {sync r u es inner R tid frame v}
    (total : b.totalWorld = some pw) (get : b.find? pid = some pe) (mode : pe.mode = .ro sync)
    (range : RoOwnedRange p h b atoms log R tid frame v pe r u es inner)
    (table : PoolTableWf p h log b atoms gw) : Factor inner pw := by
  have entries := table.entries pid pe get
  rw [mode] at entries
  obtain ⟨_,prod,part⟩ := pool_factor total get
  rw [PoolEntry.worlds,mode,worldProduct] at prod
  obtain ⟨_,sub,op⟩ := option_bind_some prod
  have nd : es.Pairwise (fun a b => a ≠ b) := by
    have nonempty : ∀ e ∈ es, e.range.lo < e.range.hi :=
      fun e m => (entries.2.2.2.1 e (range.bounds e m).1).1
    have pair := range.pairwise
    clear range
    induction es with
    | nil => exact .nil
    | cons x xs ih =>
      cases pair with
      | cons hd tl =>
        refine .cons (fun e mem eq => ?_) (ih (fun _ m => nonempty _ (.tail _ m)) tl)
        subst e
        rcases hd x mem with le | le <;> exact Nat.not_lt_of_ge le (nonempty _ (.head _))
  obtain ⟨_,_,prod',whole⟩ := ConcStateWf.worldProduct_subset_exists RoOwnedElem.world nd
    (fun _ m => (range.bounds _ m).1) sub
  cases Option.some.inj (range.worldProduct.symm.trans prod')
  exact Factor.trans ⟨_,whole⟩ ((Factor.right op).trans part)

private def Authorised (b : PoolTable) (w : WorldPerm) :=
  ∀ pid, w.lookup (.poolCap pid) ≠ .empty → PoolLive b pid

private theorem Authorised.part {x y} (ok : Authorised b y) (sub : Factor x y) :
    Authorised b x := fun k ne => ok k (sub.lookup ne)

/-- Creation and destruction leave existing byte loans intact. -/
private structure Authority (b b' : PoolTable) : Prop where
  static : b.find? 0 = none
  static' : b'.find? 0 = none
  old : ∀ k e, b.find? k = some e → ∃ live, b'.find? k = some {e with alive := live} ∧
    (live = true → e.alive = true)
  entries : ∀ k e, b'.find? k = some e →
    (∃ old, b.find? k = some old ∧ e = {old with alive := e.alive}) ∨
    (b.find? k = none ∧ e = {mode := e.mode})

private theorem Authority.dom (change : Authority b b') :
    ∀ x y, PoolDominates b x y → PoolDominates b' x y := by
  intro x y dom
  induction dom with
  | refl => exact .refl _
  | static mode =>
    apply PoolDominates.static (sync := _)
    rcases mode with st | ⟨_,get,m⟩
    · exact .inl st
    obtain ⟨_,hit,_⟩ := change.old _ _ get
    exact .inr ⟨_,hit,m⟩
  | frozen get mode mem =>
    obtain ⟨_,hit,_⟩ := change.old _ _ get
    exact .frozen hit mode mem
  | trans _ _ left right => exact left.trans right

private theorem Authority.retain (change : Authority b b') (get : b.find? pid = some pe)
    (live : PoolLive b' pid) : b'.find? pid = some pe := by
  obtain ⟨up,found,prior⟩ := change.old _ _ get
  rcases live with eq | ⟨_,hit,on⟩
  · rw [eq,change.static] at get; cases get
  cases Option.some.inj (found.symm.trans hit)
  change up = true at on
  rw [show up = pe.alive from on.trans (prior on).symm] at found
  exact found

private theorem Authority.follow (change : Authority b b') (tab : PoolTableWf p h log b atoms gw)
    (total : b.totalWorld = some pw) (auth : Authorised b' pw)
    {x y} (dom : PoolDominates b x y) (live : PoolLive b' x) : PoolLive b' y := by
  induction dom with
  | refl => exact live
  | static => exact .inl rfl
  | trans _ _ ih jh => exact jh (ih live)
  | @frozen k inner old sync get mode mem =>
    have alive : old.alive = true := by
      rcases live with eq | ⟨_,hit,on⟩
      · rw [eq,change.static] at get; cases get
      cases Option.some.inj ((change.retain get (.inr ⟨_,hit,on⟩)).symm.trans hit)
      exact on
    have entries := tab.entries k old get
    rw [mode] at entries
    obtain ⟨e,m,read⟩ := entries.2.2.2.2 alive inner mem
    exact auth inner ((loan_factor total get mode m).lookup (by
      intro eq; rw [eq] at read; cases read))

private theorem Authority.prior (change : Authority b b') (get : b'.find? pid = some pe)
    (live : PoolLive b pid) : ∃ old, b.find? pid = some old ∧ old.alive = true ∧
      pe = {old with alive := pe.alive} := by
  rcases live with eq | ⟨old,hit,on⟩
  · rw [eq,change.static'] at get; cases get
  obtain ⟨_,found,_⟩ := change.old _ _ hit
  cases Option.some.inj (found.symm.trans get)
  exact ⟨_,hit,on,rfl⟩

private theorem Authority.flat {tid frame v i cap}
    (change : Authority b b') (safe : Authorised b' w)
    (den : denoteFlatCap p.wordWidth i tid frame cap = some w)
    (lk : CapLinked p.wordWidth h b atoms i v cap) : CapLinked p.wordWidth h b' atoms i v cap := by
  cases cap with
  | poolCap pr rp mode =>
    obtain ⟨pid,id,_,atMode,wr⟩ := lk
    rw [denoteFlatCap,id,Option.bind_eq_bind,Option.bind_some] at den
    obtain ⟨q,read,out⟩ := option_bind_some den
    cases out
    have live := safe pid (by
      rw [WorldPerm.poolCapPerm,SortedFinMap.lookup_singleton_eq]
      cases rp with
      | imm => cases read; intro h; cases h
      | share =>
        obtain ⟨_,_,eq⟩ := unmap read
        cases eq; intro h; cases h)
    refine ⟨pid,id,live,?_,?_⟩
    · rcases atMode with st | ⟨_,get,m⟩
      · exact .inl st
      exact .inr ⟨_,change.retain get live,m⟩
    intro rw pe found
    rcases atMode with st | ⟨_,get,_⟩
    · cases st.2.symm.trans rw
    cases Option.some.inj ((change.retain get live).symm.trans found)
    exact wr rw _ get
  | poolDead =>
    obtain ⟨pid,pe,id,get,dead,wr⟩ := lk
    obtain ⟨alive,found,prior⟩ := change.old _ _ get
    have eq : alive = false := by cases alive with
      | false => rfl
      | true => cases dead.symm.trans (prior rfl)
    exact ⟨_,_,id,found,eq,wr⟩
  | reclaim =>
    obtain ⟨_,_,_,_,id,get,res,br,body⟩ := lk
    obtain ⟨_,found,_⟩ := change.old _ _ get
    exact ⟨_,_,_,_,id,found,res,br,body⟩
  | _ => exact lk

private theorem Authority.transfer (change : Authority b b') (tab : PoolTableWf p h log b atoms gw)
    (total : b.totalWorld = some pw) (auth : Authorised b' pw)
    (entry : ∀ k e, listGet log k = some e → Backwards b b' e.armInst) :
    Transfer p h h b b' atoms atoms log (Authorised b') := by
  refine ⟨rfl,fun _ ne => False.elim (ne rfl),
    fun op ok => ⟨ok.part ⟨_,op⟩,ok.part (Factor.right op)⟩,change.dom,entry,
    fun safe den _ lk => change.flat safe den lk,?_,?_,?_,
    fun _ _ seen => seen,?_,?_,?_⟩
  · intro tid frame v i pr ty c l u q w pid pe sync r et _ _ _ get mode _ rv disj
    obtain ⟨_,hit,_⟩ := change.old _ _ get
    exact ⟨_,hit,mode,rv,disj⟩
  · intro tid frame v i pr ty c l u w pid pe sync r et inner elems _ _ _ get mode _ rr rv wv
    obtain ⟨_,hit,_⟩ := change.old _ _ get
    exact ⟨_,hit,mode,rv,wv,auth.part (owned_factor total get mode rr tab),
      fun e m => (rr.bounds e m).1⟩
  · intro _ _ _ live fr seen
    obtain ⟨q,pe,sync,all,rest,dom,get,up,mode,prod,op⟩ := fr
    have hit := change.retain get (change.follow tab total auth dom live)
    obtain ⟨_,eq,sub⟩ := pool_factor total get
    cases Option.some.inj (prod.symm.trans eq)
    exact ⟨⟨q,pe,sync,all,rest,change.dom _ _ dom,hit,up,mode,prod,op⟩,
      seen,auth.part (Factor.trans ⟨_,op⟩ sub)⟩
  · intro _ _ find live
    obtain ⟨_,get,_,eq⟩ := change.prior find live
    exact ⟨_,get,by rw [eq]⟩
  · intro _ _ get up live
    obtain ⟨_,hit,on,_⟩ := change.prior get live
    cases Option.some.inj ((change.retain hit (.inr ⟨_,get,up⟩)).symm.trans get)
    exact ⟨_,hit,on,rfl,rfl,fun _ => id,fun _ => id⟩
  intro _ _ _ _ _ live dom get up byte
  exact ⟨Nat.le_refl _,_,change.retain get (change.follow tab total auth dom live),up,byte⟩

private theorem authority_heap {gw'} (change : Authority b b')
    (tr : Transfer p s.heap s.heap b b' atoms atoms log (Authorised b'))
    (old : ConcHeapSat p s log b atoms gw)
    (auth : Authorised b' gw')
    (dead : ∀ k, gw'.lookup (.poolDead k) ≠ .empty →
      ∃ pe, b'.find? k = some pe ∧ pe.alive = false)
    (static : gw'.lookup (.poolCap 0) = gw.lookup (.poolCap 0))
    (other : ∀ k, (∀ pid, k ≠ .poolCap pid) → (∀ pid, k ≠ .poolDead pid) →
      gw'.lookup k = gw.lookup k)
    (back : ∀ k a, atoms.find? k = some a → ∀ id ps, a.ty = .ptr id ps →
      ∀ q ∈ ps, PoolLive b' q → PoolLive b q) :
    ConcHeapSat p s log b' atoms gw' := by
  have slot := fun l i => other (.slot l i) (fun _ h => nomatch h) (fun _ h => nomatch h)
  have ticket := fun pid l i => other (.reclaim pid l i) (fun _ h => nomatch h) (fun _ h => nomatch h)
  have loan := old.loans
  have atomic := old.atomic
  have keys : FreshKeys s.nextTid s.threads gw' := by
    apply old.toFreshKeys.change
    intro k hk
    apply other <;> intros <;> intro eq <;> subst k <;> cases hk
  refine ⟨keys,old.consistent,old.code,old.history.mono_pools tr.dom,
    ⟨old.heap.geometry,old.heap.statics,?_,?_,?_,?_,fun v => by
      rw [other (.feat v) (fun _ h => nomatch h) (fun _ h => nomatch h)]; exact old.heap.featImm v⟩,
    ⟨change.static',?_,?_,auth,dead,?_,?_,?_,?_,?_⟩,
    ⟨atomic.generation,atomic.activeGen,atomic.active,atomic.objects,atomic.latest,atomic.shape,?_⟩,
    ?_,old.positive,old.water,old.fence,old.sc,old.sliceInitBound,old.fieldOriginsBound,
    fun v => by
      rw [other (.feat v) (fun _ h => nomatch h) (fun _ h => nomatch h)]
      exact old.featSound v⟩
  · intro l i; rw [slot]; exact old.heap.slots l i
  · intro l; rw [other (.baseOwn l) (fun _ h => nomatch h) (fun _ h => nomatch h)]
    exact old.heap.bases l
  · intro l; rw [other (.stackFrame l) (fun _ h => nomatch h) (fun _ h => nomatch h)]
    exact old.heap.stacks l
  · intro pid l i; rw [ticket]; exact old.heap.tickets pid l i
  · rw [static]; exact loan.staticCap
  · intro d m
    obtain ⟨_,get,vis⟩ := loan.permanent d m
    exact ⟨_,get,fun tid frame => tr.range tr.owned (vis tid frame) tr.unit⟩
  · intro pid l i ne
    rw [ticket] at ne
    obtain ⟨_,get⟩ := loan.present pid l i ne
    obtain ⟨_,hit,_⟩ := change.old _ _ get
    exact ⟨_,hit⟩
  · intro pid pe find
    rcases change.entries _ _ find with ⟨prior,get,eq⟩ | ⟨absent,eq⟩
    · have tickets := loan.tickets _ _ get
      rw [eq,PoolEntry.Tickets]
      dsimp only
      unfold PoolEntry.Tickets at tickets
      cases mode : prior.mode <;> rw [mode] at tickets
      all_goals exact ⟨tickets.1,fun l i => (ticket pid l i).trans (tickets.2 l i)⟩
    have zero : ∀ l i, gw'.lookup (.reclaim pid l i) = .empty := by
      intro l i
      rw [ticket]
      by_cases eq : gw.lookup (.reclaim pid l i) = .empty
      · exact eq
      obtain ⟨_,hit⟩ := loan.present _ _ _ eq
      rw [absent] at hit; cases hit
    rw [eq]
    cases pe.mode <;> exact ⟨fun _ ne => False.elim (ne rfl),zero⟩
  · intro pid pe find mode
    rcases change.entries _ _ find with ⟨prior,get,eq⟩ | ⟨_,eq⟩
    · obtain ⟨_,found,on⟩ := change.old _ _ get
      cases Option.some.inj (found.symm.trans find)
      have writes := loan.writes _ _ get mode
      exact ⟨writes.1,fun live => writes.2 (on live)⟩
    rw [eq]
    exact ⟨fun _ => Nat.zero_le _,fun _ _ m => nomatch m⟩
  · intro pid pe sync find mode
    rcases change.entries _ _ find with ⟨prior,get,eq⟩ | ⟨_,eq⟩
    · rw [eq] at mode ⊢
      exact loan.frozen pid prior sync get mode
    rw [eq]; exact fun _ m => nomatch m
  · intro pid pe find
    rcases change.entries _ _ find with ⟨prior,get,_⟩ | ⟨_,eq⟩
    · obtain ⟨_,found,on⟩ := change.old _ _ get
      cases Option.some.inj (found.symm.trans find)
      have entries := loan.entries _ _ get
      dsimp only
      cases mode : prior.mode <;> rw [mode] at entries
      · refine ⟨entries.1,entries.2.1,entries.2.2.1,?_⟩
        intro live r m
        have sat := entries.2.2.2 (on live) r m
        exact ⟨sat.view,sat.block,sat.copy,sat.covered,
          fun j f => tr.range tr.owned (sat.initialized j f) tr.unit⟩
      exact ⟨entries.1,entries.2.1,entries.2.2.1,entries.2.2.2.1,fun live => entries.2.2.2.2 (on live)⟩
    rw [eq]
    cases pe.mode with
    | rw => exact ⟨rfl,rfl,.nil,fun _ _ m => nomatch m⟩
    | ro => exact ⟨rfl,rfl,.nil,(fun _ m => nomatch m),fun _ _ m => nomatch m⟩
  · intro k a get msg mem same
    obtain ⟨len,rel,sat⟩ := atomic.messages k a get msg mem same
    exact ⟨len,rel,tr.encoding sat (back k a get)⟩
  intro l i ph get
  rw [slot]
  exact old.atomicSlots _ _ _ get

private def SameSlots (x y : WorldPerm) :=
  ∀ l i, y.lookup (.slot l i) = x.lookup (.slot l i)

private theorem SameSlots.frame {x y u v r : WorldPerm} (same : SameSlots x y)
    (left : PCM.op x r = some u) (right : PCM.op y r = some v) : SameSlots u v := by
  intro l i
  have eq := SortedFinMap.op_lookup right (.slot l i)
  rw [same] at eq
  exact Option.some.inj (eq.symm.trans (SortedFinMap.op_lookup left _))

private theorem authority_step {c : SchedChoice} {mmio ext limit op i fw tw rest}
    (choice : AdmissibleChoice p s c)
    (get : s.threads.find? c.tid = some t) (expr : t.expr = .step (.ghost op) next)
    (old : ConcGhost.Valid p types s env g)
    (look : g.threads.find? c.tid = some a)
    (edge : Verify.ghost env a.ctx op = some y)
    (runOp : ∀ ft, Conc.ghost p.wordWidth ft s {t with expr := next} op = some (s,{t with expr := next},.ghost))
    (r : FrameRest g c.tid a rest)
    (change : Authority g.pools b') (total : b'.totalWorld = some g.poolWorld)
    (ready : Prepared p env s g b')
    (entry : ∀ k e, listGet g.log k = some e → Backwards g.pools b' e.armInst)
    (back : ∀ k a, g.atoms.find? k = some a → ∀ id ps, a.ty = .ptr id ps →
      ∀ q ∈ ps, PoolLive b' q → PoolLive g.pools q)
    (opT : PCM.op fw rest = some tw) (opG : PCM.op tw g.poolWorld = some gw)
    (flow : Flow g b' gw a.frameWorld fw)
    (same : SameSlots a.frameWorld fw) (auth : Authorised b' gw)
    (dead : ∀ k, gw.lookup (.poolDead k) ≠ .empty →
      ∃ pe, b'.find? k = some pe ∧ pe.alive = false)
    (static : gw.lookup (.poolCap 0) = g.globalWorld.lookup (.poolCap 0))
    (other : ∀ k, (∀ pid, k ≠ .poolCap pid) → (∀ pid, k ≠ .poolDead pid) →
      gw.lookup k = g.globalWorld.lookup k)
    (edit : ThreadEdit a y i)
    (active : Transfer p s.heap s.heap g.pools b' g.atoms g.atoms g.log (Authorised b') →
      Backwards g.pools b' a.inst → Authorised b' fw →
      (∃ ft, types.get t.funcId = some ft ∧ ft.Agrees y) →
      ActivationWf p types s.heap g.log b' g.atoms t.tid t.frameId t.funcId t.regs
        t.curView t.effView t.hwStack {a.toActivation with ctx := y,inst := i,frameWorld := fw}) :
    ∃ s' ev g', stepConc p types mmio ext limit s c = .ok s' ev ∧
      GhostStep p types s env g c s' g' ev := by
  obtain ⟨_,done,_⟩ := selected choice get
  have twf := (thread_at old (packLogExt_refl g.log) get look).2.2.1
  have body := twf.body
  unfold ThreadBodyWf at body
  rw [done] at body
  obtain ⟨_,_,⟨ft,find,trace,_⟩,_,_,_,prior⟩ := body
  rw [expr] at trace
  obtain ⟨_,edge',agree,_⟩ := trace.step_inv
  cases Option.some.inj (edge'.symm.trans edge)
  have before := old.heap _ (packLogExt_refl _) old.history
  have tr := change.transfer before.loans old.separated.pools (auth.part (Factor.right opG)) entry
  have heap := authority_heap change tr before auth dead static other back
  have safe := auth.part ⟨_,opG⟩
  obtain ⟨th,prod,changeTh⟩ := r.change fw tw opT
  have slots : SameSlots a.threadWorld th := by
    obtain ⟨_,saved,fr⟩ := option_bind_some prior
    rw [worldProduct,saved] at prod
    exact same.frame fr prod
  have views := twf.views
  let a' := {a with ctx := y,inst := i,frameWorld := fw,threadWorld := th}
  let u := schedule t next t.regs t.curView t.acqView t.deps ⟨t.storeView,t.storeBound⟩
  refine commit (stores := ⟨t.storeView,t.storeBound⟩) (h' := s.heap) (rs := t.regs) (cur := t.curView) (ac := t.acqView)
    (ds := t.deps) (ev := .ghost) (tw := tw) (pw := g.poolWorld) (gw := gw)
    choice get expr old look find edge flow rfl .ghost (runOp ft) r tr (safe.part (Factor.right opT))
    ready (fun _ _ _ => id) (View.refl _) (View.refl _) (View.refl _) edit
    (active tr ((ready _ _ _ get look).active done).1 (safe.part ⟨_,opT⟩) ⟨_,find,agree⟩)
    ⟨views.release,views.current,views.acquire,?_⟩ prod heap ⟨changeTh a' rfl,total,opG⟩ ?_
  · intro l k seen
    rw [slots] at seen
    exact views.readable l k seen
  intro k obj msg found mem sameObj
  rcases old.atomicWitness _ _ _ found mem sameObj with ⟨j,v,bg,d,hv,hg,slot,ts,rel⟩ |
      ⟨pid,pe,e,d,key,member,slot,ts,rel⟩
  · left
    by_cases eq : j = c.tid
    · subst j
      rw [get] at hv; cases hv
      rw [look] at hg; cases hg
      exact ⟨_,u,a',d,SortedMap.find?_insert_same ..,revise_same (tw := tw) (gw := gw) look,
        (slots _ _).trans slot,ts,rel⟩
    exact ⟨j,v,bg,d,(SortedMap.find?_insert_ne _ _ eq).trans hv,
      (revise_ne (tw := tw) (gw := gw) eq).trans hg,slot,ts,rel⟩
  obtain ⟨_,hit,_⟩ := change.old _ _ key
  exact .inr ⟨_,_,e,d,hit,member,slot,ts,rel⟩

private theorem add_key {x : WorldPerm} {k : Key} {v : Perm} (free : x.lookup k = .empty) :
    ∃ y, PCM.op (SortedFinMap.singleton k v) x = some y := by
  cases eq : PCM.op (SortedFinMap.singleton k v) x with
  | some => exact ⟨_,rfl⟩
  | none =>
    obtain ⟨j,bad⟩ := SortedFinMap.op_eq_none_iff.mp eq
    by_cases ne : j = k
    · subst j
      rw [free,Perm.op_empty_right] at bad; cases bad
    rw [SortedFinMap.lookup_singleton_ne ne,PCM.op_unit_left] at bad; cases bad

private theorem key_other {x y : WorldPerm} {k j : Key} {v : Perm}
    (op : PCM.op (SortedFinMap.singleton k v) x = some y) (ne : j ≠ k) :
    y.lookup j = x.lookup j := by
  have eq := SortedFinMap.op_lookup op j
  rw [SortedFinMap.lookup_singleton_ne ne,PCM.op_unit_left] at eq
  exact Option.some.inj eq.symm

private def kill (b : PoolTable) (pid : Nat) : PoolTable :=
  b.mapWithKey fun k pe => {pe with alive := if k = pid then false else pe.alive}

private theorem kill_at {k} (look : b.find? k = some pe) (pid : Nat) :
    (kill b pid).find? k = some {pe with alive := if k = pid then false else pe.alive} := by
  rw [kill,SortedMap.find?_mapWithKey,look]; rfl

private theorem kill_change (absent : b.find? 0 = none) (pid : Nat) :
    Authority b (kill b pid) ∧ (kill b pid).totalWorld = b.totalWorld := by
  constructor
  · refine ⟨absent,by rw [kill,SortedMap.find?_mapWithKey,absent]; rfl,?_,?_⟩
    · intro k pe get
      refine ⟨_,kill_at get pid,?_⟩
      split
      · intro h; cases h
      exact id
    intro k pe find
    rw [kill,SortedMap.find?_mapWithKey] at find
    obtain ⟨_,get,rfl⟩ := unmap find
    exact .inl ⟨_,get,rfl⟩
  apply congrArg worldProduct
  dsimp only [kill,SortedMap.mapWithKey]
  generalize b.entries = xs
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [SortedMap.mapWithKeyList,List.flatMap_cons,List.flatMap_cons,ih]
    rfl

private theorem kill_live {n} (on : PoolLive (kill b pid) n) : PoolLive b n := by
  rcases on with eq | ⟨pe,get,up⟩
  · exact .inl eq
  rw [kill,SortedMap.find?_mapWithKey] at get
  obtain ⟨_,hit,rfl⟩ := unmap get
  refine .inr ⟨_,hit,?_⟩
  dsimp only at up
  split at up
  · contradiction
  exact up

private theorem dynamic_id {pr q mode} {i : Inst}
    (flat : FlatSat p h.raw i (.poolCap pr (.share q) mode))
    (key : i.poolId pr = some pid) :
    pid ≠ 0 ∧ ∃ n, i.evalPoolRef pr = some (.var n) := by
  obtain ⟨r,get,eq⟩ := unmap key
  cases r with
  | static => cases (flat get).1
  | var n => cases eq; exact ⟨Nat.succ_ne_zero _,n,get⟩

private theorem kill_flow {fw gw tail spare}
    (hit : g.pools.find? pid = some pe) (on : pe.alive = true)
    (old : PCM.op (WorldPerm.poolCapPerm pid (.share .one)) tail = some a.frameWorld)
    (new : PCM.op (WorldPerm.poolDeadPerm pid .imm) tail = some fw)
    (before : PCM.op (WorldPerm.poolCapPerm pid (.share .one)) spare = some g.globalWorld)
    (after : PCM.op (WorldPerm.poolDeadPerm pid .imm) spare = some gw) :
    Flow g (kill g.pools pid) gw a.frameWorld fw := by
  have closed : ClosedPool g (kill g.pools pid) a.frameWorld fw pid := by
    refine ⟨full_part ⟨_,old⟩ (SortedFinMap.lookup_singleton_eq ..),
      Factor.lookup ⟨_,new⟩ ?_,_,{pe with alive := false},hit,on,?_,rfl,rfl⟩
    · unfold WorldPerm.poolDeadPerm
      rw [SortedFinMap.lookup_singleton_eq]; intro h; cases h
    rw [kill_at hit,ite_eq_left rfl]
  have stable {k} (nc : k ≠ Key.poolCap pid) (nd : k ≠ Key.poolDead pid) :
      gw.lookup k = g.globalWorld.lookup k :=
    (key_other after nd).trans (key_other before nc).symm
  refine ⟨fun _ => (key_other new (by intro h; cases h)).trans
    (key_other old (by intro h; cases h)).symm,
    stable (by intro h; cases h) (by intro h; cases h),fun _ _ =>
      (stable (by intro h; cases h) (by intro h; cases h)).trans,?_,?_,?_,?_,?_,?_⟩
  · intro j zero used
    by_cases eq : j = pid
    · subst j; exact closed
    exact False.elim (used ((stable (by intro h; cases h) (fun h => eq (Key.poolDead.inj h))).trans zero))
  · intro n k track prev
    have nd : k ≠ .poolDead pid := by intro eq; subst k; cases track
    by_cases nc : k = .poolCap pid
    · subst k
      have full := full_part ⟨_,before⟩ (SortedFinMap.lookup_singleton_eq ..)
      rw [full] at prev
      rcases prev with h|h <;> cases h
    rw [stable nc nd]; exact prev
  · intro n k atom
    by_cases eq : k = .poolDead pid
    · exact .inr (.inr (.inl ⟨_,_,eq,closed.1,hit,on⟩))
    rw [key_other new eq] at atom
    exact .inl ((Factor.right old).causal atom)
  · intro n j e w k get mem atom
    rw [kill,SortedMap.find?_mapWithKey] at get
    obtain ⟨_,prior,rfl⟩ := unmap get
    exact .inl ⟨_,_,prior,mem,atom⟩
  · intro n k _ used
    by_cases eq : k = .poolCap pid
    · exact .inr (.inr (.inr ⟨_,eq,closed⟩))
    exact .inl ((Factor.right new).lookup (fun h => used ((key_other old eq).trans h)))
  intro j e k get held
  by_cases eq : j = pid
  · subst j; exact .inr (.inl closed)
  exact .inl ⟨_,kill_at get pid,ite_eq_right eq,held⟩

private theorem destroy_pool {c : SchedChoice} {mmio ext limit k j rest}
    (choice : AdmissibleChoice p s c)
    (get : s.threads.find? c.tid = some t) (expr : t.expr = .step (.ghost (.poolDestroy k j)) next)
    (old : ConcGhost.Valid p types s env g)
    (look : g.threads.find? c.tid = some a)
    (edge : Verify.ghost env a.ctx (.poolDestroy k j) = some y)
    (act : Active p types s g g.log t a.toActivation) (r : FrameRest g c.tid a rest) :
    ∃ s' ev g', stepConc p types mmio ext limit s c = .ok s' ev ∧
      GhostStep p types s env g c s' g' ev := by
  obtain ⟨⟨cap,x⟩,take,tail⟩ := option_bind_some edge
  cases cap <;> try cases tail
  rename_i pr q mode
  cases q <;> try cases tail
  obtain ⟨_,test,bind⟩ := option_bind_some tail
  cases of_decide_eq_true (passed test)
  obtain ⟨_,tailW,hd,tl,op⟩ := extract_cap (a := a) (s := s) (g := g) (t := t) take act.resources
  cases hd with
  | flat den flat linked _ =>
    obtain ⟨pid,key,live,atMode,wr⟩ := linked
    obtain ⟨nz,dyn⟩ := dynamic_id (h := s.heap) flat key
    obtain ⟨pe,hit,on⟩ := live.resolve_left nz
    have oldTable := (old.heap _ (packLogExt_refl _) old.history).loans
    have prior : g.globalWorld.lookup (.poolDead pid) = .empty := by
      by_cases eq : g.globalWorld.lookup (.poolDead pid) = .empty
      · exact eq
      obtain ⟨_,get,dead⟩ := oldTable.destroyed _ eq
      cases Option.some.inj (hit.symm.trans get)
      cases on.symm.trans dead
    rw [denoteFlatCap,key] at den
    change some (WorldPerm.poolCapPerm pid (.share .one)) = _ at den
    cases den
    obtain ⟨t₀,pre,oldT⟩ := PCM.op_assoc_right op r.frame
    obtain ⟨g₀,whole,oldG⟩ := PCM.op_assoc_right oldT old.separated.total
    have deadZero : g₀.lookup (.poolDead pid) = .empty :=
      (key_other oldG (by intro h; cases h)).symm.trans prior
    obtain ⟨gw,newG⟩ := add_key (v := .imm) deadZero
    obtain ⟨tw,newT,opG⟩ := PCM.op_assoc_left whole newG
    obtain ⟨fw,newF,opT⟩ := PCM.op_assoc_left pre newT
    have stable {z} (ne : z ≠ Key.poolCap pid) (ne' : z ≠ Key.poolDead pid) :
        gw.lookup z = g.globalWorld.lookup z :=
      (key_other newG ne').trans (key_other oldG ne).symm
    obtain ⟨change,total⟩ := kill_change oldTable.static pid
    have killed : (kill g.pools pid).find? pid = some {pe with alive := false} := by
      rw [kill_at hit,ite_eq_left rfl]
    have wx := Ctx.take_wf act.context take
    have ed := (EditOk.take take True.intro).trans (EditOk.bind wx bind True.intro)
    refine authority_step (b' := kill g.pools pid) choice get expr old look edge (fun _ => rfl)
      r change (total.trans old.separated.pools) (prepared old (fun _ => kill_live))
      (fun _ _ _ _ _ _ => kill_live) (fun _ _ _ _ _ _ _ _ => kill_live) opT opG
      (kill_flow (a := a) hit on op newF oldG newG) ?_ ?_ ?_
      (stable (fun eq => nz (Key.poolCap.inj eq).symm) (by intro h; cases h))
      (fun _ x y => stable (x _) (y _)) ed.thread ?_
    · intro l o
      exact (key_other newF (by intro h; cases h)).trans (key_other op (by intro h; cases h)).symm
    · intro k used
      by_cases eq : k = pid
      · subst k
        exact False.elim (used ((key_other newG (by intro h; cases h)).trans
          (WorldPerm.poolCap_one_exclusive _ oldG)))
      rw [stable (fun h => eq (Key.poolCap.inj h)) (by intro h; cases h)] at used
      rcases oldTable.authority k used with st | ⟨_,get,on⟩
      · exact .inl st
      exact .inr ⟨_,kill_at get pid,(ite_eq_right eq).trans on⟩
    · intro k used
      by_cases eq : k = pid
      · subst k; exact ⟨_,killed,rfl⟩
      rw [stable (by intro h; cases h) (fun h => eq (Key.poolDead.inj h))] at used
      obtain ⟨_,get,dead⟩ := oldTable.destroyed k used
      exact ⟨_,kill_at get pid,(ite_eq_right eq).trans dead⟩
    intro tr back safe agree
    have lk : CapLinked p.wordWidth s.heap (kill g.pools pid) g.atoms a.inst t.curView (.poolDead pr) := by
      refine ⟨pid,_,key,killed,rfl,?_⟩
      intro rw
      rcases atMode with st | ⟨_,get,m⟩
      · exact False.elim (nz st.1)
      cases Option.some.inj (hit.symm.trans get)
      exact wr (m.symm.trans rw) pe hit
    have token : CapVis p s.heap (kill g.pools pid) g.atoms g.log
        (OwnedEntry p s.heap (kill g.pools pid) g.atoms g.log) t.tid t.frameId t.curView a.inst
          (.poolDead pr) (WorldPerm.poolDeadPerm pid .imm) :=
      .flat (by rw [denoteFlatCap,key]; rfl) dyn lk True.intro
    have caps := tr.caps tr.owned tl (safe.part (Factor.right newF))
    have prod := insert_cap (s := s) (g := {g with pools := kill g.pools pid}) (t := t) (a := a)
      wx bind token caps newF
    refine ⟨act.func,agree,ed.wf act.context,?_,?_,act.realizes,?_,prod,context_link prod,ed.stack act.stack⟩
    · unfold Ctx.val
      rw [ed.vs,ed.names]; exact act.valsClosed
    · rw [ed.names]
      intro k u cap
      rcases from_bind wx bind cap with rfl | prior
      · exact ((Bool.and_eq_true _ _).mp (act.capsClosed _ _ (Ctx.take_inv take).1)).1
      exact act.capsClosed _ _ (from_take take prior)
    unfold Ctx.val
    rw [ed.vs]
    intro k u val
    obtain ⟨_,reg,sat,vis⟩ := act.regsSat _ _ val
    exact ⟨_,reg,tr.carry.val back sat vis⟩

private def Later (P : Nat → Prop) := ∃ bound, ∀ k ≥ bound, P k

private theorem Later.both {P Q} (hp : Later P) (hq : Later Q) :
    Later (fun n => P n ∧ Q n) := by
  obtain ⟨i,p⟩ := hp
  obtain ⟨j,q⟩ := hq
  exact ⟨i+j,fun n le => ⟨p n (Nat.le_trans (Nat.le_add_right _ _) le),
    q n (Nat.le_trans (Nat.le_add_left _ _) le)⟩⟩

private theorem Later.map {P Q} (hp : Later P) (step : ∀ n, P n → Q n) : Later Q := by
  obtain ⟨i,p⟩ := hp
  exact ⟨i,fun n le => step n (p n le)⟩

private theorem later_const {P} (h : P) : Later (fun _ => P) := ⟨0,fun _ _ => h⟩

private theorem later_all {α} (xs : List α) {P : Nat → α → Prop}
    (each : ∀ x ∈ xs, Later (fun n => P n x)) : Later (fun n => ∀ x ∈ xs, P n x) := by
  induction xs with
  | nil => exact ⟨0,fun _ _ _ m => nomatch m⟩
  | cons x xs ih =>
    apply ((each x (.head _)).both (ih (fun _ m => each _ (.tail _ m)))).map
    intro n pair y m
    cases m with
    | head => exact pair.1
    | tail _ mem => exact pair.2 y mem

private def born (b : PoolTable) (mode : PoolMode) (pid : Nat) : PoolTable :=
  b.insert pid {mode}

variable {mode : PoolMode}

private theorem born_back (i : Inst) :
    Later (fun pid => Backwards b (born b mode pid) i) := by
  have far : Later (fun k => ∀ x ∈ i.noms.pool.entries, x.2 < k) :=
    later_all _ (fun x _ => ⟨x.2+1,fun _ le => le⟩)
  apply far.map
  intro pid bound pr k key live
  rcases live with st | ⟨pe,get,on⟩
  · exact .inl st
  by_cases eq : k = pid
  · subst k
    cases pr with
    | static => cases key; exact .inl rfl
    | var r =>
      rw [Inst.poolId,Inst.evalPoolRef] at key
      cases hit : i.evalNom .pool r with
      | none => rw [hit] at key; cases key
      | some x =>
        have lt := bound (r,x) ((SortedMap.find?_eq_some_iff_mem ..).mp hit)
        rw [hit] at key
        cases x <;> cases key <;> exact False.elim (Nat.lt_irrefl _ lt)
  rw [born,SortedMap.find?_insert_ne _ _ eq] at get
  exact .inr ⟨_,get,on⟩

private theorem born_ret {tid frame v vs rs}
    (res : RetSpec.Satisfies p s.heap log b atoms tid frame v rs vs w) :
    Later (fun pid => ResultAt p s.heap log b atoms tid frame v vs w rs
      (Backwards b (born b mode pid))) := by
  obtain ⟨i,ext,vals,caps,_⟩ := res
  exact (born_back (b := b) (mode := mode) i).map (fun _ back => ⟨i,ext,back,vals,caps⟩)

private theorem born_ready {tid} (old : ConcGhost.Valid p types s env g)
    (get : s.threads.find? tid = some t) (look : g.threads.find? tid = some a) :
    Later (fun pid => Ready p env s g g.log t a (Backwards g.pools (born g.pools mode pid))) := by
  obtain ⟨_,_,wf,hm⟩ := thread_at old (packLogExt_refl _) get look
  have body := wf.body
  unfold ThreadBodyWf at body
  cases done : t.completed with
  | none =>
    have saved : Later (fun pid => ∀ f ∈ a.saved,
        Backwards g.pools (born g.pools mode pid) f.inst ∧
        HandleMatches env s g.threads f.toActivation) :=
      later_all _ (fun f mem => (born_back _).map (fun _ ok => ⟨ok,(hm done).2 f mem⟩))
    apply ((born_back (b := g.pools) (mode := mode) a.inst).both saved).map
    intro _ q
    exact ⟨fun _ => ⟨q.1,(hm done).1,q.2⟩,fun _ bad => by rw [done] at bad; cases bad⟩
  | some vs =>
    rw [done] at body
    have result := body.2.2.2
    cases joined : t.joined with
    | true =>
      exact ⟨0,fun _ _ => ⟨(fun bad => by rw [done] at bad; cases bad),
        fun _ _ bad => by rw [joined] at bad; cases bad⟩⟩
    | false =>
      rw [joined] at result
      apply (born_ret (s := s) (mode := mode) result.2).map
      intro _ ret
      refine ⟨(fun bad => by rw [done] at bad; cases bad),?_⟩
      intro _ eq _
      cases Option.some.inj (done.symm.trans eq)
      exact ret

private def atomRefs : AtomicTy Nat → List Nat
  | .ptr _ ps => ps
  | _ => []

private theorem choose_pool (old : ConcGhost.Valid p types s env g) (mode : PoolMode) :
    ∃ pid, pid ≠ 0 ∧ (∀ x ∈ g.pools.entries, x.1 < pid) ∧ Prepared p env s g (born g.pools mode pid) ∧
      (∀ j a, g.threads.find? j = some a → Backwards g.pools (born g.pools mode pid) a.inst) ∧
      (∀ k e, listGet g.log k = some e → Backwards g.pools (born g.pools mode pid) e.armInst) ∧
      (∀ k a, g.atoms.find? k = some a → ∀ id ps, a.ty = .ptr id ps →
        ∀ q ∈ ps, PoolLive (born g.pools mode pid) q → PoolLive g.pools q) := by
  have far : Later (fun n => ∀ x ∈ g.pools.entries, x.1 < n) :=
    later_all _ (fun x _ => ⟨x.1+1,fun _ le => le⟩)
  have th : Later (fun n => ∀ x ∈ s.threads.entries, ∀ a, g.threads.find? x.1 = some a →
      Ready p env s g g.log x.2 a (Backwards g.pools (born g.pools mode n))) := by
    apply later_all
    rintro ⟨j,t⟩ mem
    have get := (SortedMap.find?_eq_some_iff_mem ..).mpr mem
    obtain ⟨a,look⟩ := find_ghost old get
    apply (born_ready (mode := mode) old get look).map
    intro _ ready _ hit
    cases Option.some.inj (look.symm.trans hit)
    exact ready
  have lg : Later (fun n => ∀ e ∈ g.log, Backwards g.pools (born g.pools mode n) e.armInst) :=
    later_all _ (fun _ _ => born_back _)
  have atms : Later (fun n => ∀ x ∈ g.atoms.entries, ∀ q ∈ atomRefs x.2.ty, q < n) :=
    later_all _ (fun _ _ => later_all _ (fun q _ => ⟨q+1,fun _ le => le⟩))
  have insts : Later (fun n => ∀ x ∈ g.threads.entries, Backwards g.pools (born g.pools mode n) x.2.inst) :=
    later_all _ (fun _ _ => born_back _)
  obtain ⟨n,bound⟩ := far.both (th.both (insts.both (lg.both atms)))
  obtain ⟨f,t,ins,l,a⟩ := bound (n+1) (Nat.le_succ _)
  refine ⟨_,Nat.succ_ne_zero n,f,fun j u _ get => t (j,u) ((SortedMap.find?_eq_some_iff_mem ..).mp get) _,
    fun j a hit => ins (j,a) ((SortedMap.find?_eq_some_iff_mem ..).mp hit),
    fun k e hit => l _ (List.mem_of_getElem? ((listGet_eq _ _).symm.trans hit)),?_⟩
  intro k obj hit id ps ty q mem live
  have lt := a (k,obj) ((SortedMap.find?_eq_some_iff_mem ..).mp hit) q (by
    change q ∈ atomRefs obj.ty
    rw [ty]; exact mem)
  rcases live with st | ⟨pe,get,on⟩
  · exact .inl st
  rw [born,SortedMap.find?_insert_ne _ _ (Nat.ne_of_lt lt)] at get
  exact .inr ⟨_,get,on⟩

private theorem born_change (static : b.find? 0 = none) (nz : pid ≠ 0)
    (far : ∀ x ∈ b.entries, x.1 < pid) (mode : PoolMode) :
    b.find? pid = none ∧ Authority b (born b mode pid) ∧
    (born b mode pid).totalWorld = b.totalWorld := by
  have miss : b.find? pid = none := by
    cases h : b.find? pid with
    | none => rfl
    | some e => exact False.elim (Nat.lt_irrefl pid
        (far (pid,e) ((SortedMap.find?_eq_some_iff_mem ..).mp h)))
  refine ⟨miss,⟨static,?_,?_,?_⟩,?_⟩
  · rw [born,SortedMap.find?_insert_ne _ _ nz.symm,static]
  · intro k e get
    have lt := far (k,e) ((SortedMap.find?_eq_some_iff_mem ..).mp get)
    exact ⟨e.alive,by rw [born,SortedMap.find?_insert_ne _ _ (Nat.ne_of_lt lt)]; exact get,id⟩
  · intro k e get
    by_cases eq : k = pid
    · subst k
      rw [born,SortedMap.find?_insert_same] at get
      cases get
      exact .inr ⟨miss,rfl⟩
    rw [born,SortedMap.find?_insert_ne _ _ eq] at get
    exact .inl ⟨_,get,rfl⟩
  suffices ∀ xs : List (Nat × PoolEntry), (∀ x ∈ xs, x.1 < pid) →
      (SortedMap.insertList pid ({mode} : PoolEntry) xs).flatMap (fun x => x.2.worlds) =
        xs.flatMap (fun x => x.2.worlds) ++ [.empty] by
    unfold PoolTable.totalWorld
    change worldProduct ((SortedMap.insertList pid ({mode} : PoolEntry) b.entries).flatMap _) = _
    rw [this _ far]
    generalize b.entries.flatMap _ = ws
    induction ws with
    | nil => exact PCM.op_unit_left _
    | cons w ws ih => rw [List.cons_append,worldProduct,ih,worldProduct]
  intro xs
  induction xs with
  | nil => intro _; cases mode <;> rfl
  | cons x xs ih =>
    intro h
    rw [SortedMap.insertList,ite_eq_left (show LinOrd.lt x.1 pid from h x (.head _)),
      List.flatMap_cons,List.flatMap_cons,ih (fun _ mem => h _ (.tail _ mem)),List.append_assoc]

variable {Γ : NomScope} {r : Nat}

private theorem pool_fresh (h : x.fresh {pools := [r]} = some y) :
    x.names.freshNom .pool r = true ∧ y = {x with names := x.names.addNom .pool r} := by
  obtain ⟨_,ext,eq⟩ := Ctx.fresh_inv h
  obtain ⟨_,test,tail⟩ := option_bind_some ext
  obtain ⟨_,_,names⟩ := option_bind_some tail
  have fresh := all_at (passed test) .pool (by decide)
  refine ⟨(Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp fresh).2 |>.1,?_⟩
  have same : x.names.addNom .pool r = y.names := Option.some.inj names
  rw [same]
  exact eq

private theorem pool_ref_closed {q} (cl : Γ.closedPoolRef q = true) :
    (Γ.addNom .pool r).closedPoolRef q = true := by
  cases q with
  | static => rfl
  | var k =>
    by_cases eq : k = r
    · subst k; exact Γ.memNom_add_same _ _
    exact (Γ.memNom_add_other (.inr eq)).trans cl

private theorem pool_refs_closed {ps : List PoolRef} (cl : ps.all Γ.closedPoolRef = true) :
    ps.all (Γ.addNom .pool r).closedPoolRef = true :=
  all_intro (fun _ m => pool_ref_closed (all_at cl _ m))

private theorem pool_elem_closed {e : E} (cl : e.closedIn Γ = true) :
    e.closedIn (Γ.addNom .pool r) = true := by
  cases e <;> first | exact cl | exact pool_refs_closed cl

private theorem pool_val_closed {v : V} (cl : v.closedIn Γ = true) :
    v.closedIn (Γ.addNom .pool r) = true := by
  cases v <;> first | exact cl | skip
  all_goals simp only [ValTy.closedIn,Bool.and_eq_true] at cl ⊢
  case closure => exact ⟨pool_ref_closed cl.1,all_intro (fun _ m => pool_ref_closed (all_at cl.2 _ m))⟩
  case ptr _ o _ _ =>
    refine ⟨⟨pool_elem_closed cl.1.1,?_⟩,cl.2⟩
    cases o <;> first | exact cl.1.2 | exact pool_ref_closed cl.1.2
  all_goals
    refine ⟨⟨cl.1.1,pool_refs_closed cl.1.2⟩,?_⟩
    rename_i o
    cases o <;> first | exact cl.2 | exact pool_ref_closed cl.2

private theorem pool_cap_closed {c : C} (cl : c.closedIn Γ = true) :
    c.closedIn (Γ.addNom .pool r) = true := by
  cases c <;> first | exact cl | skip
  all_goals simp only [CapTy.closedIn,Bool.and_eq_true] at cl ⊢
  case mem => exact ⟨⟨pool_elem_closed cl.1.1,cl.1.2⟩,cl.2⟩
  case reclaim => exact ⟨⟨⟨pool_ref_closed cl.1.1.1,pool_elem_closed cl.1.1.2⟩,cl.1.2⟩,cl.2⟩
  case poolCap => exact ⟨pool_ref_closed cl.1,cl.2⟩
  case poolDead => exact pool_ref_closed cl
  case packCap => exact ⟨cl.1,pool_refs_closed cl.2⟩
  case atomic ty _ _ _ _ =>
    refine ⟨⟨?_,cl.1.2⟩,cl.2⟩
    cases ty <;> first | exact cl.1.1 | exact pool_refs_closed cl.1.1
  case threadHandle =>
    simp only [NomScope.closedCallSubst,Bool.and_eq_true] at cl ⊢
    obtain ⟨handle,⟨⟨⟨⟨⟨a,b⟩,c⟩,d⟩,e⟩,f⟩,g⟩ := cl
    exact ⟨handle,⟨⟨⟨⟨⟨a,all_intro fun _ m => pool_ref_closed (all_at b _ m)⟩,c⟩,d⟩,e⟩,f⟩,g⟩

private theorem born_flow {fw gw}
    (absent : g.pools.find? pid = none)
    (new : PCM.op (WorldPerm.poolCapPerm pid (.share .one)) a.frameWorld = some fw)
    (total : PCM.op (WorldPerm.poolCapPerm pid (.share .one)) g.globalWorld = some gw) :
    Flow g (born g.pools mode pid) gw a.frameWorld fw := by
  refine ⟨fun _ => key_other new (by intro h; cases h),key_other total (by intro h; cases h),
    fun _ _ => (key_other total (by intro h; cases h)).trans,
    fun _ zero ne => False.elim (ne ((key_other total (by intro h; cases h)).trans zero)),
    ?_,?_,?_,fun _ used => .inl ((Factor.right new).lookup used),?_⟩
  · intro n k track prev
    have ne : k ≠ .poolCap pid := by
      intro eq; subst k
      obtain ⟨_,hit⟩ := track
      rw [absent] at hit; cases hit
    rw [key_other total ne]; exact prev
  · intro n k atom
    have ne : k ≠ .poolCap pid := by intro eq; subst k; cases atom
    rw [key_other new ne] at atom
    exact .inl atom
  · intro n j e w k hit mem atom
    by_cases eq : j = pid
    · subst j
      rw [born,SortedMap.find?_insert_same] at hit
      cases hit
      have empty : ({mode} : PoolEntry).worlds = [.empty] := by
        cases mode <;> rfl
      rw [empty,List.mem_singleton] at mem
      subst w
      exact False.elim (causal_used atom rfl)
    rw [born,SortedMap.find?_insert_ne _ _ eq] at hit
    exact .inl ⟨_,_,hit,mem,atom⟩
  intro j e k hit held
  have ne : j ≠ pid := by intro eq; subst j; rw [absent] at hit; cases hit
  exact .inl ⟨e,(SortedMap.find?_insert_ne _ _ ne).trans hit,rfl,held⟩

private theorem create_pool {c : SchedChoice} {mmio ext limit j rest}
    (choice : AdmissibleChoice p s c)
    (get : s.threads.find? c.tid = some t) (expr : t.expr = .step (.ghost (.poolNew r j mode)) next)
    (old : ConcGhost.Valid p types s env g)
    (look : g.threads.find? c.tid = some a)
    (edge : Verify.ghost env a.ctx (.poolNew r j mode) = some y)
    (act : Active p types s g g.log t a.toActivation) (fr : FrameRest g c.tid a rest) :
    ∃ s' ev g', stepConc p types mmio ext limit s c = .ok s' ev ∧
      GhostStep p types s env g c s' g' ev := by
  obtain ⟨x,make,bind⟩ := option_bind_some edge
  obtain ⟨fresh,eq⟩ := pool_fresh make
  subst x
  have wx := Ctx.fresh_wf act.context make
  have ed := EditOk.bind wx bind True.intro
  obtain ⟨pid,nz,far,ready,_,entry,back⟩ := choose_pool old mode
  have table := (old.heap _ (packLogExt_refl _) old.history).loans
  obtain ⟨miss,change,total⟩ := born_change table.static nz far mode
  have free : g.globalWorld.lookup (.poolCap pid) = .empty := by
    by_cases zero : g.globalWorld.lookup (.poolCap pid) = .empty
    · exact zero
    obtain ⟨_,bad,_⟩ := (table.authority pid zero).resolve_left nz
    rw [miss] at bad; cases bad
  obtain ⟨gw,newG⟩ := add_key (v := .share .one) free
  obtain ⟨tw,newT,opG⟩ := PCM.op_assoc_left old.separated.total newG
  obtain ⟨fw,newF,opT⟩ := PCM.op_assoc_left fr.frame newT
  let m := a.inst.noms.pool.insert r pid
  let i := adopt a.inst m
  let pools := born g.pools mode pid
  have hit : pools.find? pid = some {mode} := SortedMap.find?_insert_same ..
  have edit : ThreadEdit a y i :=
    ⟨(ScopeStep.fresh make (InstStable.set_fresh a.inst pid fresh).keeps).trans (.same ed.vs ed.names),
      ed.joins,ed.loop,fun _ _ _ _ h => ⟨ed.old _ _ h id,rfl⟩⟩
  refine authority_step choice get expr old look edge (fun _ => rfl) fr change
    (total.trans old.separated.pools) ready entry back opT opG (born_flow (a := a) miss newF newG)
    (fun _ _ => key_other newF (by intro h; cases h)) ?_ ?_
    (key_other newG (fun h => nz (Key.poolCap.inj h).symm))
    (fun _ ne _ => key_other newG (ne _)) edit ?_
  · intro k used
    by_cases eq : k = pid
    · subst k; exact .inr ⟨_,hit,rfl⟩
    rw [key_other newG (fun h => eq (Key.poolCap.inj h))] at used
    rcases table.authority k used with st | ⟨_,get,on⟩
    · exact .inl st
    exact .inr ⟨_,(SortedMap.find?_insert_ne _ _ eq).trans get,on⟩
  · intro k used
    rw [key_other newG (by intro h; cases h)] at used
    obtain ⟨_,get,dead⟩ := table.destroyed k used
    have ne : k ≠ pid := by
      intro eq; subst k; rw [miss] at get; cases get
    exact ⟨_,(SortedMap.find?_insert_ne _ _ ne).trans get,dead⟩
  intro tr key safe agree
  have ext : Extends a.ctx.names a.inst m := by
    constructor
    · intro k n mem find
      have ne : k ≠ r := by
        intro eq; subst k; rw [NomScope.freshNom,mem] at fresh; cases fresh
      exact (SortedMap.find?_insert_ne _ _ ne).trans find
    intro k n find
    by_cases eq : k = r
    · subst k; exact ⟨_,SortedMap.find?_insert_same ..⟩
    exact ⟨_,(SortedMap.find?_insert_ne _ _ eq).trans find⟩
  have prev := ext.active (g := {g with pools}) (s := s) (t := t)
    (tr.carry.act act key (safe.part (Factor.right newF)))
  have nom : i.evalNom .pool r = some pid := SortedMap.find?_insert_same ..
  have dyn : i.evalPoolRef (.var r) ≠ some .static ∧ i.poolId (.var r) = some pid := by
    rw [Inst.poolId,Inst.evalPoolRef,nom]
    cases pid with
    | zero => exact False.elim (nz rfl)
    | succ n => exact ⟨(by intro h; cases h),rfl⟩
  have tok : Resource p s {g with pools} g.log t {a with inst := i}
      (.poolCap (.var r) (.share .one) mode) (.poolCapPerm pid (.share .one)) := by
    refine .flat ?_ (fun h => False.elim (dyn.1 h)) ⟨_,dyn.2,.inr ⟨_,hit,rfl⟩,
      .inr ⟨_,hit,rfl⟩,?_⟩ True.intro
    · change denoteFlatCap p.wordWidth i _ _ _ = _
      rw [denoteFlatCap,dyn.2]; rfl
    intro _ _ get
    cases Option.some.inj (hit.symm.trans get)
    exact fun _ => Nat.zero_le _
  have caps := insert_cap wx bind tok prev.resources newF
  refine ⟨act.func,agree,ed.wf wx,?_,?_,prev.realizes,?_,caps,context_link caps,ed.stack prev.stack⟩
  · intro k v h
    unfold Ctx.val at h
    rw [ed.vs] at h
    rw [ed.names]
    exact pool_val_closed (act.valsClosed _ _ h)
  · intro k cap h
    rw [ed.names]
    rcases from_bind wx bind h with rfl | prior
    · exact (Bool.and_eq_true _ _).mpr ⟨NomScope.memNom_add_same _ _ _,rfl⟩
    exact pool_cap_closed (act.capsClosed _ _ prior)
  unfold Ctx.val
  rw [ed.vs]
  exact prev.regsSat

end Authority

section Loans
variable {b b' : PoolTable} {w wt pw gw : WorldPerm} {pid : Nat} {pe : PoolEntry}
  {h : ViewHeap} {atoms : AtomicTable} {R : View → PackEntry → Prop} {v : View}
  {tid frame : Nat}

private theorem packs_ok (idx : index p = some env) (ok : verifyProg p = .ok ()) :
    packsOK env = true := by
  have sc := schema_ok idx ok
  unfold verifyProg at ok
  rw [idx] at ok
  cases pk : packsOK env with
  | true => rfl
  | false =>
    dsimp only at ok
    rw [sc,pk] at ok
    cases ok

theorem hidden_ok {e pd a} (idx : index p = some env) (pk : packsOK env = true)
    (sat : ConcEntrySat p h.raw b log e pd a) :
    ∀ c ∈ e.caps a, CapTy.packable c = true := by
  have valid := (Static.pack_valid idx pk ((index_packs idx _).trans sat.decl)).2 a
    (List.mem_of_getElem? ((listGet_eq _ _).symm.trans sat.arm))
  unfold validArm at valid
  have some_result {α} {x : Option α} (yes : x.isSome = true) : ∃ a, x = some a := by
    cases x with
    | none => cases yes
    | some a => exact ⟨a,rfl⟩
  obtain ⟨_,result⟩ := some_result valid
  obtain ⟨_,run,_⟩ := option_bind_some result
  intro c mem
  obtain ⟨d,m,rfl⟩ := from_map mem
  have q := all_at ((Bool.and_eq_true _ _).mp (passed run)).2 d m
  cases d <;> try exact q
  rename_i eff
  cases eff <;> exact q

/-- Packed capabilities are independent of the activation reading a deposit. -/
private theorem range_reader {r u ex} (idx : index p = some env) (pk : packsOK env = true)
    (vis : ElemRangeVisible p h b atoms log R tid frame v ex r u w) (j f) :
    ElemRangeVisible p h b atoms log R j f v ex r u w := by
  apply ElemRangeVisible.rec (tid := tid) (frameId := frame)
    (motive_1 := fun ex l o u x _ => ElemVisible p h b atoms log R j f v ex l o u x)
    (motive_2 := fun ex l o ps fs x _ => FieldsVisible p h b atoms log R j f v ex l o ps fs x)
    (motive_3 := fun ex r u x _ => ElemRangeVisible p h b atoms log R j f v ex r u x)
    (motive_4 := fun pe r u es x _ => RoOwnedRange p h b atoms log R j f v pe r u es x)
    (motive_5 := fun i c x _ => c.packable = true → CapVis p h b atoms log R j f v i c x)
    (motive_6 := fun i cs x _ => (∀ c ∈ cs, CapTy.packable c = true) →
      CapListVis p h b atoms log R j f v i cs x)
    .bits (fun d ar disc arm _ fs => .data d ar disc arm fs)
    (fun get sat dom exactEq disc count sb rb _ hr caps =>
      .pack get sat dom exactEq disc count sb rb (caps (hidden_ok (h := h) idx pk sat)) hr)
    .nil (fun res _ _ op e fs => .cons res e fs op) .nil
    (fun sz pos _ _ op e rs => .cons sz pos e rs op) .nil
    (fun sz pos mem er iv _ _ op e rs => .cons sz pos mem er iv e rs op)
    (fun d sat cl nr ok => .flat ((denoteFlatCap_packable_indep ok).trans d) sat cl nr)
    (fun sp copy rw _ ers _ => .copy sp copy rw ers)
    (fun sp lin _ op ers _ => .own sp lin ers op)
    (fun den id get mode sp copy _ seen disj elems ok =>
      .reclaimCopy ((denoteFlatCap_packable_indep ok).trans den) id get mode sp copy elems seen disj)
    (fun den id get mode sp lin _ seen world rr ok =>
      .reclaimOwn ((denoteFlatCap_packable_indep ok).trans den) id get mode sp lin rr seen world)
    (fun ref sat lin _ own caps _ => .packCap ref sat lin (caps (hidden_ok (h := h) idx pk sat)) own)
    (fun _ => .nil)
    (fun _ _ op hd tl ok => .cons (hd (ok _ (.head _))) (tl (fun _ m => ok _ (.tail _ m))) op)
    vis

private def checkOut (b : PoolTable) (pid : Nat) (e : PoolEntry) : PoolTable :=
  b.mapWithKey fun k old => if k = pid then e else old

private theorem update_at (hit : b.find? pid = some pe) (e : PoolEntry) :
    (checkOut b pid e).find? pid = some e := by
  rw [checkOut,SortedMap.find?_mapWithKey,hit,Option.map_some,ite_eq_left rfl]

private theorem update_ne {k} (ne : k ≠ pid) (e : PoolEntry) :
    (checkOut b pid e).find? k = b.find? k := by
  rw [checkOut,SortedMap.find?_mapWithKey]
  cases b.find? k with
  | none => rfl
  | some => rw [Option.map_some,ite_eq_right ne]

/-- Factor out the affected pool once, independently of its replacement. -/
private theorem update_total (get : b.find? pid = some pe) (total : b.totalWorld = some pw) :
    ∃ x rest, worldProduct pe.worlds = some x ∧ PCM.op x rest = some pw ∧
      ∀ e z pw', worldProduct e.worlds = some z → PCM.op z rest = some pw' →
        (checkOut b pid e).totalWorld = some pw' := by
  have mem := (SortedMap.find?_eq_some_iff_mem ..).mp get
  have sorted := b.sorted
  unfold PoolTable.totalWorld at total ⊢
  dsimp only [checkOut,SortedMap.mapWithKey]
  generalize b.entries = xs at sorted mem total ⊢
  induction mem generalizing pw with
  | @head tail =>
    rw [List.flatMap_cons] at total
    obtain ⟨_,_,hd,tl,op⟩ := (product_append _ _).mp total
    cases sorted with
    | cons lt sortedTail =>
      refine ⟨_,_,hd,op,?_⟩
      intro e z pw' prod join
      rw [SortedMap.mapWithKeyList,List.flatMap_cons,ite_eq_left rfl]
      have same : SortedMap.mapWithKeyList (fun k old => if k = pid then e else old) tail = tail := by
        clear tl total sortedTail
        induction tail with
        | nil => rfl
        | cons a xs ih =>
          have ne : a.1 ≠ pid := (Nat.ne_of_lt (lt a (.head _))).symm
          rw [SortedMap.mapWithKeyList,ite_eq_right ne,ih (fun _ m => lt _ (.tail _ m))]
      rw [same]
      exact (product_append _ _).mpr ⟨_,_,prod,tl,join⟩
  | tail a mem ih =>
    cases sorted with
    | cons less sorted =>
      have ne : a.1 ≠ pid := Nat.ne_of_lt (less _ mem)
      rw [List.flatMap_cons] at total
      obtain ⟨u,_,hd,tl,op⟩ := (product_append _ _).mp total
      obtain ⟨_,_,prod,part,next⟩ := ih sorted tl
      obtain ⟨_,rest,join⟩ := PCM.op_assoc_swap part op
      refine ⟨_,_,prod,join,?_⟩
      intro e z pw' prod' op'
      rw [SortedMap.mapWithKeyList,List.flatMap_cons,ite_eq_right ne]
      obtain ⟨_,new,out⟩ := PCM.op_assoc_swap rest op'
      exact (product_append _ _).mpr ⟨_,_,hd,next e _ _ prod' new,out⟩

private structure Related (pe e : PoolEntry) : Prop where
  mode : e.mode = pe.mode
  alive : e.alive = pe.alive
  last : e.lastWriteView = pe.lastWriteView
  frozen : ∀ q ∈ pe.frozenCaps, q ∈ e.frozenCaps
  bytes : pe.alive = true → ∀ k, pe.rwBytes.lookup k = .share .one → e.rwBytes.lookup k = .share .one
  slices : pe.alive = true → ∀ r ∈ pe.rwSlices, r ∈ e.rwSlices
  loans : pe.alive = true → ∀ u, worldProduct pe.worlds = some u →
    ∃ u', worldProduct e.worlds = some u' ∧ Factor u u'
  read : pe.alive = true → ∀ l i, (∃ w ∈ pe.worlds, (w.lookup (.slot l i)).isReadable = true) →
    ∃ w ∈ e.worlds, (w.lookup (.slot l i)).isReadable = true

private theorem Related.refl (pe) : Related pe pe :=
  ⟨rfl,rfl,rfl,fun _ => id,fun _ _ => id,fun _ _ => id,
    fun _ _ h => ⟨_,h,_,PCM.op_unit_right _⟩,fun _ _ _ => id⟩

private structure Shift (b b' : PoolTable) : Prop where
  forth : ∀ k pe, b.find? k = some pe → ∃ e, b'.find? k = some e ∧ Related pe e
  back : ∀ k e, b'.find? k = some e → ∃ pe, b.find? k = some pe ∧ Related pe e

private theorem shift_update {e} (get : b.find? pid = some pe) (rel : Related pe e) :
    Shift b (checkOut b pid e) := by
  constructor
  · intro k old hit
    by_cases eq : k = pid
    · subst k; cases Option.some.inj (get.symm.trans hit); exact ⟨_,update_at get e,rel⟩
    exact ⟨_,(update_ne eq e).trans hit,.refl _⟩
  intro k new hit
  by_cases eq : k = pid
  · subst k; cases Option.some.inj ((update_at get e).symm.trans hit); exact ⟨_,get,rel⟩
  exact ⟨_,(update_ne eq e).symm.trans hit,.refl _⟩

private theorem Shift.live (sh : Shift b b') (up : PoolLive b pid) : PoolLive b' pid := by
  rcases up with st | ⟨_,hit,on⟩
  · exact .inl st
  obtain ⟨_,find,rel⟩ := sh.forth _ _ hit
  exact .inr ⟨_,find,rel.alive.trans on⟩

private theorem Shift.prior (sh : Shift b b') (up : PoolLive b' pid) : PoolLive b pid := by
  rcases up with st | ⟨_,hit,on⟩
  · exact .inl st
  obtain ⟨_,find,rel⟩ := sh.back _ _ hit
  exact .inr ⟨_,find,rel.alive.symm.trans on⟩

private theorem Shift.dom (sh : Shift b b') :
    ∀ x y, PoolDominates b x y → PoolDominates b' x y := by
  intro x y dom
  induction dom with
  | refl => exact .refl _
  | static mode =>
    apply PoolDominates.static (sync := _)
    rcases mode with st | ⟨_,get,m⟩
    · exact .inl st
    obtain ⟨_,hit,rel⟩ := sh.forth _ _ get
    exact .inr ⟨_,hit,rel.mode.trans m⟩
  | frozen get mode mem =>
    obtain ⟨_,hit,rel⟩ := sh.forth _ _ get
    exact .frozen hit (rel.mode.trans mode) (rel.frozen _ mem)
  | trans _ _ left right => exact left.trans right

private theorem Shift.link {i c} (sh : Shift b b') (lk : CapLinked p.wordWidth h b atoms i v c) :
    CapLinked p.wordWidth h b' atoms i v c := by
  cases c with
  | poolCap pr rp mode =>
    obtain ⟨pid,id,up,atMode,wr⟩ := lk
    refine ⟨pid,id,sh.live up,?_,?_⟩
    · rcases atMode with st | ⟨_,get,m⟩
      · exact .inl st
      obtain ⟨_,hit,rel⟩ := sh.forth _ _ get
      exact .inr ⟨_,hit,rel.mode.trans m⟩
    intro rw pe found
    obtain ⟨_,hit,rel⟩ := sh.back _ _ found
    rw [rel.last]; exact wr rw _ hit
  | poolDead =>
    obtain ⟨pid,pe,id,get,dead,wr⟩ := lk
    obtain ⟨_,hit,rel⟩ := sh.forth _ _ get
    exact ⟨_,_,id,hit,rel.alive.trans dead,fun m => rel.last.symm ▸ wr (rel.mode.symm.trans m)⟩
  | reclaim =>
    obtain ⟨_,_,_,_,id,get,res,br,body⟩ := lk
    obtain ⟨_,found,rel⟩ := sh.forth _ _ get
    refine ⟨_,_,_,_,id,found,res,br,?_⟩
    rw [rel.mode,rel.last]; exact body
  | _ => exact lk

private def Retained (gw : WorldPerm) (b b' : PoolTable) :=
  ∀ k pe e, b.find? k = some pe → b'.find? k = some e →
    ∀ l i, gw.lookup (.reclaim k l i) ≠ .empty →
    ∀ a, a.range.loc = l → a.range.lo ≤ i → i < a.range.hi → (a ∈ pe.roOwned ↔ a ∈ e.roOwned)

private theorem paid_byte {i : Inst} {pr ty c l u q r}
    (den : denoteFlatCap p.wordWidth i tid frame (.reclaim pr ty c l u (.read q)) = some w)
    (id : i.poolId pr = some pid) (br : i.byteRange c l u = some r)
    {k} (lo : r.lo ≤ k) (hi : k < r.hi) :
    w.lookup (.reclaim pid r.loc k) ≠ .empty := by
  cases r
  rw [ticket_formula id br,footprint] at den
  split at den
  · rename_i eq
    exact False.elim (Nat.ne_of_lt (Nat.lt_of_le_of_lt lo hi) (Nat.beq_eq.mp eq))
  obtain ⟨m,mode,rfl⟩ := unmap den
  rw [SortedFinMap.lookup_range_in _ _ lo hi]
  cases q with
  | imm => cases mode; intro h; cases h
  | share => obtain ⟨_,_,rfl⟩ := unmap mode; intro h; cases h

private theorem Shift.transport {base}
    (sh : Shift b b') (tab : PoolTableWf p h log b atoms base)
    (stable : Retained gw b b')
    (pool : ∀ q pe, b.find? q = some pe → pe.alive = true →
      ∀ x, worldProduct pe.worlds = some x → Factor x gw)
    (loan : ∀ q pe e sync, b.find? q = some pe → b'.find? q = some e → pe.mode = .ro sync →
      ∀ es : List RoOwnedElem, (∀ a ∈ es, a ∈ pe.roOwned) → (∀ a ∈ es, a ∈ e.roOwned) →
        es.Pairwise (fun a b => a ≠ b) →
        ∀ x, worldProduct (es.map RoOwnedElem.world) = some x → Factor x gw) :
    Transfer p h h b b' atoms atoms log (fun w => Factor w gw) := by
  refine ⟨rfl,⟨_,PCM.op_unit_left _⟩,
    fun op ok => ⟨Factor.trans ⟨_,op⟩ ok,(Factor.right op).trans ok⟩,sh.dom,
    fun _ _ _ _ _ _ => sh.prior,fun _ _ _ lk => sh.link lk,?_,?_,?_,fun _ _ seen => seen,?_,?_,?_⟩
  · intro tid frame v i pr ty c l u q w pid pe sync r et kept den id get mode sp rv disj
    obtain ⟨_,hit,rel⟩ := sh.forth _ _ get
    refine ⟨_,hit,rel.mode.trans mode,rv,?_⟩
    intro a mem k lo hi eq
    rcases Nat.lt_or_ge k a.range.lo with lt | le
    · exact .inl lt
    rcases Nat.lt_or_ge k a.range.hi with lt | ge
    · exact disj a ((stable _ _ _ get hit _ _
        (kept.lookup (paid_byte den id sp.1 lo hi)) a eq le lt).mpr mem) k lo hi eq
    exact .inr ge
  · intro tid frame v i pr ty c l u w pid pe sync r et inner elems kept den id get mode sp lin rv wv
    obtain ⟨e,hit,rel⟩ := sh.forth _ _ get
    have entries := tab.entries _ _ get
    rw [mode] at entries
    have sub : ∀ a ∈ elems, a ∈ e.roOwned := by
      intro a mem
      obtain ⟨orig,loc,lo,hi,_⟩ := lin.bounds a mem
      have pos := (entries.2.2.2.1 a orig).1
      exact (stable _ _ _ get hit _ _ (kept.lookup
        (paid_byte den id sp.1 lo (Nat.lt_of_lt_of_le pos hi))) a loc (Nat.le_refl _) pos).mp orig
    refine ⟨_,hit,rel.mode.trans mode,rv,wv,loan _ _ _ _ get hit mode elems (fun _ m => (lin.bounds _ m).1) sub ?_ _ lin.worldProduct,sub⟩
    have nonempty : ∀ a ∈ elems, a.range.lo < a.range.hi :=
      fun a m => (entries.2.2.2.1 a (lin.bounds a m).1).1
    have pair := lin.pairwise
    clear sub lin
    induction elems with
    | nil => exact .nil
    | cons x xs ih =>
      cases pair with
      | cons hd tl =>
        refine .cons (fun a mem eq => ?_) (ih (fun _ m => nonempty _ (.tail _ m)) tl)
        subst a
        rcases hd x mem with le | le <;> exact Nat.not_lt_of_ge le (nonempty _ (.head _))
  · intro _ _ _ _ fr seen
    obtain ⟨q,pe,sync,all,rest,dom,get,up,mode,prod,op⟩ := fr
    obtain ⟨_,hit,rel⟩ := sh.forth _ _ get
    obtain ⟨_,res,part⟩ := rel.loans up _ prod
    obtain ⟨_,join⟩ := Factor.trans ⟨_,op⟩ part
    exact ⟨⟨_,_,_,_,_,sh.dom _ _ dom,hit,rel.alive.trans up,rel.mode.trans mode,res,join⟩,
      seen,Factor.trans ⟨_,op⟩ (pool q pe get up all prod)⟩
  · intro _ _ find _
    obtain ⟨_,get,rel⟩ := sh.back _ _ find
    exact ⟨_,get,rel.mode⟩
  · intro _ _ get up _
    obtain ⟨_,hit,rel⟩ := sh.back _ _ get
    have on := rel.alive.symm.trans up
    exact ⟨_,hit,on,rel.mode,rel.last,rel.bytes on,rel.slices on⟩
  intro _ _ _ _ _ _ _ get up byte
  obtain ⟨_,hit,rel⟩ := sh.forth _ _ get
  refine ⟨Nat.le_refl _,_,hit,rel.alive.trans up,?_⟩
  rcases byte with ⟨rw,seen⟩ | seen
  · exact .inl ⟨rel.mode.trans rw,rel.bytes up _ seen⟩
  exact .inr (rel.read up _ _ seen)

private theorem pooled_subset {sync x} {es : List RoOwnedElem}
    (total : b.totalWorld = some pw) (op : Factor pw gw)
    (get : b.find? pid = some pe) (mode : pe.mode = .ro sync)
    (sub : ∀ a ∈ es, a ∈ pe.roOwned) (nd : es.Pairwise (fun a b => a ≠ b))
    (prod : worldProduct (es.map RoOwnedElem.world) = some x) : Factor x gw := by
  obtain ⟨_,all,part⟩ := pool_factor total get
  rw [PoolEntry.worlds,mode,worldProduct] at all
  obtain ⟨_,rest,join⟩ := option_bind_some all
  obtain ⟨_,_,eq,piece⟩ := ConcStateWf.worldProduct_subset_exists RoOwnedElem.world nd sub rest
  cases Option.some.inj (prod.symm.trans eq)
  exact Factor.trans ⟨_,piece⟩ ((Factor.right join).trans (part.trans op))

private theorem Shift.lend (sh : Shift b b') (tab : PoolTableWf p h log b atoms gw)
    (total : b.totalWorld = some pw) (op : Factor pw gw) (stable : Retained gw b b') :
    Transfer p h h b b' atoms atoms log (fun w => Factor w gw) := by
  apply sh.transport tab stable
  · intro _ _ hit _ _ prod
    obtain ⟨_,eq,part⟩ := pool_factor total hit
    cases Option.some.inj (prod.symm.trans eq)
    exact part.trans op
  exact fun _ _ _ _ get _ mode _ sub _ nd _ prod => pooled_subset total op get mode sub nd prod

private theorem Shift.returned {base} (sh : Shift b b') (tab : PoolTableWf p h log b atoms base)
    (total : b'.totalWorld = some pw) (op : Factor pw gw) (stable : Retained gw b b') :
    Transfer p h h b b' atoms atoms log (fun w => Factor w gw) := by
  apply sh.transport tab stable
  · intro _ _ hit up _ prod
    obtain ⟨_,get,rel⟩ := sh.forth _ _ hit
    obtain ⟨_,eq,part⟩ := pool_factor total get
    obtain ⟨_,prod',sub⟩ := rel.loans up _ prod
    cases Option.some.inj (prod'.symm.trans eq)
    exact sub.trans (part.trans op)
  intro k pe e sync old get mode es _ sub nd x prod
  obtain ⟨_,hit,rel⟩ := sh.forth _ _ old
  cases Option.some.inj (hit.symm.trans get)
  exact pooled_subset total op hit (rel.mode.trans mode) sub nd prod

private theorem record_transfer {keep} (sl : SortedMap (Loc × Nat) View)
    (tr : Transfer p h h b b' atoms atoms log keep) :
    Transfer p h {h with sliceInit := sl} b b' atoms atoms log keep := by
  refine ⟨rfl,tr.unit,tr.part,tr.dom,tr.entry,?_,?_,?_,?_,?_,tr.mode,tr.pool,?_⟩
  · intro _ _ _ _ c _ ok den sat lk
    have link := tr.flat ok den sat lk
    cases c <;> exact link
  · intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ok den id get mode sp rv disj
    obtain ⟨_,hit,m,seen,apart⟩ := tr.copy ok den id get mode sp rv disj
    exact ⟨_,hit,m,⟨seen.caught⟩,apart⟩
  · intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ok den id get mode sp rr rv wv
    obtain ⟨_,hit,m,seen,visible,keep,sub⟩ := tr.own ok den id get mode sp rr rv wv
    exact ⟨_,hit,m,⟨seen.caught⟩,visible,keep,sub⟩
  · exact fun live fr seen => tr.frozen live fr seen
  · exact fun _ _ seen => ⟨seen.caught⟩
  exact fun up dom get on byte => tr.covered up dom get on byte

private def EntryOk (p : Prog) (h : ViewHeap) (b : PoolTable) (atoms : AtomicTable) (log : PackLog)
    (pe : PoolEntry) : Prop :=
  match pe.mode with
  | .rw => pe.roOuter = .empty ∧ pe.roOwned = [] ∧
      pe.rwSlices.Pairwise (fun a b => ∀ l k, a.Covers l k → ¬ b.Covers l k) ∧
      (pe.alive = true →
        ∀ r ∈ pe.rwSlices, RwSlice.Sat p h b atoms log pe.lastWriteView pe.rwBytes r)
  | .ro _ => pe.rwBytes = .empty ∧ pe.rwSlices = [] ∧
      pe.roOwned.Pairwise (fun a b => a.range.loc ≠ b.range.loc ∨
        a.range.hi ≤ b.range.lo ∨ b.range.hi ≤ a.range.lo) ∧
      (∀ elem ∈ pe.roOwned, elem.range.lo < elem.range.hi ∧ elem.initView.le h.maxView ∧
        (∀ k, elem.range.lo ≤ k → k < elem.range.hi → pe.roOuter.lookup (.slot elem.range.loc k) = .share .one) ∧
        (∀ inner, (elem.world.lookup (.poolCap inner)).isReadable = true → inner ∈ pe.frozenCaps)) ∧
      (pe.alive = true → ∀ inner ∈ pe.frozenCaps,
        ∃ elem ∈ pe.roOwned, (elem.world.lookup (.poolCap inner)).isReadable = true)

private structure LoanOk (p : Prog) (h : ViewHeap) (b : PoolTable) (atoms : AtomicTable) (log : PackLog)
    (gw : WorldPerm) (pid : Nat) (pe : PoolEntry) : Prop where
  tickets : pe.Tickets pid gw
  writes : pe.mode = .rw → pe.Writes h
  frozen : ∀ sync, pe.mode = .ro sync →
    ∀ e ∈ pe.roOwned, e.initView.le h.maxView ∧ BytesVisible h e.world e.initView
  entry : EntryOk p h b atoms log pe

private theorem loan_prior (tab : PoolTableWf p h log b atoms gw) (hit : b.find? pid = some pe) :
    LoanOk p h b atoms log gw pid pe :=
  ⟨tab.tickets _ _ hit,tab.writes _ _ hit,fun _ => tab.frozen _ _ _ hit,tab.entries _ _ hit⟩

private structure LoanChange (pid : Nat) (gw gw' : WorldPerm) : Prop where
  slot : ∀ l i, ChangeAt (.slot l i) (gw.lookup (.slot l i)) (gw'.lookup (.slot l i))
  other : ∀ k, (∀ l i, k ≠ .reclaim pid l i) → (∀ l i, k ≠ .slot l i) →
    gw'.lookup k = gw.lookup k

private theorem change_heap {e gw' keep}
    (old : ConcHeapSat p s log b atoms gw)
    (get : b.find? pid = some pe) (sh : Shift b (checkOut b pid e))
    (tr : Transfer p s.heap s.heap b (checkOut b pid e) atoms atoms log keep)
    (change : LoanChange pid gw gw')
    (loan : LoanOk p s.heap b atoms log gw' pid e)
    (paid : ∀ l i, gw'.lookup (.reclaim pid l i) ≠ .empty →
      s.heap.raw.ownsByte l i (gw'.lookup (.reclaim pid l i))) :
    ConcHeapSat p s log (checkOut b pid e) atoms gw' := by
  have tab := old.loans
  have atomic := old.atomic
  have ticket (k) (ne : k ≠ pid) (l i) : gw'.lookup (.reclaim k l i) = gw.lookup (.reclaim k l i) :=
    change.other _ (fun _ _ h => ne (Key.reclaim.inj h).1) (fun _ _ h => nomatch h)
  have each : ∀ k a, (checkOut b pid e).find? k = some a → LoanOk p s.heap b atoms log gw' k a := by
    intro k a hit
    by_cases eq : k = pid
    · subst k; cases Option.some.inj ((update_at get e).symm.trans hit); exact loan
    have prev := loan_prior tab ((update_ne eq e).symm.trans hit)
    refine {prev with tickets := ?_}
    have tk := prev.tickets
    unfold PoolEntry.Tickets at tk ⊢
    cases m : a.mode <;> rw [m] at tk <;> exact ⟨tk.1,fun l i => (ticket k eq l i).trans (tk.2 l i)⟩
  have prior : ∀ k, gw'.lookup (.poolCap k) = gw.lookup (.poolCap k) :=
    fun k => change.other _ (fun _ _ h => nomatch h) (fun _ _ h => nomatch h)
  have keys : FreshKeys s.nextTid s.threads gw' := by
    apply old.toFreshKeys.change
    intro k hk
    apply change.other <;> intros <;> intro eq <;> subst k <;> cases hk
  refine ⟨keys,old.consistent,old.code,old.history.mono_pools tr.dom,
    ⟨old.heap.geometry,old.heap.statics,?_,?_,?_,?_,fun v => by
      rw [change.other (.feat v) (fun _ _ h => nomatch h) (fun _ _ h => nomatch h)]
      exact old.heap.featImm v⟩,
    ⟨?_,?_,?_,?_,?_,?_,fun k a hit => (each k a hit).tickets,fun k a hit => (each k a hit).writes,
      fun k a sync hit => (each k a hit).frozen sync,?_⟩,
    ⟨atomic.generation,atomic.activeGen,atomic.active,atomic.objects,atomic.latest,atomic.shape,?_⟩,
    ?_,old.positive,old.water,old.fence,old.sc,old.sliceInitBound,old.fieldOriginsBound,
    fun v => by
      rw [change.other (.feat v) (fun _ _ h => nomatch h) (fun _ _ h => nomatch h)]
      exact old.featSound v⟩
  · intro l i ne
    have safe := change.slot l i
    have nz : gw.lookup (.slot l i) ≠ .empty := by
      generalize gw.lookup (.slot l i) = x at safe ⊢
      generalize gw'.lookup (.slot l i) = y at safe ne
      cases safe <;> first | exact ne | intro h; cases h
    obtain ⟨_,hit,up,lt,st⟩ := old.heap.slots l i nz
    refine ⟨_,hit,up,lt,fun static => ?_⟩
    rw [st static] at safe
    generalize gw'.lookup (.slot l i) = y at safe ne ⊢
    cases safe <;> first | rfl | contradiction
  · intro l; rw [change.other (.baseOwn l) (fun _ _ h => nomatch h) (fun _ _ h => nomatch h)]
    exact old.heap.bases l
  · intro l; rw [change.other (.stackFrame l) (fun _ _ h => nomatch h) (fun _ _ h => nomatch h)]
    exact old.heap.stacks l
  · intro k l i
    by_cases eq : k = pid
    · subst k; exact paid l i
    rw [ticket k eq]; exact old.heap.tickets k l i
  · have ne : 0 ≠ pid := by intro eq; rw [← eq,tab.static] at get; cases get
    exact (update_ne ne e).trans tab.static
  · rw [prior]; exact tab.staticCap
  · intro d m
    obtain ⟨_,hit,vis⟩ := tab.permanent d m
    exact ⟨_,hit,fun j f => tr.range tr.owned (vis j f) tr.unit⟩
  · intro k ne; rw [prior] at ne; exact sh.live (tab.authority _ ne)
  · intro k ne
    rw [change.other (.poolDead k) (fun _ _ h => nomatch h) (fun _ _ h => nomatch h)] at ne
    obtain ⟨_,find,dead⟩ := tab.destroyed k ne
    obtain ⟨_,hit,rel⟩ := sh.forth _ _ find
    exact ⟨_,hit,rel.alive.trans dead⟩
  · intro k l i ne
    by_cases eq : k = pid
    · subst k; exact ⟨_,update_at get e⟩
    rw [ticket k eq] at ne
    obtain ⟨_,find⟩ := tab.present _ _ _ ne
    exact ⟨_,(update_ne eq e).trans find⟩
  · intro k a hit
    have entry := (each _ _ hit).entry
    unfold EntryOk at entry
    cases mode : a.mode <;> rw [mode] at entry
    · refine ⟨entry.1,entry.2.1,entry.2.2.1,?_⟩
      intro up r m
      have sat := entry.2.2.2 up r m
      exact ⟨sat.view,sat.block,sat.copy,sat.covered,
        fun j f => tr.range tr.owned (sat.initialized j f) tr.unit⟩
    exact entry
  · intro k a find msg mem same
    obtain ⟨len,rel,sat⟩ := atomic.messages k a find msg mem same
    exact ⟨len,rel,tr.encoding sat (fun _ _ _ _ _ => sh.prior)⟩
  intro l i ph hit
  obtain ⟨_,slot⟩ := old.atomicSlots _ _ _ hit
  have safe := change.slot l i
  rw [slot] at safe
  generalize gw'.lookup (.slot l i) = y at safe ⊢
  cases safe; exact ⟨_,rfl⟩

private theorem record_only (sl : SortedMap (Loc × Nat) View) :
    Transfer p h {h with sliceInit := sl} b b atoms atoms log (fun _ => True) := by
    apply record_transfer
    refine ⟨rfl,True.intro,fun _ _ => ⟨True.intro,True.intro⟩,fun _ _ => id,
      fun _ _ _ _ _ _ => id,fun _ _ _ lk => lk,?_,?_,?_,fun _ _ seen => seen,
      fun get _ => ⟨_,get,rfl⟩,fun get up _ => ⟨_,get,up,rfl,rfl,fun _ => id,fun _ => id⟩,
      fun _ _ get up byte => ⟨Nat.le_refl _,_,get,up,byte⟩⟩
    · intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hit mode _ seen disj
      exact ⟨_,hit,mode,seen,disj⟩
    · intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hit mode _ rr seen wv
      exact ⟨_,hit,mode,seen,wv,True.intro,fun _ m => (rr.bounds _ m).1⟩
    exact fun _ fr wv => ⟨fr,wv,True.intro⟩

private theorem record_heap {sl}
    (old : ConcHeapSat p s log b atoms gw)
    (bound : ∀ k v, SortedMap.find? sl k = some v → v.le s.heap.maxView) :
    ConcHeapSat p {s with heap := {s.heap with sliceInit := sl}} log b atoms gw := by
  let h := {s.heap with sliceInit := sl}
  have tab := old.loans
  have atm := old.atomic
  have tr := record_only (p := p) (h := s.heap) (b := b) (atoms := atoms) (log := log) sl
  refine ⟨old.toFreshKeys,⟨old.consistent.geometry,old.consistent.ordered,old.consistent.targets,old.consistent.coherent⟩,
    old.code,old.history,old.heap,
    ⟨tab.static,tab.staticCap,?_,tab.authority,tab.destroyed,tab.present,tab.tickets,
      fun k a get rw => ⟨(tab.writes k a get rw).1,(tab.writes k a get rw).2⟩,
      fun k a sync get mode e m => ⟨(tab.frozen k a sync get mode e m).1,
        (tab.frozen k a sync get mode e m).2⟩,?_⟩,
    ⟨atm.generation,atm.activeGen,atm.active,atm.objects,atm.latest,atm.shape,?_⟩,
    old.atomicSlots,old.positive,old.water,old.fence,old.sc,bound,old.fieldOriginsBound,old.featSound⟩
  · intro d m
    obtain ⟨_,hit,vis⟩ := tab.permanent d m
    exact ⟨_,hit,fun j f => tr.range tr.owned (vis j f) tr.unit⟩
  · intro k a hit
    have entry := tab.entries _ _ hit
    cases mode : a.mode <;> rw [mode] at entry
    · refine ⟨entry.1,entry.2.1,entry.2.2.1,?_⟩
      intro up r m
      have sat := entry.2.2.2 up r m
      exact ⟨sat.view,sat.block,sat.copy,sat.covered,
        fun j f => tr.range tr.owned (sat.initialized j f) tr.unit⟩
    exact entry
  intro k a find msg mem same
  obtain ⟨len,rel,sat⟩ := atm.messages k a find msg mem same
  exact ⟨len,rel,tr.encoding sat (fun _ _ _ _ _ => id)⟩

private def FrozenSlot (b : PoolTable) (k : Key) (obj : Nat × Nat) (v : View) :=
  ∃ pid pe e d, b.find? pid = some pe ∧ e ∈ pe.roOwned ∧ e.world.lookup k = .atomic d obj ∧
    v.le e.initView

private structure Exchange (h : ViewHeap) (b b' : PoolTable) (x y : WorldPerm) (v : View) : Prop where
  seen : WorldVisible h y v
  out : ∀ k d obj, x.lookup k = .atomic d obj →
    (∃ d', y.lookup k = .atomic d' obj) ∨ FrozenSlot b' k obj v
  back : ∀ q pe e, b.find? q = some pe → e ∈ pe.roOwned →
    (∃ a, b'.find? q = some a ∧ e ∈ a.roOwned) ∨ (Factor e.world y ∧ e.initView.le v)

private theorem Exchange.extend {x y z u f} (ex : Exchange h b b' x y v)
    (old : PCM.op x f = some z) (new : PCM.op y f = some u) (seen : WorldVisible h z v) :
    Exchange h b b' z u v := by
  refine ⟨WorldVisible.join_op new ex.seen (WorldVisible.factor old seen).2,?_,?_⟩
  · intro k d obj slot
    rcases atomic_origin old slot with ⟨_,atX⟩ | ⟨_,atF⟩
    · rcases ex.out _ _ _ atX with ⟨_,atY⟩ | frozen
      · exact .inl (atomic_part ⟨_,new⟩ atY)
      exact .inr frozen
    exact .inl (atomic_part (Factor.right new) atF)
  intro q pe e get mem
  rcases ex.back q pe e get mem with prior | ⟨part,le⟩
  · exact .inl prior
  exact .inr ⟨part.trans ⟨_,new⟩,le⟩

private theorem seen_bytes (seen : WorldVisible h w v) (ok : h.Consistent ww) : BytesVisible h w v := by
  intro l o rd
  have ts := seen _ _ rd
  refine ⟨ts,ViewHeap.readBytesAtView_of_caughtUp ok ?_⟩
  intro k lo hi
  cases Nat.le_antisymm (Nat.lt_succ_iff.mp hi) lo
  exact ts

private theorem loan_step {c : SchedChoice} {mmio ext limit op ft rs sl}
    {ds : RegDep t.acqView} {fw tw rest keep}
    (choice : AdmissibleChoice p s c)
    (get : s.threads.find? c.tid = some t) (expr : t.expr = .step (.ghost op) next)
    (old : ConcGhost.Valid p types s env g)
    (look : g.threads.find? c.tid = some a) (ty : types.get t.funcId = some ft)
    (edge : Verify.ghost env a.ctx op = some y)
    (runOp : Conc.ghost p.wordWidth ft s {t with expr := next} op =
      some ({s with heap := {s.heap with sliceInit := sl}},schedule t next rs t.curView t.acqView ds ⟨t.storeView,t.storeBound⟩,.ghost))
    (bound : ∀ k v, SortedMap.find? sl k = some v → v.le s.heap.maxView)
    (r : FrameRest g c.tid a rest)
    (sh : Shift g.pools b') (flow : Flow g b' gw a.frameWorld fw)
    (tr : Transfer p s.heap s.heap g.pools b' g.atoms g.atoms g.log keep) (safe : keep rest)
    (opT : PCM.op fw rest = some tw) (opG : PCM.op tw pw = some gw) (total : b'.totalWorld = some pw)
    (heap : ConcHeapSat p s g.log b' g.atoms gw)
    (edit : ThreadEdit a y a.inst)
    (active : ActivationWf p types s.heap g.log b' g.atoms t.tid t.frameId t.funcId rs
      t.curView (fun j => t.curView.join (ds.get j)) t.hwStack {a.toActivation with ctx := y,frameWorld := fw})
    (ex : Exchange s.heap g.pools b' a.frameWorld fw t.curView) :
    ∃ s' ev g', stepConc p types mmio ext limit s c = .ok s' ev ∧
      GhostStep p types s env g c s' g' ev := by
  obtain ⟨_,done,_⟩ := selected choice get
  have thread := (thread_at old (packLogExt_refl g.log) get look).2.2.1
  have body := thread.body
  unfold ThreadBodyWf at body
  rw [done] at body
  obtain ⟨_,_,_,_,_,_,prior⟩ := body
  obtain ⟨th,prod,changeTh⟩ := r.change fw tw opT
  have views := thread.views
  have after : Exchange s.heap g.pools b' a.threadWorld th t.curView := by
    obtain ⟨_,saved,fr⟩ := option_bind_some prior
    rw [worldProduct,saved] at prod
    exact ex.extend fr prod views.readable.toWorldVisible
  let a' := {a with ctx := y,frameWorld := fw,threadWorld := th}
  let u := schedule t next rs t.curView t.acqView ds ⟨t.storeView,t.storeBound⟩
  have copy := record_only (p := p) (h := s.heap) (b := b') (atoms := g.atoms) (log := g.log) sl
  refine commit (stores := ⟨t.storeView,t.storeBound⟩) (h' := {s.heap with sliceInit := sl}) (rs := rs) (cur := t.curView) (ac := t.acqView)
    (ds := ds) (ev := .ghost) (tw := tw) (pw := pw) (gw := gw)
    choice get expr old look ty edge flow rfl .ghost runOp r (record_transfer sl tr) safe
    (prepared old (fun _ => sh.prior)) (fun _ _ _ => id)
    (View.refl _) (View.refl _) (View.refl _) edit
    (copy.carry.act active (fun _ _ _ => id) True.intro)
    ⟨views.release,views.current,views.acquire,seen_bytes (h := s.heap) after.seen heap.consistent⟩ prod
    (record_heap heap bound) ⟨changeTh a' rfl,total,opG⟩ ?_
  intro k obj msg found mem sameObj
  rcases old.atomicWitness _ _ _ found mem sameObj with ⟨j,v,bg,d,hv,hg,slot,ts,rel⟩ |
      ⟨pid,pe,e,d,key,member,slot,ts,rel⟩
  · by_cases eq : j = c.tid
    · subst j
      rw [get] at hv; cases hv
      rw [look] at hg; cases hg
      rcases after.out _ _ _ slot with ⟨_,hit⟩ | ⟨_,_,_,_,hit,m,atE,le⟩
      · exact .inl ⟨_,u,a',_,SortedMap.find?_insert_same ..,revise_same (tw := tw) (gw := gw) look,
          hit,ts,rel⟩
      exact .inr ⟨_,_,_,_,hit,m,atE,View.trans ts le,View.trans rel le⟩
    exact .inl ⟨j,v,bg,d,(SortedMap.find?_insert_ne _ _ eq).trans hv,
      (revise_ne (tw := tw) (gw := gw) eq).trans hg,slot,ts,rel⟩
  rcases after.back _ _ _ key member with ⟨_,hit,m⟩ | ⟨sub,le⟩
  · exact .inr ⟨_,_,_,_,hit,m,slot,ts,rel⟩
  obtain ⟨_,hit⟩ := atomic_part sub slot
  exact .inl ⟨_,u,a',_,SortedMap.find?_insert_same ..,revise_same (tw := tw) (gw := gw) look,
    hit,View.trans ts le,View.trans rel le⟩

private def ticket (pid : Nat) (r : ByteRange) (m : Perm) : WorldPerm :=
  SortedFinMap.range (Key.reclaim pid r.loc) (Key.reclaim_strictMono pid r.loc) r.lo r.hi m

private theorem ticket_out {r : ByteRange} {m k}
    (other : ∀ i, r.lo ≤ i → i < r.hi → k ≠ Key.reclaim pid r.loc i) :
    (ticket pid r m).lookup k = .empty :=
  SortedFinMap.lookup_range_out _ (Key.reclaim_strictMono pid r.loc) other m

private theorem ticket_slot {r : ByteRange} {m l i} :
    (ticket pid r m).lookup (.reclaim pid l i) = (r.world m).lookup (.slot l i) := by
  by_cases eq : r.loc = l ∧ r.lo ≤ i ∧ i < r.hi
  · obtain ⟨rfl,lo,hi⟩ := eq
    exact (SortedFinMap.lookup_range_in _ (Key.reclaim_strictMono pid r.loc) lo hi m).trans
      (SortedFinMap.lookup_range_in _ (Key.slot_strictMono r.loc) lo hi m).symm
  rw [ticket_out (fun j lo hi h => eq (by cases h; exact ⟨rfl,lo,hi⟩))]
  exact (WorldPerm.lookup_slotRange_ne (fun j lo hi h => eq (by cases h; exact ⟨rfl,lo,hi⟩))).symm

private theorem issue {i : Inst} {pr ty c l u r m q}
    (id : i.poolId pr = some pid) (br : i.byteRange c l u = some r)
    (low : r.lo ≤ r.hi) (mode : r.lo < r.hi → i.flatMode m = some q) :
    denoteFlatCap p.wordWidth i tid frame (.reclaim pr ty c l u m) = some (ticket pid r q) := by
  cases r
  rw [ticket_formula id br,footprint]
  split
  · rename_i eq
    unfold ticket
    dsimp only
    rw [Nat.beq_eq.mp eq,SortedFinMap.range_empty _ (Key.reclaim_strictMono pid _)]
    rfl
  rename_i eq
  rw [mode (Nat.lt_of_le_of_ne low (fun h => eq (Nat.beq_eq.mpr h)))]
  rfl

private theorem free_op {x y : WorldPerm}
    (ok : ∀ k, x.lookup k ≠ .empty → ∃ z, PCM.op (x.lookup k) (y.lookup k) = some z) :
    ∃ z, PCM.op x y = some z := by
  cases op : PCM.op x y with
  | some => exact ⟨_,rfl⟩
  | none =>
    obtain ⟨k,bad⟩ := SortedFinMap.op_eq_none_iff.mp op
    by_cases zero : x.lookup k = .empty
    · rw [zero,Perm.op_empty_left] at bad; cases bad
    obtain ⟨_,join⟩ := ok k zero
    rw [join] at bad; cases bad

private theorem same_key {x y z : WorldPerm} {k} (op : PCM.op x y = some z) (zero : x.lookup k = .empty) :
    z.lookup k = y.lookup k := by
  have eq := SortedFinMap.op_lookup op k
  rw [zero,Perm.op_empty_left] at eq
  exact Option.some.inj eq.symm

private theorem within_range {r : ByteRange} {m k}
    (used : (r.world m).lookup k ≠ .empty) :
    ∃ i, r.lo ≤ i ∧ i < r.hi ∧ k = .slot r.loc i := by
  cases k <;> try exact False.elim (used (WorldPerm.lookup_slotRange_ne (fun _ _ _ h => by contradiction)))
  rename_i l i
  by_cases yes : l = r.loc ∧ r.lo ≤ i ∧ i < r.hi
  · exact ⟨_,yes.2.1,yes.2.2,by rw [yes.1]⟩
  exact False.elim (used (WorldPerm.lookup_slotRange_ne
    (fun _ lo hi eq => yes (by cases eq; exact ⟨rfl,lo,hi⟩))))

private theorem occupied {r : ByteRange} {m i} (lo : r.lo ≤ i) (hi : i < r.hi) :
    (r.world m).lookup (.slot r.loc i) = m := SortedFinMap.lookup_range_in _ (Key.slot_strictMono r.loc) lo hi m

private theorem vacant_key {r : ByteRange} {m i w z}
    (op : PCM.op (r.world m) w = some z) (exclusive : PCM.Exclusive m)
    (lo : r.lo ≤ i) (hi : i < r.hi) : w.lookup (.slot r.loc i) = .empty := by
  have eq := SortedFinMap.op_lookup op (.slot r.loc i)
  rw [occupied lo hi] at eq
  exact exclusive _ _ eq

private theorem byte_seen {r : ByteRange} {m} (vis : WorldVisible h (r.world m) v)
    (rd : m.isReadable = true ∨ m = .uninit) : RangeVisible h r v :=
  ⟨fun _ lo hi => vis _ _ (by rw [occupied lo hi]; exact rd)⟩

private theorem range_seen {r : ByteRange} {m} (vis : RangeVisible h r v) :
    WorldVisible h (r.world m) v := by
  intro l i rd
  have used : (r.world m).lookup (.slot l i) ≠ .empty := by
    intro eq; rw [eq] at rd; rcases rd with bad|bad <;> cases bad
  obtain ⟨_,lo,hi,eq⟩ := within_range used
  cases eq; exact vis.caught _ lo hi

private theorem reclaim_support {r : ByteRange} {m k}
    (used : (ticket pid r m).lookup k ≠ .empty) :
    ∃ i, r.lo ≤ i ∧ i < r.hi ∧ k = .reclaim pid r.loc i := by
  cases k <;> try exact False.elim (used (ticket_out (fun _ _ _ h => by contradiction)))
  rename_i q l i
  by_cases eq : q = pid
  · subst q
    rw [ticket_slot] at used
    obtain ⟨_,lo,hi,eq⟩ := within_range used
    cases eq; exact ⟨_,lo,hi,rfl⟩
  exact False.elim (used (ticket_out (fun _ _ _ h => eq (Key.reclaim.inj h).1)))

private theorem credit {r : ByteRange} {m}
    (ok : ∀ i, r.lo ≤ i → i < r.hi →
      ∃ z, PCM.op m (gw.lookup (.reclaim pid r.loc i)) = some z) :
    ∃ gw', PCM.op (ticket pid r m) gw = some gw' := by
  apply free_op
  intro k used
  obtain ⟨i,lo,hi,rfl⟩ := reclaim_support used
  rw [ticket_slot,occupied lo hi]
  exact ok i lo hi

private theorem LoanChange.add {x y z : WorldPerm} {r : ByteRange} {m}
    (op : PCM.op (ticket pid r m) y = some z) (safe : Safe x y)
    (other : ∀ k, (∀ l i, k ≠ .slot l i) → y.lookup k = x.lookup k) :
    LoanChange pid x z := by
  constructor
  · intro l i
    rw [same_key op (ticket_out (fun _ _ _ h => by contradiction))]
    exact safe _
  intro k ne out
  exact (same_key op (ticket_out (fun i _ _ => ne _ i))).trans (other k out)

private structure Funded (g : ConcGhost) (rest tail : WorldPerm) (pid : Nat)
    (r : ByteRange) (m : Perm) (load old : WorldPerm) where
  fw : WorldPerm
  tw : WorldPerm
  pw : WorldPerm
  gw : WorldPerm
  added : WorldPerm
  frameOp : PCM.op (ticket pid r m) tail = some fw
  threadOp : PCM.op fw rest = some tw
  poolOp : PCM.op load old = some added
  total : ∀ e, worldProduct e.worlds = some added → (checkOut g.pools pid e).totalWorld = some pw
  globalOp : PCM.op tw pw = some gw
  change : LoanChange pid g.globalWorld gw
  tickets : ∀ l i, PCM.op ((r.world m).lookup (.slot l i)) (g.globalWorld.lookup (.reclaim pid l i)) =
    some (gw.lookup (.reclaim pid l i))

private theorem fund {tid rest tail x load m} {r : ByteRange}
    (sep : g.Separated) (fr : FrameRest g tid a rest)
    (get : g.pools.find? pid = some pe)
    (head : PCM.op x tail = some a.frameWorld)
    (safe : Safe x load) (fits : PCM.FPU x load)
    (same : ∀ k, (∀ l i, k ≠ .slot l i) → load.lookup k = x.lookup k)
    (ok : ∀ i, r.lo ≤ i → i < r.hi →
      ∃ z, PCM.op m (g.globalWorld.lookup (.reclaim pid r.loc i)) = some z) :
    ∃ old, worldProduct pe.worlds = some old ∧ Nonempty (Funded g rest tail pid r m load old) := by
  obtain ⟨_,_,prod,both,alter⟩ := update_total get sep.pools
  obtain ⟨_,part,allT⟩ := PCM.op_assoc_right head fr.frame
  obtain ⟨_,pre,all⟩ := PCM.op_assoc_right allT sep.total
  obtain ⟨interim,paid⟩ := fits _ _ all
  have safeG := safe.frame all paid
  have sameG : ∀ k, (∀ l i, k ≠ .slot l i) → interim.lookup k = g.globalWorld.lookup k := fun k ne => by
    have eq := SortedFinMap.op_lookup paid k
    rw [same k ne] at eq
    exact Option.some.inj (eq.symm.trans (SortedFinMap.op_lookup all k))
  obtain ⟨_,bill⟩ := credit (gw := interim) (pid := pid) (r := r) (m := m) (fun i lo hi => by
    rw [safeG.ticket]
    exact ok _ lo hi)
  obtain ⟨_,pool,subtotal⟩ := PCM.op_assoc_swap pre paid
  obtain ⟨_,extra,newPool⟩ := PCM.op_assoc_left both pool
  obtain ⟨_,newT,newG⟩ := PCM.op_assoc_left subtotal bill
  obtain ⟨_,newF,opT⟩ := PCM.op_assoc_left part newT
  refine ⟨_,prod,⟨⟨_,_,_,_,_,newF,opT,extra,fun _ e => alter _ _ _ e newPool,
    newG,LoanChange.add bill safeG sameG,?_⟩⟩⟩
  intro l i
  have eq := SortedFinMap.op_lookup bill (.reclaim pid l i)
  rw [ticket_slot,safeG.ticket] at eq
  exact eq

private theorem keep_owned {e} (get : b.find? pid = some pe)
    (sub : ∀ a ∈ pe.roOwned, a ∈ e.roOwned)
    (q a x) (hit : b.find? q = some a) (mem : x ∈ a.roOwned) :
    ∃ z, (checkOut b pid e).find? q = some z ∧ x ∈ z.roOwned := by
  by_cases eq : q = pid
  · subst q; cases Option.some.inj (get.symm.trans hit)
    exact ⟨_,update_at get e,sub _ mem⟩
  exact ⟨_,(update_ne eq e).trans hit,mem⟩

private theorem retained_at {e} (get : b.find? pid = some pe)
    (stable : ∀ l i, gw.lookup (.reclaim pid l i) ≠ .empty →
      ∀ a, a.range.loc = l → a.range.lo ≤ i → i < a.range.hi → (a ∈ pe.roOwned ↔ a ∈ e.roOwned)) :
    Retained gw b (checkOut b pid e) := by
  intro k a z hit find
  by_cases eq : k = pid
  · subst k; cases Option.some.inj (get.symm.trans hit)
    cases Option.some.inj ((update_at get e).symm.trans find)
    exact stable
  cases Option.some.inj (hit.symm.trans ((update_ne eq e).symm.trans find))
  exact fun _ _ _ _ _ _ _ => Iff.rfl

private theorem full_outer {r : ByteRange} (part : Factor (r.world (.share .one)) gw)
    {i} (lo : r.lo ≤ i) (hi : i < r.hi) : gw.lookup (.slot r.loc i) = .share .one := by
  obtain ⟨_,op⟩ := part
  have eq := SortedFinMap.op_lookup op (.slot r.loc i)
  rw [occupied lo hi] at eq
  rw [Perm.exclusive_share_one _ _ eq,PCM.op_unit_right] at eq
  exact Option.some.inj eq.symm

private theorem ticket_clean {r : ByteRange} {m}
    (used : gw.lookup (.reclaim pid r.loc m) ≠ .empty)
    (tk : pe.Tickets pid gw) :
    ∃ w ∈ pe.worlds, w.lookup (.slot r.loc m) ≠ .empty := by
  unfold PoolEntry.Tickets at tk
  unfold PoolEntry.worlds
  cases mode : pe.mode <;> rw [mode] at tk
  · rw [tk.2] at used
    exact ⟨_,.head _,fun bad => used (ite_eq_left bad)⟩
  rw [tk.2] at used
  exact ⟨_,.head _,used⟩

private theorem no_ticket {r : ByteRange} {m}
    (sep : g.Separated) (get : g.pools.find? pid = some pe) (tk : pe.Tickets pid g.globalWorld)
    (sub : Factor (r.world m) g.threadWorld) (ex : PCM.Exclusive m) :
    ∀ i, r.lo ≤ i → i < r.hi → g.globalWorld.lookup (.reclaim pid r.loc i) = .empty := by
  obtain ⟨_,op⟩ := sub
  obtain ⟨_,part,all⟩ := PCM.op_assoc_right op sep.total
  intro i lo hi
  by_cases eq : g.globalWorld.lookup (.reclaim pid r.loc i) = .empty
  · exact eq
  obtain ⟨_,mem,nz⟩ := ticket_clean (r := r) eq tk
  obtain ⟨_,prod,sub⟩ := pool_factor sep.pools get
  exact False.elim ((Factor.trans (product_member mem prod) (sub.trans (Factor.right part))).lookup nz
    (vacant_key all ex lo hi))

private theorem ticket_seen {r : ByteRange} {m} : WorldVisible h (ticket pid r m) v := by
  intro l o rd
  rw [ticket_out (fun _ _ _ eq => by contradiction)] at rd
  rcases rd with bad | bad <;> cases bad

private theorem range_nonatomic {r : ByteRange} {m : Perm} (valid : m.isReadable = true ∨ m = .uninit)
    {k d obj} (slot : (r.world m).lookup k = .atomic d obj) : False := by
  obtain ⟨_,lo,hi,rfl⟩ := within_range (show (r.world m).lookup k ≠ .empty by
    rw [slot]; intro h; cases h)
  rw [occupied lo hi] at slot
  rw [slot] at valid
  rcases valid with bad | bad <;> cases bad

private theorem perm_static {x y : WorldPerm} {k} (part : Factor x y) (used : x.lookup k ≠ .empty)
    (imm : y.lookup k = .imm) : x.lookup k = .imm := by
  obtain ⟨_,op⟩ := part
  have eq := SortedFinMap.op_lookup op k
  rw [imm] at eq
  cases m : x.lookup k <;> rw [m] at eq
  · exact False.elim (used m)
  · rw [Perm.exclusive_uninit _ _ eq] at eq; cases eq
  · obtain ⟨_,bad⟩ := perm_op_share_left eq; cases bad
  · obtain ⟨_,bad⟩ := perm_op_atomic_left eq; cases bad

private theorem ticket_paid {r : ByteRange} {m q} {gw' : WorldPerm}
    (old : HeapSat p h.raw gw) (sub : Factor (r.world m) gw)
    (nonzero : m ≠ .empty) (imm : m = .imm → q = .imm)
    (tk : ∀ l i, PCM.op ((r.world q).lookup (.slot l i)) (gw.lookup (.reclaim pid l i)) =
      some (gw'.lookup (.reclaim pid l i))) :
    ∀ l i, gw'.lookup (.reclaim pid l i) ≠ .empty →
      h.raw.ownsByte l i (gw'.lookup (.reclaim pid l i)) := by
  intro l i ne
  have eq := tk l i
  by_cases used : (r.world q).lookup (.slot l i) = .empty
  · rw [used,Perm.op_empty_left] at eq
    rw [← Option.some.inj eq] at ne ⊢
    exact old.tickets _ _ _ ne
  obtain ⟨_,lo,hi,same⟩ := within_range used
  cases same
  have nz : (r.world m).lookup (.slot r.loc i) ≠ .empty := by rw [occupied lo hi]; exact nonzero
  obtain ⟨_,get,up,lt,st⟩ := old.slots _ _ (sub.lookup nz)
  refine ⟨_,get,up,lt,fun static => ?_⟩
  have im := perm_static sub nz (st static)
  rw [occupied lo hi] at im eq
  rw [imm im] at eq
  exact perm_op_imm_left eq

private def stock (pe : PoolEntry) (w : WorldPerm) (slices : List RwSlice) :=
  {pe with rwBytes := w,rwSlices := slices ++ pe.rwSlices}

private structure Stocked (p : Prog) (h : ViewHeap) (b : PoolTable) (atoms : AtomicTable) (log : PackLog)
    (pe : PoolEntry) (r : ByteRange) (slices : List RwSlice) : Prop where
  separate : slices.Pairwise (fun a b => ∀ l k, a.Covers l k → ¬ b.Covers l k)
  range : ∀ a ∈ slices, ∀ l i, a.Covers l i → r.loc = l ∧ r.lo ≤ i ∧ i < r.hi
  upper : ∀ a ∈ slices, ∀ l i, a.Covers l i → h.maxTs l i ≤ (pe.lastWriteView.join a.initView).get (l,i)
  sat : ∀ w, Factor (r.world (.share .one)) w →
    ∀ a ∈ slices, RwSlice.Sat p h b atoms log pe.lastWriteView w a

private theorem keep_full {x y z : WorldPerm} {k} (op : PCM.op x y = some z)
    (eq : y.lookup k = .share .one) : z.lookup k = .share .one := by
  have join := SortedFinMap.op_lookup ((PCM.op_comm _ _).trans op) k
  rw [eq] at join
  rw [Perm.exclusive_share_one _ _ join,PCM.op_unit_right] at join
  exact Option.some.inj join.symm

private theorem rw_prod {x} (mode : pe.mode = .rw) :
    worldProduct pe.worlds = some x ↔ pe.rwBytes = x := by
  rw [PoolEntry.worlds,mode,worldProduct,worldProduct,Option.bind_some,show PCM.op pe.rwBytes WorldPerm.empty = some pe.rwBytes from PCM.op_unit_right _]
  exact ⟨Option.some.inj,congrArg _⟩

private theorem stocked_ok {r : ByteRange} {slices} {gw' : WorldPerm}
    (loan : LoanOk p h b atoms log gw pid pe) (mode : pe.mode = .rw) (up : pe.alive = true)
    (stocked : Stocked p h b atoms log pe r slices)
    (add : PCM.op (r.world (.share .one)) pe.rwBytes = some w)
    (tk : ∀ l i, PCM.op ((r.world .uninit).lookup (.slot l i)) (gw.lookup (.reclaim pid l i)) =
      some (gw'.lookup (.reclaim pid l i))) :
    LoanOk p h b atoms log gw' pid (stock pe w slices) ∧ Related pe (stock pe w slices) := by
  have entries := loan.entry
  have tokens := loan.tickets
  rw [EntryOk,mode] at entries
  rw [PoolEntry.Tickets,mode] at tokens
  have cover (s : RwSlice) (m : s ∈ pe.rwSlices) (l i) (inside : s.Covers l i) :
      pe.rwBytes.lookup (.slot l i) = .share .one := by
    obtain ⟨rfl,lo,hi⟩ := inside
    exact (entries.2.2.2 up s m).covered i lo hi
  have rel : Related pe (stock pe w slices) := by
    refine ⟨rfl,rfl,rfl,fun _ => id,fun _ _ => keep_full add,fun _ _ => List.mem_append_right _,?_,?_⟩
    · intro _ _ prod
      cases (rw_prod mode).mp prod
      exact ⟨_,(rw_prod (pe := stock pe w slices) mode).mpr rfl,Factor.right add⟩
    intro _ l i read
    rw [PoolEntry.worlds,mode] at read
    obtain ⟨_,m,rd⟩ := read
    cases m with
    | tail _ bad => cases bad
    | head =>
      obtain ⟨_,_,_,full⟩ := tokens.1 _ (by intro eq; rw [eq] at rd; cases rd)
      rw [PoolEntry.worlds,show (stock pe w slices).mode = .rw from mode]
      exact ⟨_,.head _,by change (w.lookup _).isReadable = _; rw [keep_full add full]; rfl⟩
  refine ⟨⟨?_,?_,(fun _ m => by cases mode.symm.trans m),?_⟩,rel⟩
  · rw [PoolEntry.Tickets,show (stock pe w slices).mode = .rw from mode]
    dsimp only [stock]
    constructor
    · intro k used
      by_cases zero : (r.world (.share .one)).lookup k = .empty
      · rw [same_key add zero] at used ⊢
        exact tokens.1 _ used
      obtain ⟨_,lo,hi,rfl⟩ := within_range zero
      exact ⟨_,_,rfl,full_outer ⟨_,add⟩ lo hi⟩
    intro l i
    change gw'.lookup (.reclaim pid l i) = if w.lookup (.slot l i) = .empty then .empty else .uninit
    have eq := tk l i
    rw [tokens.2] at eq
    by_cases zero : (r.world (.share .one)).lookup (.slot l i) = .empty
    · have un : (r.world .uninit).lookup (.slot l i) = .empty := by
        apply WorldPerm.lookup_slotRange_ne
        intro j lo hi e
        cases e
        rw [occupied lo hi] at zero; cases zero
      rw [un,Perm.op_empty_left] at eq
      rw [same_key add zero]; exact Option.some.inj eq.symm
    obtain ⟨_,lo,hi,same⟩ := within_range zero
    cases same
    rw [occupied lo hi,vacant_key add Perm.exclusive_share_one lo hi,ite_eq_left rfl,
      Perm.op_empty_right] at eq
    rw [full_outer ⟨_,add⟩ lo hi,ite_eq_right (by intro h; cases h)]
    exact Option.some.inj eq.symm
  · intro _
    have writes := loan.writes mode
    refine ⟨writes.1,?_⟩
    intro _ s mem l i cov _
    rcases List.mem_append.mp mem with new | old
    · exact stocked.upper s new _ _ cov
    exact writes.2 up s old _ _ cov (cover s old _ _ cov)
  rw [EntryOk,show (stock pe w slices).mode = .rw from mode]
  refine ⟨entries.1,entries.2.1,pair_append stocked.separate entries.2.2.1 ?_,?_⟩
  · intro a m s n l i cov other
    obtain ⟨rfl,lo,hi⟩ := stocked.range _ m _ _ cov
    cases (vacant_key add Perm.exclusive_share_one lo hi).symm.trans (cover s n _ _ other)
  intro _ s mem
  rcases List.mem_append.mp mem with m | m
  · exact stocked.sat _ ⟨_,add⟩ s m
  have sat := entries.2.2.2 up s m
  exact ⟨sat.view,sat.block,sat.copy,fun i lo hi => keep_full add (sat.covered i lo hi),sat.initialized⟩


/-- A verified package can contain further packages, but no thread handles. -/
private def NoHandles (x : WorldPerm) := ∀ j, x.lookup (.threadHandle j) = .empty

theorem NoHandles.join {x y z : WorldPerm} (op : PCM.op x y = some z)
    (left : NoHandles x) (right : NoHandles y) : NoHandles z :=
  fun j => (same_key op (left j)).trans (right j)

theorem slots_clear {l lo hi m} : NoHandles (slotRange l lo hi m) :=
  fun _ => WorldPerm.lookup_slotRange_ne (fun _ _ _ h => nomatch h)

private theorem single_clear {k v} (ne : ∀ j, Key.threadHandle j ≠ k) :
    NoHandles (SortedFinMap.singleton k v) :=
  fun j => SortedFinMap.lookup_singleton_ne (ne j) _

theorem flat_clear {i c} (den : denoteFlatCap p.wordWidth i tid frame c = some w)
    (ok : c.packable = true) : NoHandles w := by
  have bytes {r : ByteRange} {m} (d : r.flatWorld i m = some w) : NoHandles w := by
    unfold ByteRange.flatWorld Option.map at d
    split at d
    · cases d; exact fun _ => rfl
    split at d <;> cases d; exact slots_clear
  cases c with
  | threadHandle | stackTop | stackFrame => cases ok
  | effect e => cases e <;> cases den <;> exact single_clear (fun _ h => nomatch h)
  | feat => cases den; exact single_clear (fun _ h => nomatch h)
  | packCap => cases den
  | base | brand =>
    rw [denoteFlatCap] at den
    obtain ⟨_,_,rfl⟩ := unmap den
    exact single_clear (fun _ h => nomatch h)
  | poolCap =>
    obtain ⟨_,_,den⟩ := option_bind_some den
    obtain ⟨_,_,den⟩ := option_bind_some den
    cases den; exact single_clear (fun _ h => nomatch h)
  | poolDead | «opaque» =>
    obtain ⟨_,_,den⟩ := option_bind_some den
    cases den; exact single_clear (fun _ h => nomatch h)
  | mem ty _ _ _ m =>
    cases ty <;> cases m <;> unfold denoteFlatCap at den
    all_goals first | cases den | (obtain ⟨_,_,d⟩ := option_bind_some den; exact bytes d)
  | pad =>
    obtain ⟨_,_,d⟩ := option_bind_some den; exact bytes d
  | atomic =>
    obtain ⟨_,_,den⟩ := option_bind_some den
    obtain ⟨_,_,den⟩ := option_bind_some den
    obtain ⟨_,_,den⟩ := option_bind_some den
    cases den; exact slots_clear
  | tagTok | reclaim =>
    obtain ⟨_,_,den⟩ := option_bind_some den
    obtain ⟨_,_,den⟩ := option_bind_some den
    split at den
    · cases den; exact fun _ => rfl
    obtain ⟨_,_,den⟩ := option_bind_some den
    cases den
    first | exact slots_clear | exact fun _ => ticket_out (fun _ _ _ h => nomatch h)

private theorem range_clear {r u ex} (idx : index p = some env) (pk : packsOK env = true)
    (vis : ElemRangeVisible p h b atoms log R tid frame v ex r u w) : NoHandles w := by
  refine ElemRangeVisible.rec (tid := tid) (frameId := frame)
    (motive_1 := fun _ _ _ _ x _ => NoHandles x)
    (motive_2 := fun _ _ _ _ _ x _ => NoHandles x)
    (motive_3 := fun _ _ _ x _ => NoHandles x)
    (motive_4 := fun _ _ _ _ _ _ => True)
    (motive_5 := fun _ c x _ => c.packable = true → NoHandles x)
    (motive_6 := fun _ cs x _ => (∀ c ∈ cs, CapTy.packable c = true) → NoHandles x)
    (fun _ _ => rfl) (fun _ _ _ _ _ ih => ih)
    (fun _ sat _ _ _ _ _ _ _ _ ih => ih (hidden_ok (h := h) idx pk sat))
    (fun _ => rfl) (fun _ _ _ op x y => NoHandles.join op x y)
    (fun _ => rfl) (fun _ _ _ _ op x y => NoHandles.join op x y)
    True.intro (fun _ _ _ _ _ _ _ _ _ _ => True.intro)
    (fun d _ _ _ => flat_clear d)
    (fun _ _ rd _ _ _ => ?_)
    (fun _ _ _ op ih _ => NoHandles.join op slots_clear ih)
    (fun den _ _ _ _ _ _ _ _ _ => flat_clear den)
    (fun den _ _ _ _ _ _ _ _ _ => flat_clear den)
    (fun _ sat _ _ _ ih _ => ih (hidden_ok (h := h) idx pk sat))
    (fun _ _ => rfl)
    (fun _ _ op x y ok => NoHandles.join op (x (ok _ (.head _))) (y (fun _ m => ok _ (.tail _ m))))
    vis
  unfold ByteRange.readWorld Option.map at rd
  split at rd
  · cases rd; exact fun _ => rfl
  split at rd <;> cases rd; exact slots_clear

private theorem range_support {r : ByteRange} {m q : Perm} (nz : q ≠ .empty) {k}
    (used : (r.world m).lookup k ≠ .empty) : (r.world q).lookup k ≠ .empty := by
  obtain ⟨_,lo,hi,rfl⟩ := within_range used
  rw [occupied lo hi]; exact nz

private theorem product_support {xs : List WorldPerm} {k} (prod : worldProduct xs = some w)
    (used : w.lookup k ≠ .empty) : ∃ x ∈ xs, x.lookup k ≠ .empty := by
  induction xs generalizing w with
  | nil => cases prod; exact False.elim (used rfl)
  | cons x xs ih =>
    obtain ⟨_,prior,op⟩ := option_bind_some prod
    rcases lookup_join op used with first | rest
    · exact ⟨_,.head _,first⟩
    obtain ⟨_,mem,ne⟩ := ih prior rest
    exact ⟨_,.tail _ mem,ne⟩

private theorem Holds.lookup {k} (held : Holds pe k) (prod : worldProduct pe.worlds = some w) :
    w.lookup k ≠ .empty := by
  obtain ⟨_,mem,ne⟩ := held
  exact Factor.lookup (product_member mem prod) ne

private theorem LoanChange.empty {gw'} (change : LoanChange pid gw gw') (l i)
    (zero : gw.lookup (.slot l i) = .empty) : gw'.lookup (.slot l i) = .empty := by
  have ch := change.slot l i
  rw [zero] at ch
  generalize gw'.lookup _ = x at ch ⊢
  cases ch; rfl

private theorem LoanChange.stay {gw'} (change : LoanChange pid g.globalWorld gw') :
    Stay g gw' := by
  intro n k track old
  cases k <;> try exact False.elim track
  case slot l i => exact (change.slot l i).stay (fun _ h => nomatch h) old
  case poolCap j =>
    rw [change.other (.poolCap j) (fun _ _ h => nomatch h) (fun _ _ h => nomatch h)]
    exact old

private theorem product_origin {xs : List WorldPerm} {n k} (prod : worldProduct xs = some w)
    (h : AtomicOrDead n k (w.lookup k)) : ∃ v ∈ xs, AtomicOrDead n k (v.lookup k) := by
  induction xs generalizing w with
  | nil => cases prod; exact False.elim (causal_used h rfl)
  | cons x xs ih =>
    obtain ⟨_,prior,op⟩ := option_bind_some prod
    rcases causal_join op h with first | rest
    · exact ⟨_,.head _,first⟩
    obtain ⟨_,mem,src⟩ := ih prior rest
    exact ⟨_,.tail _ mem,src⟩

private theorem lend_flow {e : PoolEntry} {rest tail prior m r} {x load : WorldPerm}
    (get : g.pools.find? pid = some pe) (up : pe.alive = true) (live : e.alive = true)
    (auth : a.frameWorld.lookup (.poolCap pid) ≠ .empty)
    (head : PCM.op x tail = some a.frameWorld)
    (clear : ∀ j, x.lookup (.threadHandle j) = .empty)
    (safe : Safe x load) (carry : ∀ {k}, x.lookup k ≠ .empty → load.lookup k ≠ .empty)
    (prod : worldProduct pe.worlds = some prior)
    (pay : Funded g rest tail pid r m load prior)
    (added : worldProduct e.worlds = some pay.added) :
    Flow g (checkOut g.pools pid e) pay.gw a.frameWorld pay.fw := by
  refine ⟨fun j => (same_key pay.frameOp (ticket_out (k := .threadHandle j) (fun _ _ _ h => nomatch h))).trans
      (same_key head (clear j)).symm,
    pay.change.other _ (fun _ _ h => nomatch h) (fun _ _ h => nomatch h),pay.change.empty,
    fun q zero ne => False.elim (ne ((pay.change.other (.poolDead q) (fun _ _ h => nomatch h)
      (fun _ _ h => nomatch h)).trans zero)),pay.change.stay,?_,?_,?_,?_⟩
  · intro n k atom
    have zero : (ticket pid r m).lookup k = .empty := by
      apply ticket_out
      intro _ _ _ eq
      subst k; cases atom
    rw [same_key pay.frameOp zero] at atom
    exact .inl ((Factor.right head).causal atom)
  · intro n j entry v k hit mem atom
    by_cases eq : j = pid
    · subst j; cases Option.some.inj ((update_at get e).symm.trans hit)
      rcases causal_join pay.poolOp (Factor.causal (product_member mem added) atom) with out | kept
      · exact .inr ⟨Factor.causal ⟨_,head⟩ (safe.origin out),auth⟩
      obtain ⟨_,memb,src⟩ := product_origin prod kept
      exact .inl ⟨_,_,get,memb,src⟩
    exact .inl ⟨_,_,(update_ne eq e).symm.trans hit,mem,atom⟩
  · intro n k _ used
    rcases lookup_join head used with out | kept
    · exact .inr (.inr (.inl ⟨_,_,auth,update_at get e,live,
        product_support added (Factor.lookup ⟨_,pay.poolOp⟩ (carry out))⟩))
    exact .inl ((Factor.right pay.frameOp).lookup kept)
  intro j prev k hit held
  by_cases eq : j = pid
  · subst j; cases Option.some.inj (get.symm.trans hit)
    exact .inl ⟨_,update_at get e,live.trans up.symm,
      product_support added ((Factor.right pay.poolOp).lookup (held.lookup prod))⟩
  exact .inl ⟨_,(update_ne eq e).trans hit,rfl,held⟩

private theorem resource_part {cap cs}
    (mem : cap ∈ cs) (vis : Bundle p s g g.log t a cs w) :
    ∃ x, Resource p s g g.log t a cap x ∧ Factor x w := by
  induction mem generalizing w with
  | head => cases vis with | cons hd _ op => exact ⟨_,hd,_,op⟩
  | tail _ _ ih =>
    cases vis with
    | cons _ tl op =>
      obtain ⟨_,hd,sub⟩ := ih tl
      exact ⟨_,hd,sub.trans (Factor.right op)⟩

private theorem pool_auth {pc pr q mode} (act : Active p types s g g.log t a.toActivation)
    (cap : a.ctx.cap pc = some (.poolCap pr (.share q) mode)) :
    ∃ pid pe n, a.inst.poolId pr = some pid ∧ a.inst.evalPoolRef pr = some (.var n) ∧
      g.pools.find? pid = some pe ∧ pe.mode = mode ∧ pe.alive = true ∧
      a.frameWorld.lookup (.poolCap pid) ≠ .empty := by
  obtain ⟨_,res,part⟩ := resource_part (s := s) (g := g) (t := t) (a := a)
    (in_map Prod.snd (Ctx.mem_liveCaps.mpr cap)) act.resources
  cases res with
  | flat den flat linked =>
    obtain ⟨pid,key,up,atMode,_⟩ := linked
    obtain ⟨nz,n,dyn⟩ := dynamic_id (h := s.heap) flat key
    obtain ⟨pe,hit,on⟩ := up.resolve_left nz
    rcases atMode with st | ⟨_,get,m⟩
    · exact False.elim (nz st.1)
    cases Option.some.inj (hit.symm.trans get)
    refine ⟨_,_,_,key,dyn,hit,m,on,part.lookup ?_⟩
    rw [denoteFlatCap,key,Option.bind_eq_bind,Option.bind_some] at den
    obtain ⟨_,read,eq⟩ := option_bind_some den
    cases eq
    obtain ⟨_,_,rfl⟩ := unmap read
    unfold WorldPerm.poolCapPerm
    rw [SortedFinMap.lookup_singleton_eq]; intro h; cases h

private structure Delivery (p : Prog) (s : ConcState) (g : ConcGhost) (b : PoolTable)
    (t : ThreadState) (a : ThreadGhost) (rest tail x y : WorldPerm) (cap : C) where
  fw : WorldPerm
  tw : WorldPerm
  pw : WorldPerm
  gw : WorldPerm
  base : WorldPerm
  shift : Shift g.pools b
  tr : Transfer p s.heap s.heap g.pools b g.atoms g.atoms g.log (fun w => Factor w base)
  safe : Factor rest base
  kept : Factor tail base
  head : PCM.op y tail = some fw
  thread : PCM.op fw rest = some tw
  globalOp : PCM.op tw pw = some gw
  total : b.totalWorld = some pw
  heap : ConcHeapSat p s g.log b g.atoms gw
  out : Resource p s {g with pools := b} g.log t a cap y
  ex : Exchange s.heap g.pools b x y t.curView
  flow : Flow g b gw a.frameWorld fw

private theorem deliver_rw {tid rest tail} {r : ByteRange} {slices m pr c l u n}
    (old : ConcGhost.Valid p types s env g) (fr : FrameRest g tid a rest)
    (get : g.pools.find? pid = some pe) (mode : pe.mode = .rw) (up : pe.alive = true)
    (auth : a.frameWorld.lookup (.poolCap pid) ≠ .empty)
    (key : a.inst.poolId pr = some pid) (dyn : a.inst.evalPoolRef pr = some (.var n))
    (br : a.inst.byteRange c l u = some r) (live : r.live s.heap.raw)
    (head : PCM.op (r.world m) tail = some a.frameWorld)
    (src : m = .uninit ∨ m = .share .one)
    (seen : RangeVisible s.heap r t.curView)
    (stocked : Stocked p s.heap g.pools g.atoms g.log pe r slices) :
    ∃ w, Nonempty (Delivery p s g (checkOut g.pools pid (stock pe w slices)) t a rest tail
      (r.world m) (ticket pid r .uninit) (.reclaim pr byte c l u .uninit)) ∧
      Factor (r.world (.share .one)) w := by
  have heap := old.heap _ (packLogExt_refl _) old.history
  have tab := loan_prior heap.loans get
  have safe : Safe (r.world m) (r.world (.share .one)) ∧ PCM.FPU (r.world m) (r.world (.share .one)) ∧
      PCM.Exclusive m ∧ m ≠ .empty ∧ m ≠ .imm ∧ (m.isReadable = true ∨ m = .uninit) := by
    rcases src with rfl | rfl
    · exact ⟨safe_range (fun _ => .init),WorldPerm.slotRange_fpu_uninit_to_share_one _ _ _,
        Perm.exclusive_uninit,(by intro eq; cases eq),(by intro eq; cases eq),.inr rfl⟩
    exact ⟨fun _ => .same,PCM.fpu_refl _,Perm.exclusive_share_one,(by intro eq; cases eq),
      (by intro eq; cases eq),.inl rfl⟩
  have part := Factor.trans ⟨_,head⟩ ⟨_,fr.frame⟩
  have empty := no_ticket old.separated get tab.tickets part safe.2.2.1
  obtain ⟨prior,prod,⟨pay⟩⟩ := fund (r := r) (m := .uninit) old.separated fr get head safe.1 safe.2.1
    (fun k out => (WorldPerm.lookup_slotRange_ne (fun i _ _ => out _ i)).trans
      (WorldPerm.lookup_slotRange_ne (fun i _ _ => out _ i)).symm)
    (fun i lo hi => ⟨_,by rw [empty i lo hi]; exact Perm.op_empty_right _⟩)
  cases (rw_prod mode).mp prod
  obtain ⟨result,rel⟩ := stocked_ok tab mode up stocked pay.poolOp pay.tickets
  let e := stock pe pay.added slices
  have sh := shift_update get rel
  have tr := sh.lend heap.loans old.separated.pools (Factor.right old.separated.total)
    (retained_at get (fun _ _ _ _ _ _ _ => Iff.rfl))
  have ok := change_heap heap get sh tr pay.change result (ticket_paid (h := s.heap) heap.heap
    (part.trans ⟨_,old.separated.total⟩) safe.2.2.2.1
    (fun im => False.elim (safe.2.2.2.2.1 im)) pay.tickets)
  have thread : Factor g.threadWorld g.globalWorld := ⟨_,old.separated.total⟩
  refine ⟨_,⟨⟨_,_,_,_,_,sh,tr,(Factor.right fr.frame).trans thread,
    (Factor.right head).trans (Factor.trans ⟨_,fr.frame⟩ thread),pay.frameOp,pay.threadOp,
    pay.globalOp,pay.total e ((rw_prod (pe := e) mode).mpr rfl),ok,?_,?_,
    lend_flow get up (show e.alive = true from up) auth head
      (fun _ => WorldPerm.lookup_slotRange_ne (fun _ _ _ h => nomatch h))
      safe.1 (range_support (by intro h; cases h)) prod pay ((rw_prod (pe := e) mode).mpr rfl)⟩⟩,_,pay.poolOp⟩
  · have ⟨_,_,_,le,_⟩ := live
    refine .flat (issue key br le (fun _ => rfl)) ⟨⟨_,dyn⟩,_,br,live⟩
      ⟨_,_,.bits (.int .u8) true,_,key,update_at get e,rfl,br,?_⟩ True.intro
    rw [show e.mode = .rw from mode]
    exact ⟨rfl,(seen.mono (View.right _ _)).caught⟩
  exact ⟨ticket_seen,fun _ _ _ h => False.elim (range_nonatomic safe.2.2.2.2.2 h),
    fun _ _ _ hit mem => .inl (keep_owned (e := e) get (fun _ => id) _ _ _ hit mem)⟩

private theorem frame_seen {tid} (old : ConcGhost.Valid p types s env g)
    (get : s.threads.find? tid = some t) (look : g.threads.find? tid = some a)
    (done : t.completed = none) :
    WorldVisible s.heap a.frameWorld t.curView ∧ t.curView.le s.heap.maxView := by
  have th := (thread_at old (packLogExt_refl _) get look).2.2.1
  have body := th.body
  unfold ThreadBodyWf at body
  rw [done] at body
  obtain ⟨_,_,op⟩ := option_bind_some body.2.2.2.2.2.2
  exact ⟨(WorldVisible.factor op th.views.readable.toWorldVisible).1,
    View.trans th.views.current th.views.acquire⟩

private theorem deliver_cap {c : SchedChoice} {mmio ext limit op rest tail src dst k j xw yw}
    (choice : AdmissibleChoice p s c)
    (get : s.threads.find? c.tid = some t) (expr : t.expr = .step (.ghost op) next)
    (old : ConcGhost.Valid p types s env g)
    (look : g.threads.find? c.tid = some a) (edge : Verify.ghost env a.ctx op = some y)
    (act : Active p types s g g.log t a.toActivation) (fr : FrameRest g c.tid a rest)
    (runOp : ∀ ft, Conc.ghost p.wordWidth ft s {t with expr := next} op = some (s,{t with expr := next},.ghost))
    (take : a.ctx.take k = some (src,x)) (bind : x.bindC j dst = some y)
    (inOk : ordinary src) (outOk : ordinary dst)
    (closed : dst.closedIn a.ctx.names = true)
    (head : PCM.op xw tail = some a.frameWorld) (tl : Product p s g g.log t a x tail)
    (out : Delivery p s g b t a rest tail xw yw dst) :
    ∃ s' ev g', stepConc p types mmio ext limit s c = .ok s' ev ∧
      GhostStep p types s env g c s' g' ev := by
  obtain ⟨_,done,_⟩ := selected choice get
  have seen := (frame_seen old get look done).1
  have body := (thread_at old (packLogExt_refl _) get look).2.2.1.body
  unfold ThreadBodyWf at body
  rw [done] at body
  obtain ⟨_,_,⟨ft,find,trace,_⟩,_⟩ := body
  rw [expr] at trace
  obtain ⟨_,edge',agree,_⟩ := trace.step_inv
  cases Option.some.inj (edge'.symm.trans edge)
  have wx := Ctx.take_wf act.context take
  have ed := (EditOk.take take inOk).trans (EditOk.bind wx bind outOk)
  have caps := insert_cap (s := s) (g := {g with pools := b}) (t := t) (a := a)
    wx bind out.out (out.tr.caps out.tr.owned tl out.kept) out.head
  refine loan_step (rs := t.regs) (sl := s.heap.sliceInit) (ds := t.deps)
    choice get expr old look find edge (runOp ft) out.heap.sliceInitBound fr out.shift out.flow out.tr
    out.safe out.thread out.globalOp out.total out.heap ed.thread
    ⟨act.func,⟨_,find,agree⟩,ed.wf act.context,?_,?_,act.realizes,?_,caps,context_link caps,ed.stack act.stack⟩
    (out.ex.extend head out.head seen)
  · unfold Ctx.val
    rw [ed.vs,ed.names]; exact act.valsClosed
  · rw [ed.names]
    intro i u cap
    rcases from_bind wx bind cap with rfl | prior
    · exact closed
    exact act.capsClosed _ _ (from_take take prior)
  unfold Ctx.val
  rw [ed.vs]
  intro i u val
  obtain ⟨_,reg,sat,vis⟩ := act.regsSat _ _ val
  exact ⟨_,reg,out.tr.carry.val (fun _ _ _ => out.shift.prior) sat vis⟩

private theorem lend_uninit {c : SchedChoice} {mmio ext limit pc k j rest}
    (choice : AdmissibleChoice p s c)
    (get : s.threads.find? c.tid = some t) (expr : t.expr = .step (.ghost (.reclaimUninit pc k j)) next)
    (old : ConcGhost.Valid p types s env g)
    (look : g.threads.find? c.tid = some a)
    (edge : Verify.ghost env a.ctx (.reclaimUninit pc k j) = some y)
    (act : Active p types s g g.log t a.toActivation) (fr : FrameRest g c.tid a rest) :
    ∃ s' ev g', stepConc p types mmio ext limit s c = .ok s' ev ∧
      GhostStep p types s env g c s' g' ev := by
  obtain ⟨cap,auth,tail⟩ := option_bind_some edge
  cases cap <;> try cases tail
  rename_i pr perm mode
  cases perm <;> cases mode <;> try cases tail
  obtain ⟨⟨cap,x⟩,take,tail⟩ := option_bind_some tail
  cases cap <;> try cases tail
  rename_i ty cell l u perm
  cases perm <;> try cases tail
  obtain ⟨_,test,bind⟩ := option_bind_some tail
  cases of_decide_eq_true (passed test)
  obtain ⟨pid,pe,_,key,dyn,hit,rw,on,held⟩ := pool_auth act auth
  obtain ⟨_,_,hd,tl,op⟩ := extract_cap (s := s) (g := g) (t := t) (a := a) take act.resources
  cases hd with
  | flat den sat =>
    obtain ⟨⟨loc,lo,hi⟩,_,br,_,live,_⟩ := sat
    cases Option.some.inj ((uninit_world br).symm.trans den)
    have seen := (frame_seen old get look (selected choice get).2.1).1
    have read := (WorldVisible.factor op seen).1
    obtain ⟨_,⟨out⟩,_⟩ := deliver_rw (t := t) (m := .uninit) (slices := []) old fr hit rw on held key dyn
      br live op (.inl rfl) (byte_seen read (.inr rfl))
      ⟨.nil,(fun _ m => nomatch m),(fun _ m => nomatch m),fun _ _ _ m => nomatch m⟩
    refine deliver_cap choice get expr old look edge act fr (fun _ => rfl) take bind
      True.intro True.intro ?_ op tl out
    have cl := act.capsClosed _ _ (Ctx.take_inv take).1
    have pc := act.capsClosed _ _ auth
    simp only [CapTy.closedIn,Bool.and_eq_true] at pc cl ⊢
    exact ⟨⟨⟨pc.1,cl.1.1⟩,cl.1.2⟩,cl.2⟩

private def Deposited (p : Prog) (s : ConcState) (g : ConcGhost) (t : ThreadState) (a : ThreadGhost)
    (rest tail x : WorldPerm) (pid : Nat) (r : ByteRange) (u : ElemTy Nat) (cap : C) :=
  ∃ b y, Nonempty (Delivery p s g b t a rest tail x y cap) ∧
    PoolPtrBacked p s.heap b g.atoms g.log pid r u t.curView

private theorem dynamic_ne {i : Inst} {pr n} (key : i.poolId pr = some pid)
    (dyn : i.evalPoolRef pr = some (.var n)) : pid ≠ 0 := by
  rw [Inst.poolId,dyn] at key
  cases key
  exact Nat.succ_ne_zero _

private theorem rw_deposit {rest tail pr c l z n ty r u}
    (idx : index p = some env) (pk : packsOK env = true)
    (old : ConcGhost.Valid p types s env g) (fr : FrameRest g tid a rest)
    (get : g.pools.find? pid = some pe) (mode : pe.mode = .rw) (up : pe.alive = true)
    (auth : a.frameWorld.lookup (.poolCap pid) ≠ .empty)
    (key : a.inst.poolId pr = some pid) (dyn : a.inst.evalPoolRef pr = some (.var n))
    (sp : Span p s.heap.raw a.inst ty c l z r u) (copy : ty.isCopy p.schema p.packs = true)
    (elems : ElemRangeVisible p s.heap g.pools g.atoms g.log (OwnedEntry p s.heap g.pools g.atoms g.log)
      t.tid t.frameId t.curView false r u .empty)
    (head : PCM.op (r.world (.share .one)) tail = some a.frameWorld)
    (frameVis : WorldVisible s.heap a.frameWorld t.curView) (max : t.curView.le s.heap.maxView) :
    Deposited p s g t a rest tail (r.world (.share .one)) pid r u (.reclaim pr byte c l z .uninit) := by
  let slice : RwSlice := ⟨r,u,t.curView⟩
  have seen := byte_seen (WorldVisible.factor head frameVis).1 (.inl rfl)
  have ⟨blk,hit,alive,lo,hi⟩ := sp.2.2.1
  have block : r.lo < r.hi → blk.isStatic = false := by
    intro lt
    have heap := (old.heap _ (packLogExt_refl _) old.history).heap
    have sub := Factor.trans ⟨_,head⟩ (Factor.trans ⟨_,fr.frame⟩ ⟨_,old.separated.total⟩)
    have slot := full_outer sub (Nat.le_refl _) lt
    obtain ⟨_,find,_,_,st⟩ := heap.slots _ _ (by rw [slot]; intro h; cases h)
    cases Option.some.inj (hit.symm.trans find)
    cases eq : blk.isStatic with
    | false => rfl
    | true => cases slot.symm.trans (st eq)
  have le : t.curView.le (pe.lastWriteView.join t.curView) := View.right _ _
  have init := fun j f => (range_reader idx pk elems j f).map_R le
    (fun _ x => OwnedEntry.mono x le)
  have stocked : Stocked p s.heap g.pools g.atoms g.log pe r [slice] := by
    refine ⟨.cons (fun _ m => nomatch m) .nil,?_,?_,?_⟩
    · intro a m; cases m with
      | head => exact fun _ _ h => h
      | tail _ bad => cases bad
    · intro a m loc i cov
      cases m with
      | head =>
        obtain ⟨rfl,ll,hh⟩ := cov
        exact (seen.mono le).caught _ ll hh
      | tail _ bad => cases bad
    intro w sub a m
    cases m with
    | head =>
      exact ⟨max,⟨_,hit,block⟩,(ElemTy.isCopy_resolveElem _ _ sp.2.1).trans copy,
        fun _ ll hh => full_outer sub ll hh,init⟩
    | tail _ bad => cases bad
  obtain ⟨w,⟨out⟩,part⟩ := deliver_rw old fr get mode up auth key dyn sp.1 sp.2.2.1 head (.inr rfl) seen stocked
  let e := stock pe w [slice]
  have nk := dynamic_ne key dyn
  refine ⟨_,_,⟨out⟩,⟨⟨_,hit,alive,lo,hi,(fun eq => False.elim (nk eq)),fun _ _ _ => block⟩,
    (fun eq => False.elim (nk eq)),?_⟩⟩
  intro _ find _
  cases Option.some.inj ((update_at get e).symm.trans find)
  rw [show e.mode = .rw from mode]
  exact ⟨fun _ ll hh => full_outer part ll hh,fun _ => ⟨slice,.head _,.refl⟩,
    out.tr.range out.tr.owned (init 0 0) out.tr.unit,seen.mono le⟩

private theorem finish_deposit {c : SchedChoice} {mmio ext limit rest tail xw pc ptr dst k j cap}
    {pr ty cell l z m r u n ctx}
    (choice : AdmissibleChoice p s c)
    (get : s.threads.find? c.tid = some t)
    (expr : t.expr = .step (.ghost (.deposit dst pc ptr k j)) next)
    (old : ConcGhost.Valid p types s env g)
    (look : g.threads.find? c.tid = some a)
    (edge : Verify.ghost env a.ctx (.deposit dst pc ptr k j) = some y)
    (act : Active p types s g g.log t a.toActivation) (fr : FrameRest g c.tid a rest)
    (key : a.inst.poolId pr = some pid) (dyn : a.inst.evalPoolRef pr = some (.var n))
    (pool : a.ctx.names.closedPoolRef pr = true)
    (take : a.ctx.take k = some (.mem ty cell l z m,x))
    (source : x.val ptr = some (.ptr ty (.cell cell) l z))
    (bindV : x.bindV dst (.ptr ty (.pool pr) l z) = some ctx)
    (bind : ctx.bindC j cap = some y) (ord : ordinary cap) (closed : cap.closedIn a.ctx.names = true)
    (sp : Span p s.heap.raw a.inst ty cell l z r u)
    (head : PCM.op xw tail = some a.frameWorld) (tl : Product p s g g.log t a x tail)
    (res : Deposited p s g t a rest tail xw pid r u cap) :
    ∃ s' ev g', stepConc p types mmio ext limit s c = .ok s' ev ∧
      GhostStep p types s env g c s' g' ev := by
  obtain ⟨b,_,⟨out⟩,back⟩ := res
  obtain ⟨_,done,_⟩ := selected choice get
  obtain ⟨seen,max⟩ := frame_seen old get look done
  have body := (thread_at old (packLogExt_refl _) get look).2.2.1.body
  unfold ThreadBodyWf at body
  rw [done] at body
  obtain ⟨_,_,⟨ft,find,trace,_⟩,_⟩ := body
  rw [expr] at trace
  obtain ⟨_,edge',agree,_⟩ := trace.step_inv
  cases Option.some.inj (edge'.symm.trans edge)
  have cut := EditOk.take take True.intro
  unfold Ctx.val at source
  rw [cut.vs] at source
  obtain ⟨both,ends⟩ := (Bool.and_eq_true _ _).mp (act.valsClosed _ _ source)
  have valid : ValTy.closedIn a.ctx.names (.ptr ty (.pool pr) l z) = true :=
    (Bool.and_eq_true _ _).mpr ⟨(Bool.and_eq_true _ _).mpr ⟨((Bool.and_eq_true _ _).mp both).1,pool⟩,ends⟩
  have wx := cut.wf act.context
  have wc := Ctx.bindV_wf wx bindV (by rw [cut.names]; exact valid)
  have ed := EditOk.bind wc bind ord
  obtain ⟨_,_,vEq⟩ := option_bind_some bindV
  cases vEq
  have caps := insert_cap (s := s) (g := {g with pools := b}) (t := t) (a := a)
    wc bind out.out (out.tr.caps out.tr.owned tl out.kept) out.head
  obtain ⟨value,reg,sat,_⟩ := act.regsSat _ _ source
  cases value <;> try contradiction
  rename_i loc off _
  obtain ⟨blk,stop,al,sz,hit,owner,left,right,geom⟩ := sat
  obtain ⟨cellId,low,high⟩ := byteRange_inv sp.1
  have cellEq : a.inst.evalNom .cell cell = some loc := by rw [← found_loc hit]; exact owner
  cases Option.some.inj (cellId.symm.trans cellEq)
  cases Option.some.inj (low.symm.trans left)
  cases Option.some.inj (high.symm.trans right)
  let ds := t.deps.set dst (t.deps.get ptr) (t.deps.get_le ptr)
  have edit : ThreadEdit a y a.inst :=
    ⟨(ScopeStep.same cut.vs cut.names).trans ((ScopeStep.bind bindV).trans (.same ed.vs ed.names)),
      ed.joins.trans cut.joins,ed.loop.trans cut.loop,
      fun _ _ _ _ h => ⟨cut.old _ _ (ed.old _ _ h id) id,rfl⟩⟩
  refine loan_step (rs := t.regs.insert dst (.ptr r.loc r.lo)) (sl := s.heap.sliceInit) (ds := ds)
    choice get expr old look find edge ?_ out.heap.sliceInitBound fr out.shift out.flow out.tr out.safe out.thread
    out.globalOp out.total out.heap edit
    ⟨act.func,⟨_,find,agree⟩,ed.wf wc,?_,?_,act.realizes,?_,caps,context_link caps,
      ed.stack (cut.stack act.stack)⟩ (out.ex.extend head out.head seen)
  · have read : ThreadState.ptr {t with expr := next} ptr = some (r.loc,r.lo) := by
      change t.ptr _ = _
      rw [ThreadState.ptr,reg]; rfl
    rw [Conc.ghost,read,Option.bind_eq_bind,Option.bind_some]
    dsimp only
    rw [cast_move reg]
    rfl
  · intro j v val
    unfold Ctx.val at val
    rw [ed.vs] at val
    rw [ed.names]
    change ValTy.closedIn x.names v = _
    rw [cut.names]
    by_cases eq : j = dst
    · subst j; cases Option.some.inj ((Ctx.bindV_val_same bindV).symm.trans val); exact valid
    have prior := (Ctx.bindV_val_ne bindV eq).symm.trans val
    unfold Ctx.val at prior
    rw [cut.vs] at prior
    exact act.valsClosed _ _ prior
  · intro j v h
    rw [ed.names]
    change CapTy.closedIn x.names v = _
    rw [cut.names]
    rcases from_bind wc bind h with rfl | prior
    · exact closed
    exact act.capsClosed _ _ (from_take take prior)
  intro j v val
  unfold Ctx.val at val
  rw [ed.vs] at val
  by_cases eq : j = dst
  · subst j
    cases Option.some.inj ((Ctx.bindV_val_same bindV).symm.trans val)
    refine ⟨_,SortedMap.find?_insert_same ..,⟨_,_,_,_,hit,?_,low,high,geom⟩,
      _,_,_,key,low,high,sp.2.1,fun _ => back⟩
    change (match a.inst.evalPoolRef pr with
      | some .static => blk.isStatic = true | some (.var _) => True | none => False)
    rw [dyn]; trivial
  have prior := (Ctx.bindV_val_ne bindV eq).symm.trans val
  unfold Ctx.val at prior
  rw [cut.vs] at prior
  obtain ⟨_,get,sat,vis⟩ := act.regsSat _ _ prior
  refine ⟨_,(SortedMap.find?_insert_ne _ _ eq).trans get,?_⟩
  dsimp only [ds]
  rw [dep_ne _ eq]
  exact out.tr.carry.val (fun _ _ _ => out.shift.prior) sat vis

private theorem freeze_range {r u}
    (vis : ElemRangeVisible p h b atoms log R tid frame v true r u w) :
    ∃ es : List RoOwnedElem, (∀ e ∈ es, e.range.lo < e.range.hi ∧ e.initView = v) ∧
      ∀ pe : PoolEntry, (∀ e ∈ es, e ∈ pe.roOwned) →
        RoOwnedRange p h b atoms log R tid frame v pe r u es w := by
  apply ElemRangeVisible.rec
    (motive_1 := fun _ _ _ _ _ _ => True) (motive_2 := fun _ _ _ _ _ _ _ => True)
    (motive_3 := fun ex r u w _ => ex = true →
      ∃ es : List RoOwnedElem, (∀ e ∈ es, e.range.lo < e.range.hi ∧ e.initView = v) ∧
        ∀ pe : PoolEntry, (∀ e ∈ es, e ∈ pe.roOwned) →
          RoOwnedRange p h b atoms log R tid frame v pe r u es w)
    (motive_4 := fun _ _ _ _ _ _ => True) (motive_5 := fun _ _ _ _ => True)
    (motive_6 := fun _ _ _ _ => True)
    _ _ _ _ _ (fun _ => ⟨[],(fun _ m => nomatch m),fun _ _ => .nil⟩) _
    _ _ _ _ _ _ _ _ _ _ vis rfl
  all_goals try (intros; exact True.intro)
  intro ex l off hi u sz x y z size pos elem _ op _ ih eq
  subst ex
  obtain ⟨es,ok,rr⟩ := ih rfl
  refine ⟨⟨⟨l,off,off+sz⟩,x,v⟩ :: es,?_,?_⟩
  · intro e m
    cases m with
    | head => exact ⟨Nat.lt_add_of_pos_right pos,rfl⟩
    | tail _ mem => exact ok e mem
  intro pe sub
  exact .cons size pos (sub _ (.head _)) rfl (View.refl _) elem
    (rr pe (fun _ m => sub _ (.tail _ m))) op

private theorem freeze_transfer {r u es keep}
    (tr : Transfer p h h b b' atoms atoms log keep)
    (rr : RoOwnedRange p h b atoms log (OwnedEntry p h b atoms log) tid frame v pe r u es w)
    (ok : keep w) :
    RoOwnedRange p h b' atoms log (OwnedEntry p h b' atoms log) tid frame v pe r u es w := by
  induction es generalizing w r with
  | nil => cases rr; exact .nil
  | cons e es ih =>
    cases rr with
    | cons size pos mem range view elem tail op =>
      have single := ElemRangeVisible.cons size pos elem .nil (PCM.op_unit_right _)
      exact .cons size pos mem range view
        (singleton_vis (tr.range tr.owned single (tr.part op ok).1) size pos)
        (ih tail (tr.part op ok).2) op

private theorem lookup_key {k} (used : w.lookup k ≠ .empty) : ∃ v, (k,v) ∈ w.entries := by
  change SortedFinMap.lookupList w.entries k ≠ .empty at used
  generalize w.entries = xs at used ⊢
  induction xs with
  | nil => exact False.elim (used rfl)
  | cons x xs ih =>
    rw [SortedFinMap.lookupList] at used
    split at used
    · obtain ⟨_,m⟩ := ih used
      exact ⟨_,.tail _ m⟩
    split at used
    · exact False.elim (used rfl)
    rename_i a b
    have eq := LinOrd.eq_of_not_lt_of_not_lt a b
    cases x
    dsimp only at eq
    subst k
    exact ⟨_,.head _⟩

private theorem freeze_names (es : List RoOwnedElem) :
    ∃ ns : List Nat, ∀ k, k ∈ ns ↔ ∃ e ∈ es, (e.world.lookup (.poolCap k)).isReadable = true := by
  have one (w : WorldPerm) :
      ∃ ns : List Nat, ∀ k, k ∈ ns ↔ (w.lookup (.poolCap k)).isReadable = true := by
    let name (x : Key × Perm) := match x.1 with | .poolCap k => k | _ => 0
    refine ⟨(w.entries.map name).filter (fun k => (w.lookup (.poolCap k)).isReadable),?_⟩
    intro k
    rw [List.mem_filter]
    refine ⟨And.right,fun rd => ⟨?_,rd⟩⟩
    obtain ⟨v,m⟩ := lookup_key (show w.lookup (.poolCap k) ≠ .empty from
      fun eq => by rw [eq] at rd; cases rd)
    exact in_map name m
  induction es with
  | nil => exact ⟨[],fun _ => ⟨(fun m => nomatch m),fun ⟨_,m,_⟩ => nomatch m⟩⟩
  | cons e es ih =>
    obtain ⟨head,hd⟩ := one e.world
    obtain ⟨tail,tl⟩ := ih
    refine ⟨head ++ tail,fun k => ?_⟩
    rw [List.mem_append,hd,tl]
    constructor
    · rintro (rd | ⟨_,m,rd⟩)
      · exact ⟨_,.head _,rd⟩
      exact ⟨_,.tail _ m,rd⟩
    rintro ⟨a,m,rd⟩
    cases m with
    | head => exact .inl rd
    | tail _ m => exact .inr ⟨_,m,rd⟩

private theorem product_atomic {es : List RoOwnedElem} {k d obj}
    (prod : worldProduct (es.map RoOwnedElem.world) = some w) (slot : w.lookup k = .atomic d obj) :
    ∃ e ∈ es, ∃ d', e.world.lookup k = .atomic d' obj := by
  induction es generalizing w d with
  | nil => cases prod; cases slot
  | cons e es ih =>
    obtain ⟨_,rest,join⟩ := option_bind_some prod
    rcases atomic_origin join slot with head | ⟨_,tail⟩
    · exact ⟨_,.head _,head⟩
    obtain ⟨_,m,rd⟩ := ih rest tail
    exact ⟨_,.tail _ m,rd⟩

private def freeze (pe : PoolEntry) (w : WorldPerm) (es : List RoOwnedElem) (ns : List Nat) :=
  {pe with roOuter := w,roOwned := es ++ pe.roOwned,frozenCaps := ns ++ pe.frozenCaps}

private structure Cold (r : ByteRange) (m : Perm) (v : View) (es : List RoOwnedElem)
    (inner : WorldPerm) : Prop where
  prod : worldProduct (es.map RoOwnedElem.world) = some inner
  disjoint : es.Pairwise (fun a b => a.range.loc ≠ b.range.loc ∨
    a.range.hi ≤ b.range.lo ∨ b.range.hi ≤ a.range.lo)
  properties : ∀ a ∈ es, m = .share .one ∧ a.range.loc = r.loc ∧ r.lo ≤ a.range.lo ∧
    a.range.lo < a.range.hi ∧ a.range.hi ≤ r.hi ∧ a.initView = v

private theorem read_op {x y z : Perm} (op : PCM.op x y = some z) (read : x.isReadable = true) :
    z.isReadable = true := by
  cases x <;> try cases read
  · obtain ⟨_,rfl⟩ := perm_op_share_left op; rfl
  rw [perm_op_imm_left op]; rfl

private theorem keep_ro {sync m es ns x load old total} {r : ByteRange}
    (mode : pe.mode = .ro sync) (prior : worldProduct pe.worlds = some old)
    (extra : PCM.op (r.world m) pe.roOuter = some x)
    (all : worldProduct (freeze pe x es ns).worlds = some total)
    (op : PCM.op load old = some total) :
    Related pe (freeze pe x es ns) := by
  refine ⟨rfl,rfl,rfl,fun _ => List.mem_append_right _,fun _ _ => id,fun _ _ => id,?_,?_⟩
  · intro _ _ prod
    cases Option.some.inj (prior.symm.trans prod)
    exact ⟨_,all,Factor.right op⟩
  intro _ l i rd
  rw [PoolEntry.worlds,mode] at rd
  rw [PoolEntry.worlds,show (freeze pe x es ns).mode = .ro sync from mode]
  obtain ⟨_,mem,read⟩ := rd
  cases mem with
  | head =>
    exact ⟨_,.head _,read_op (SortedFinMap.op_lookup ((PCM.op_comm _ _).trans extra) _) read⟩
  | tail _ mem =>
    refine ⟨_,.tail _ ?_,read⟩
    rw [freeze,List.map_append]
    exact List.mem_append_right _ mem

private theorem frozen_ok {sync es inner} {ns : List Nat} {r : ByteRange} {m : Perm} {gw' : WorldPerm}
    (loan : LoanOk p h b atoms log gw pid pe) (mode : pe.mode = .ro sync) (up : pe.alive = true)
    (ok : h.Consistent ww) (seen : WorldVisible h inner v) (max : v.le h.maxView)
    (rd : m.isReadable = true) (cold : Cold r m v es inner)
    (names : ∀ k, k ∈ ns ↔ ∃ e ∈ es, (e.world.lookup (.poolCap k)).isReadable = true)
    (add : PCM.op (r.world m) pe.roOuter = some w)
    (tk : ∀ l i, PCM.op ((r.world m).lookup (.slot l i)) (gw.lookup (.reclaim pid l i)) =
      some (gw'.lookup (.reclaim pid l i))) :
    LoanOk p h b atoms log gw' pid (freeze pe w es ns) ∧ ApartFromOwned pe r := by
  have entries := loan.entry
  have tokens := loan.tickets
  rw [EntryOk,mode] at entries
  rw [PoolEntry.Tickets,mode] at tokens
  have apart : ApartFromOwned pe r := by
    intro e mem i lo hi same
    rcases Nat.lt_or_ge i e.range.lo with lt | le
    · exact .inl lt
    rcases (Nat.lt_or_ge i e.range.hi).symm with ge | lt
    · exact .inr ge
    have old := (entries.2.2.2.1 e mem).2.2.1 i le lt
    rw [same] at old
    have eq := SortedFinMap.op_lookup ((PCM.op_comm _ _).trans add) (.slot r.loc i)
    rw [old,occupied lo hi] at eq
    have zero : m = .empty := Perm.exclusive_share_one _ _ eq
    rw [zero] at rd; cases rd
  refine ⟨⟨?_,(fun m => by cases mode.symm.trans m),?_,?_⟩,apart⟩
  · rw [PoolEntry.Tickets,show (freeze pe w es ns).mode = .ro sync from mode]
    constructor
    · intro k used
      change w.lookup k ≠ .empty at used
      by_cases zero : (r.world m).lookup k = .empty
      · rw [same_key add zero] at used
        obtain ⟨_,_,eq,vis⟩ := tokens.1 _ used
        exact ⟨_,_,eq,by change (w.lookup k).isReadable = _; rw [same_key add zero]; exact vis⟩
      obtain ⟨_,lo,hi,rfl⟩ := within_range zero
      exact ⟨_,_,rfl,read_op (SortedFinMap.op_lookup add _) (by rw [occupied lo hi]; exact rd)⟩
    intro l i
    have eq := tk l i
    rw [tokens.2] at eq
    exact Option.some.inj (eq.symm.trans (SortedFinMap.op_lookup add _))
  · intro _ _ e mem
    rcases List.mem_append.mp mem with new | old
    · have eq := (cold.properties e new).2.2.2.2.2
      rw [eq]
      obtain ⟨_,op⟩ := product_member (in_map RoOwnedElem.world new) cold.prod
      exact ⟨max,seen_bytes (WorldVisible.factor op seen).1 ok⟩
    exact loan.frozen sync mode e old
  rw [EntryOk,show (freeze pe w es ns).mode = .ro sync from mode]
  refine ⟨entries.1,entries.2.1,pair_append cold.disjoint entries.2.2.1 ?_,?_,?_⟩
  · intro e new a prior
    obtain ⟨_,loc,lo,pos,hi,_⟩ := cold.properties _ new
    by_cases ne : e.range.loc = a.range.loc
    · right
      have same := ne.symm.trans loc
      rcases apart a prior e.range.lo lo (Nat.lt_of_lt_of_le pos hi) same with lt | le
      · rcases (Nat.lt_or_ge a.range.lo e.range.hi).symm with le | lt'
        · exact .inl le
        have nonempty := (entries.2.2.2.1 a prior).1
        rcases apart a prior a.range.lo (Nat.le_trans lo (Nat.le_of_lt lt))
          (Nat.lt_of_lt_of_le lt' hi) same with bad | bad
        · exact False.elim (Nat.lt_irrefl _ bad)
        exact False.elim (Nat.not_lt_of_ge bad nonempty)
      exact .inr le
    exact .inl ne
  · intro e mem
    rcases List.mem_append.mp mem with new | old
    · obtain ⟨rfl,loc,lo,pos,hi,init⟩ := cold.properties e new
      refine ⟨pos,init.symm ▸ max,?_,fun k read => List.mem_append_left _ ((names k).mpr ⟨_,new,read⟩)⟩
      intro i a b
      rw [loc]
      exact full_outer ⟨_,add⟩ (Nat.le_trans lo a) (Nat.lt_of_lt_of_le b hi)
    obtain ⟨pos,bound,full,fr⟩ := entries.2.2.2.1 e old
    exact ⟨pos,bound,fun _ a b => keep_full add (full _ a b),fun _ h => List.mem_append_right _ (fr _ h)⟩
  intro _ k mem
  rcases List.mem_append.mp mem with new | old
  · obtain ⟨_,m,h⟩ := (names _).mp new
    exact ⟨_,List.mem_append_left _ m,h⟩
  obtain ⟨_,m,h⟩ := entries.2.2.2.2 up k old
  exact ⟨_,List.mem_append_right _ m,h⟩

private theorem ro_result_deposit {rest tail pr c l z n ty r u sync q es inner x} {m : Perm}
    (idx : index p = some env) (pk : packsOK env = true)
    (old : ConcGhost.Valid p types s env g) (fr : FrameRest g tid a rest)
    (get : g.pools.find? pid = some pe) (mode : pe.mode = .ro sync) (up : pe.alive = true)
    (auth : a.frameWorld.lookup (.poolCap pid) ≠ .empty)
    (key : a.inst.poolId pr = some pid) (dyn : a.inst.evalPoolRef pr = some (.var n))
    (sp : Span p s.heap.raw a.inst ty c l z r u)
    (elems : ElemRangeVisible p s.heap g.pools g.atoms g.log (OwnedEntry p s.heap g.pools g.atoms g.log)
      t.tid t.frameId t.curView false r u inner)
    (empty : ty.isCopy p.schema p.packs = true → inner = .empty)
    (head : PCM.op x tail = some a.frameWorld)
    (frameVis : WorldVisible s.heap a.frameWorld t.curView) (max : t.curView.le s.heap.maxView)
    (rd : m.isReadable = true) (eval : r.lo < r.hi → a.inst.readMode q = some m)
    (cold : Cold r m t.curView es inner)
    (combine : PCM.op (r.world m) inner = some x)
    (receipt : ∀ b' e, Transfer p s.heap s.heap g.pools b' g.atoms g.atoms g.log
        (fun w => Factor w g.globalWorld) → b'.find? pid = some e → e.mode = .ro sync →
        (∀ a ∈ es, a ∈ e.roOwned) → (es = [] → ApartFromOwned e r) →
        Factor inner g.globalWorld → RangeVisible s.heap r t.curView → WorldVisible s.heap inner t.curView →
        denoteFlatCap p.wordWidth a.inst t.tid t.frameId (.reclaim pr ty c l z (.read q)) = some (ticket pid r m) →
        Resource p s {g with pools := b'} g.log t a (.reclaim pr ty c l z (.read q)) (ticket pid r m)) :
    ∃ b, ∃ out : Delivery p s g b t a rest tail x (ticket pid r m) (.reclaim pr ty c l z (.read q)),
      out.base = g.globalWorld ∧ (∃ e, b.find? pid = some e ∧ e.mode = .ro sync ∧ e.alive = true ∧
        (∀ a ∈ es, a ∈ e.roOwned) ∧ (es = [] → ApartFromOwned e r)) ∧
      FrozenWorld b pid inner ∧ PoolPtrBacked p s.heap b g.atoms g.log pid r u t.curView := by
  have heap := old.heap _ (packLogExt_refl _) old.history
  have tab := loan_prior heap.loans get
  have tk := tab.tickets
  rw [PoolEntry.Tickets,mode] at tk
  have thread := Factor.trans ⟨_,head⟩ ⟨_,fr.frame⟩
  have part := thread.trans ⟨_,old.separated.total⟩
  have outer := Factor.trans ⟨_,combine⟩ part
  have hidden := (Factor.right combine).trans part
  obtain ⟨bytes,wv⟩ := WorldVisible.factor combine (WorldVisible.factor head frameVis).1
  have seen := byte_seen bytes (.inl rd)
  obtain ⟨_,prod,sub⟩ := pool_factor old.separated.pools get
  have raw := prod
  rw [PoolEntry.worlds,mode,worldProduct] at raw
  obtain ⟨_,prior,op⟩ := option_bind_some raw
  have compat : ∃ z, PCM.op (r.world m) pe.roOuter = some z := by
    obtain ⟨_,left⟩ := Factor.trans ⟨_,combine⟩ thread
    obtain ⟨_,right⟩ := Factor.trans ⟨_,op⟩ sub
    obtain ⟨_,_,join,_⟩ := regroup left right old.separated.total
    exact ⟨_,join⟩
  obtain ⟨_,join⟩ := compat
  obtain ⟨_,before,⟨pay⟩⟩ := fund (r := r) (m := m) old.separated fr get head
    (fun _ => .same) (PCM.fpu_refl _) (fun _ _ => rfl) (fun i lo hi => by
      have eq := SortedFinMap.op_lookup join (.slot r.loc i)
      rw [occupied lo hi] at eq
      rw [tk.2]
      exact ⟨_,eq⟩)
  cases Option.some.inj (prod.symm.trans before)
  obtain ⟨w,_,add,innerOp,rebuild⟩ := regroup combine op pay.poolOp
  obtain ⟨ns,names⟩ := freeze_names es
  let e := freeze pe w es ns
  have prod' : worldProduct e.worlds = some pay.added := by
    have group := (product_append _ _).mpr ⟨_,_,cold.prod,prior,innerOp⟩
    rw [PoolEntry.worlds,show e.mode = .ro sync from mode,worldProduct]
    unfold e freeze
    dsimp only
    rw [List.map_append,group]; exact rebuild
  have rel := keep_ro mode prod add prod' pay.poolOp
  obtain ⟨result,apart⟩ := frozen_ok tab mode up heap.consistent wv max rd cold names add pay.tickets
  have sh := shift_update get rel
  have stable : Retained g.globalWorld g.pools (checkOut g.pools pid e) := by
    apply retained_at get
    intro l i owed a loc lo hi
    refine ⟨List.mem_append_right _,fun mem => ?_⟩
    rcases List.mem_append.mp mem with new | prev
    · obtain ⟨rfl,same,left,_,right,_⟩ := cold.properties _ new
      rw [← loc,same] at owed
      exact False.elim (owed (no_ticket old.separated get tab.tickets (Factor.trans ⟨_,combine⟩ thread)
        Perm.exclusive_share_one i (Nat.le_trans left lo) (Nat.lt_of_lt_of_le hi right)))
    exact prev
  have tr := sh.lend heap.loans old.separated.pools (Factor.right old.separated.total) stable
  have ok := change_heap heap get sh tr pay.change result (ticket_paid (h := s.heap) heap.heap
    outer (fun eq => by rw [eq] at rd; cases rd) id pay.tickets)
  have find := update_at get e
  have mem : ∀ a ∈ es, a ∈ e.roOwned := fun _ => List.mem_append_left _
  have ⟨blk,hit,live,le,hi⟩ := sp.2.2.1
  have token := receipt _ _ tr find mode mem (fun nil => by
    change ApartFromOwned (freeze pe w es ns) r
    rw [nil]; exact apart) hidden seen wv (issue key sp.1 le eval)
  have ex : Exchange s.heap g.pools (checkOut g.pools pid e) x (ticket pid r m) t.curView := by
    refine ⟨ticket_seen,?_,fun _ _ _ hit member => .inl
      (keep_owned (e := e) get (fun _ => List.mem_append_right _) _ _ _ hit member)⟩
    intro k d obj slot
    rcases atomic_origin combine slot with ⟨_,bad⟩ | ⟨_,slot'⟩
    · exact False.elim (range_nonatomic (.inl rd) bad)
    obtain ⟨_,m,_,atE⟩ := product_atomic cold.prod slot'
    exact .inr ⟨_,_,_,_,find,mem _ m,atE,by rw [(cold.properties _ m).2.2.2.2.2]; exact View.refl _⟩
  have threadG : Factor g.threadWorld g.globalWorld := ⟨_,old.separated.total⟩
  have nz := dynamic_ne key dyn
  obtain ⟨_,factor⟩ := (Factor.right combine).trans (show Factor x pay.added from ⟨_,pay.poolOp⟩)
  refine ⟨_,⟨_,_,_,_,_,sh,tr,(Factor.right fr.frame).trans threadG,
    (Factor.right head).trans (Factor.trans ⟨_,fr.frame⟩ threadG),pay.frameOp,pay.threadOp,
    pay.globalOp,pay.total e prod',ok,token,ex,
    lend_flow get up (show e.alive = true from up) auth head
      (NoHandles.join combine slots_clear (range_clear idx pk elems))
      (fun _ => .same) (fun h => h) prod pay prod'⟩,rfl,
    ⟨_,find,mode,up,mem,fun nil => by
      change ApartFromOwned (freeze pe w es ns) r
      rw [nil]; exact apart⟩,⟨_,_,_,_,_,.refl _,find,up,mode,prod',factor⟩,⟨⟨_,hit,live,le,hi,(fun eq => False.elim (nz eq)),?_⟩,
    (fun eq => False.elim (nz eq)),?_⟩⟩
  · intro _ lookup rw
    cases Option.some.inj (find.symm.trans lookup)
    cases mode.symm.trans rw
  intro _ lookup _
  cases Option.some.inj (find.symm.trans lookup)
  rw [show e.mode = .ro sync from mode]
  refine ⟨⟨_,tr.range tr.owned (range_reader idx pk elems 0 0) hidden,
    fun cp => empty ((ElemTy.isCopy_resolveElem _ _ sp.2.1).symm.trans cp),
    ⟨_,_,_,_,_,.refl _,find,up,mode,prod',factor⟩,wv⟩,?_,seen⟩
  intro i lo hi
  refine .inr ⟨_,_,.refl _,find,up,.inr ⟨w,?_,read_op (SortedFinMap.op_lookup add _) ?_⟩⟩
  · rw [PoolEntry.worlds,show e.mode = .ro sync from mode]; exact .head _
  rw [occupied lo hi]; exact rd

private theorem ro_deposit {rest tail pr c l z n ty r u sync q es inner x} {m : Perm}
    (idx : index p = some env) (pk : packsOK env = true)
    (old : ConcGhost.Valid p types s env g) (fr : FrameRest g tid a rest)
    (get : g.pools.find? pid = some pe) (mode : pe.mode = .ro sync) (up : pe.alive = true)
    (auth : a.frameWorld.lookup (.poolCap pid) ≠ .empty)
    (key : a.inst.poolId pr = some pid) (dyn : a.inst.evalPoolRef pr = some (.var n))
    (sp : Span p s.heap.raw a.inst ty c l z r u)
    (elems : ElemRangeVisible p s.heap g.pools g.atoms g.log (OwnedEntry p s.heap g.pools g.atoms g.log)
      t.tid t.frameId t.curView false r u inner)
    (empty : ty.isCopy p.schema p.packs = true → inner = .empty)
    (head : PCM.op x tail = some a.frameWorld)
    (frameVis : WorldVisible s.heap a.frameWorld t.curView) (max : t.curView.le s.heap.maxView)
    (rd : m.isReadable = true) (eval : r.lo < r.hi → a.inst.readMode q = some m)
    (cold : Cold r m t.curView es inner)
    (combine : PCM.op (r.world m) inner = some x)
    (receipt : ∀ b' e, Transfer p s.heap s.heap g.pools b' g.atoms g.atoms g.log
        (fun w => Factor w g.globalWorld) → b'.find? pid = some e → e.mode = .ro sync →
        (∀ a ∈ es, a ∈ e.roOwned) → (es = [] → ApartFromOwned e r) →
        Factor inner g.globalWorld → RangeVisible s.heap r t.curView → WorldVisible s.heap inner t.curView →
        denoteFlatCap p.wordWidth a.inst t.tid t.frameId (.reclaim pr ty c l z (.read q)) = some (ticket pid r m) →
        Resource p s {g with pools := b'} g.log t a (.reclaim pr ty c l z (.read q)) (ticket pid r m)) :
    Deposited p s g t a rest tail x pid r u (.reclaim pr ty c l z (.read q)) := by
  obtain ⟨_,out,_,_,_,back⟩ := ro_result_deposit idx pk old fr get mode up auth key dyn sp elems empty
    head frameVis max rd eval cold combine receipt
  exact ⟨_,_,⟨out⟩,back⟩

private theorem read_rep {i : Inst} {r : ByteRange} {q} (rd : r.readWorld i q = some w) :
    ∃ m : Perm, m.isReadable = true ∧ (r.lo < r.hi → i.readMode q = some m) ∧ r.world m = w := by
  unfold ByteRange.readWorld at rd
  split at rd
  · rename_i eq
    cases rd
    refine ⟨.imm,rfl,fun lt => False.elim (Nat.ne_of_lt lt (Nat.beq_eq.mp eq)),?_⟩
    rw [ByteRange.world,slotRange,Nat.beq_eq.mp eq,WorldPerm.slotRange_empty]
  obtain ⟨_,mode,rfl⟩ := unmap rd
  refine ⟨_,?_,fun _ => mode,rfl⟩
  cases q with
  | imm => cases mode; rfl
  | share => obtain ⟨_,_,rfl⟩ := unmap mode; rfl

private theorem ro_send {rest tail pr c l z n ty sync q}
    (idx : index p = some env) (pk : packsOK env = true)
    (old : ConcGhost.Valid p types s env g) (fr : FrameRest g tid a rest)
    (get : g.pools.find? pid = some pe) (mode : pe.mode = .ro sync) (up : pe.alive = true)
    (auth : a.frameWorld.lookup (.poolCap pid) ≠ .empty)
    (key : a.inst.poolId pr = some pid) (dyn : a.inst.evalPoolRef pr = some (.var n))
    (src : Resource p s g g.log t a (.mem ty c l z (.read q)) w)
    (head : PCM.op w tail = some a.frameWorld)
    (frameVis : WorldVisible s.heap a.frameWorld t.curView) (max : t.curView.le s.heap.maxView) :
    ∃ r u, Span p s.heap.raw a.inst ty c l z r u ∧
      Deposited p s g t a rest tail w pid r u (.reclaim pr ty c l z (.read q)) := by
  cases src with
  | flat _ bad => cases bad
  | copy sp copy read elems =>
    obtain ⟨m,rd,eval,rfl⟩ := read_rep read
    refine ⟨_,_,sp,ro_deposit (es := []) idx pk old fr get mode up auth key dyn sp elems (fun _ => rfl)
      head frameVis max rd eval ⟨rfl,.nil,fun _ m => nomatch m⟩ (PCM.op_unit_right _) ?_⟩
    intro b e tr hit ro _ apart _ seen _ den
    exact .reclaimCopy den key hit ro sp copy (tr.range tr.owned elems tr.unit) seen (apart rfl)
  | own sp lin elems combine =>
    obtain ⟨es,ok,rr⟩ := freeze_range elems
    have range := rr {mode := .ro sync,roOwned := es} (fun _ => id)
    refine ⟨_,_,sp,ro_deposit (es := es) idx pk old fr get mode up auth key dyn sp elems.weaken_exact
      (fun cp => by cases cp.symm.trans lin) head frameVis max rfl (fun _ => rfl)
      ⟨range.worldProduct,?_,?_⟩ combine ?_⟩
    · have disj := range.pairwise
      exact disj.imp (fun h => Or.inr h)
    · intro e mem
      obtain ⟨_,loc,lo,hi,_⟩ := range.bounds e mem
      exact ⟨rfl,loc,lo,(ok e mem).1,hi,(ok e mem).2⟩
    intro b e tr hit ro sub _ keep seen wv den
    exact .reclaimOwn den key hit ro sp lin (freeze_transfer tr (rr e sub) keep) seen wv

private theorem deposit_step {c : SchedChoice} {mmio ext limit pc ptr d k j rest}
    (wf : ConcStateWf p types s) (choice : AdmissibleChoice p s c)
    (get : s.threads.find? c.tid = some t)
    (expr : t.expr = .step (.ghost (.deposit d pc ptr k j)) next)
    (idx : index p = some env) (old : ConcGhost.Valid p types s env g)
    (look : g.threads.find? c.tid = some a)
    (edge : Verify.ghost env a.ctx (.deposit d pc ptr k j) = some y)
    (act : Active p types s g g.log t a.toActivation) (fr : FrameRest g c.tid a rest) :
    ∃ s' ev g', stepConc p types mmio ext limit s c = .ok s' ev ∧
      GhostStep p types s env g c s' g' ev := by
  obtain ⟨cap,auth,tail⟩ := option_bind_some edge
  cases cap <;> try cases tail
  rename_i pr perm mode
  cases perm <;> try cases tail
  obtain ⟨⟨cap,x⟩,take,tail⟩ := option_bind_some tail
  cases cap <;> try cases tail
  rename_i ty cell l z m
  obtain ⟨_,test,tail⟩ := option_bind_some tail
  have source := of_decide_eq_true (passed test)
  obtain ⟨pid,pe,_,key,dyn,hit,kind,on,held⟩ := pool_auth act auth
  obtain ⟨_,_,hd,tl,op⟩ := extract_cap (s := s) (g := g) (t := t) (a := a) take act.resources
  obtain ⟨seen,max⟩ := frame_seen old get look (selected choice get).2.1
  have cl := act.capsClosed _ _ (Ctx.take_inv take).1
  have pc := ((Bool.and_eq_true _ _).mp (act.capsClosed _ _ auth)).1
  have pk := packs_ok idx wf.verified
  cases mode with
  | rw =>
    obtain ⟨_,test,tail⟩ := option_bind_some tail
    obtain ⟨_,bv,bind⟩ := option_bind_some tail
    have valid := passed test
    simp only [Bool.and_eq_true] at valid
    obtain ⟨⟨⟨mEq,copy⟩,_⟩,_⟩ := valid
    cases of_decide_eq_true mEq
    rw [(index_sound idx).prog] at copy
    cases hd with
    | flat _ bad => cases bad
    | own _ lin => cases copy.symm.trans lin
    | copy sp cp read elems =>
      cases Option.some.inj (full_world.symm.trans read)
      refine finish_deposit choice get expr old look edge act fr key dyn pc take source
        bv bind True.intro ?_ sp op tl (rw_deposit idx pk old fr hit kind on held key dyn sp cp elems op seen max)
      simp only [CapTy.closedIn,Bool.and_eq_true] at cl ⊢
      exact ⟨⟨⟨pc,rfl⟩,cl.1.2⟩,rfl⟩
  | ro sync =>
    cases m <;> try cases tail
    obtain ⟨_,_,tail⟩ := option_bind_some tail
    obtain ⟨_,bv,bind⟩ := option_bind_some tail
    obtain ⟨_,_,sp,out⟩ := ro_send idx pk old fr hit kind on held key dyn hd op seen max
    refine finish_deposit choice get expr old look edge act fr key dyn pc take source
      bv bind True.intro ?_ sp op tl out
    simp only [CapTy.closedIn,Bool.and_eq_true] at cl ⊢
    exact ⟨⟨⟨pc,cl.1.1⟩,cl.1.2⟩,cl.2⟩

/-! Redeeming a ticket. The residual outer world is read from the remaining
tickets. This also handles idempotent immutable permissions. -/
private theorem finite_world (f : Key → Perm) (xs : List Key) (support : ∀ k, f k ≠ .empty → k ∈ xs) :
    ∃ w : WorldPerm, ∀ k, w.lookup k = f k := by
  induction xs generalizing f with
  | nil =>
    refine ⟨.empty,fun k => ?_⟩
    by_cases zero : f k = .empty
    · exact zero.symm
    cases support k zero
  | cons x xs ih =>
    let g (k : Key) := if k = x then Perm.empty else f k
    obtain ⟨w,look⟩ := ih g (by
      intro k ne
      have diff : k ≠ x := fun eq => ne (ite_eq_left eq)
      exact (List.mem_cons.mp (support k (by rw [show f k = g k from (ite_eq_right diff).symm]; exact ne))).resolve_left diff)
    have free : w.lookup x = .empty := (look x).trans (ite_eq_left rfl)
    obtain ⟨out,op⟩ := add_key (v := f x) free
    refine ⟨out,fun k => ?_⟩
    by_cases eq : k = x
    · subst k
      have result := SortedFinMap.op_lookup op x
      rw [free,Perm.op_empty_right,SortedFinMap.lookup_singleton_eq] at result
      exact Option.some.inj result.symm
    exact (key_other op eq).trans ((look k).trans (ite_eq_right eq))

private def rekey (pid : Nat) (f : Perm → Perm) (w : WorldPerm) : Key → Perm
  | .slot l i => f (w.lookup (.reclaim pid l i))
  | _ => .empty

private theorem from_tickets (pid : Nat) (f : Perm → Perm) (zero : f .empty = .empty) (w : WorldPerm) :
    ∃ x : WorldPerm, ∀ k, x.lookup k = rekey pid f w k := by
  let slot (x : Key × Perm) := match x.1 with | .reclaim _ l i => Key.slot l i | _ => .slot 0 0
  apply finite_world _ (w.entries.map slot)
  intro k used
  cases k <;> try exact False.elim (used rfl)
  rename_i l i
  obtain ⟨_,m⟩ := lookup_key (show w.lookup (.reclaim pid l i) ≠ .empty from fun eq => by
    rw [rekey,eq,zero] at used; contradiction)
  exact in_map slot m

private theorem op_pointwise {x y z : WorldPerm}
    (eq : ∀ k, PCM.op (x.lookup k) (y.lookup k) = some (z.lookup k)) : PCM.op x y = some z := by
  obtain ⟨u,op⟩ := free_op (x := x) (y := y) (fun k _ => ⟨_,eq k⟩)
  have same : u = z := SortedFinMap.ext (fun k =>
    Option.some.inj ((SortedFinMap.op_lookup op k).symm.trans (eq k)))
  exact same ▸ op

private theorem remove_one {α} {a : α} {xs : List α} (mem : a ∈ xs) :
    ∃ rest, xs.Perm (a :: rest) := by
  induction mem with
  | head => exact ⟨_,.refl _⟩
  | tail x _ ih =>
    obtain ⟨_,p⟩ := ih
    exact ⟨_,(p.cons x).trans (.swap _ _ _)⟩

private theorem remove_many {α} {es xs : List α}
    (noDup : es.Pairwise (fun a b => a ≠ b)) (sub : ∀ a ∈ es, a ∈ xs) :
    ∃ rest, xs.Perm (es ++ rest) := by
  induction noDup generalizing xs with
  | nil => exact ⟨_,.refl _⟩
  | @cons a es ne _ ih =>
    obtain ⟨_,first⟩ := remove_one (sub a (.head _))
    obtain ⟨_,rest⟩ := ih (fun x mem =>
      (List.mem_cons.mp (perm_at first (sub x (.tail _ mem)))).resolve_left (ne _ mem).symm)
    exact ⟨_,first.trans (rest.cons _)⟩

private def Separate (a b : RoOwnedElem) :=
  a.range.loc ≠ b.range.loc ∨ a.range.hi ≤ b.range.lo ∨ b.range.hi ≤ a.range.lo

private theorem separate_perm {xs ys} (perm : List.Perm xs ys) (pw : xs.Pairwise Separate) :
    ys.Pairwise Separate := by
  induction perm with
  | nil => exact .nil
  | cons x perm ih =>
    cases pw with
    | cons hd tl => exact .cons (fun _ m => hd _ (perm_at perm.symm m)) (ih tl)
  | swap =>
    cases pw with
    | cons h t =>
      cases t with
      | cons h' t =>
        refine .cons ?_ (.cons (fun _ m => h _ (.tail _ m)) t)
        intro _ mem
        cases mem with
        | head => exact (h _ (.head _)).elim (fun ne => .inl ne.symm) (fun o => .inr o.symm)
        | tail _ m => exact h' _ m
  | trans _ _ left right => exact right (left pw)

private theorem separate_parts {xs ys : List RoOwnedElem} (pw : (xs ++ ys).Pairwise Separate) :
    ys.Pairwise Separate ∧ ∀ x ∈ xs, ∀ y ∈ ys, Separate x y := by
  induction xs with
  | nil => exact ⟨pw,fun _ m => nomatch m⟩
  | cons _ _ ih =>
    cases pw with
    | cons h t =>
      obtain ⟨ok,disj⟩ := ih t
      refine ⟨ok,?_⟩
      intro x m
      cases m with
      | head => exact fun _ n => h _ (List.mem_append_right _ n)
      | tail _ m => exact disj _ m

private theorem dead_change {e} (off : pe.alive = false) (mode : e.mode = pe.mode)
    (dead : e.alive = false) (last : e.lastWriteView = pe.lastWriteView)
    (names : e.frozenCaps = pe.frozenCaps) : Related pe e :=
  ⟨mode,dead.trans off.symm,last,fun _ m => names.symm ▸ m,
    (fun up => by cases off.symm.trans up),(fun up => by cases off.symm.trans up),
    (fun up => by cases off.symm.trans up),fun up => by cases off.symm.trans up⟩

private theorem LoanOk.reticket {gw' : WorldPerm}
    (loan : LoanOk p h b atoms log gw pid pe)
    (eq : ∀ l i, gw'.lookup (.reclaim pid l i) = gw.lookup (.reclaim pid l i)) :
    LoanOk p h b atoms log gw' pid pe := by
  refine {loan with tickets := ?_}
  have tk := loan.tickets
  unfold PoolEntry.Tickets at tk ⊢
  cases mode : pe.mode <;> rw [mode] at tk <;> exact ⟨tk.1,fun l i => (eq l i).trans (tk.2 l i)⟩

private structure Refund (p : Prog) (s : ConcState) (g : ConcGhost) (t : ThreadState) (a : ThreadGhost)
    (pid : Nat) (pe : PoolEntry) (less : WorldPerm) (r : ByteRange) (m : Perm) (dst : C) where
  entry : PoolEntry
  load : WorldPerm
  returned : WorldPerm
  residual : WorldPerm
  relation : Related pe entry
  loan : LoanOk p s.heap g.pools g.atoms g.log less pid entry
  kept : Retained less g.pools (checkOut g.pools pid entry)
  part : ∀ old, worldProduct pe.worlds = some old → PCM.op load residual = some old
  prod : worldProduct entry.worlds = some residual
  safe : Safe load returned
  fits : PCM.FPU load returned
  same : ∀ k, (∀ l i, k ≠ .slot l i) → returned.lookup k = load.lookup k
  clear : NoHandles returned
  carry : ∀ {k}, load.lookup k ≠ .empty → returned.lookup k ≠ .empty
  exchange : Exchange s.heap g.pools (checkOut g.pools pid entry) (ticket pid r m) returned t.curView
  token : ∀ gw, Factor returned gw → Transfer p s.heap s.heap g.pools (checkOut g.pools pid entry)
    g.atoms g.atoms g.log (fun w => Factor w gw) →
      Resource p s {g with pools := checkOut g.pools pid entry} g.log t a dst returned

private theorem return_flow {tail less r m dst fw}
    (get : g.pools.find? pid = some pe) (off : pe.alive = false)
    (auth : a.frameWorld.lookup (.poolDead pid) ≠ .empty)
    (pay : Refund p s g t a pid pe less r m dst)
    (head : PCM.op (ticket pid r m) tail = some a.frameWorld)
    (new : PCM.op pay.returned tail = some fw)
    (change : LoanChange pid g.globalWorld gw)
    (prod : worldProduct pe.worlds = some w) :
    Flow g (checkOut g.pools pid pay.entry) gw a.frameWorld fw := by
  refine ⟨fun j => (same_key new (pay.clear j)).trans
      (same_key head (ticket_out (k := .threadHandle j) (fun _ _ _ h => nomatch h))).symm,
    change.other _ (fun _ _ h => nomatch h) (fun _ _ h => nomatch h),change.empty,
    fun q zero ne => False.elim (ne ((change.other (.poolDead q) (fun _ _ h => nomatch h)
      (fun _ _ h => nomatch h)).trans zero)),change.stay,?_,?_,?_,?_⟩
  · intro n k atom
    rcases causal_join new atom with back | kept
    · have src := Factor.causal ⟨_,pay.part _ prod⟩ (pay.safe.origin back)
      obtain ⟨_,mem,prior⟩ := product_origin prod src
      exact .inr (.inr (.inr ⟨_,_,_,auth,get,off,mem,prior⟩))
    exact .inl ((Factor.right head).causal kept)
  · intro n j entry v k hit mem atom
    by_cases eq : j = pid
    · subst j; cases Option.some.inj ((update_at get pay.entry).symm.trans hit)
      have src := (Factor.right (pay.part _ prod)).causal (Factor.causal (product_member mem pay.prod) atom)
      obtain ⟨_,memb,prior⟩ := product_origin prod src
      exact .inl ⟨_,_,get,memb,prior⟩
    exact .inl ⟨_,_,(update_ne eq pay.entry).symm.trans hit,mem,atom⟩
  · intro n k track used
    have zero : (ticket pid r m).lookup k = .empty := by
      apply ticket_out
      intro _ _ _ eq
      subst k; cases track
    exact .inl ((Factor.right new).lookup (fun h => used ((same_key head zero).trans h)))
  intro j e k hit held
  by_cases eq : j = pid
  · subst j; cases Option.some.inj (get.symm.trans hit)
    rcases lookup_join (pay.part _ prod) (held.lookup prod) with back | kept
    · exact .inr (.inr ⟨off,auth,Factor.lookup ⟨_,new⟩ (pay.carry back)⟩)
    exact .inl ⟨_,update_at get pay.entry,pay.relation.alive,product_support pay.prod kept⟩
  exact .inl ⟨_,(update_ne eq pay.entry).trans hit,rfl,held⟩

private theorem refund_result {P : WorldPerm → Prop} {rest tail r m dst}
    (old : ConcGhost.Valid p types s env g) (fr : FrameRest g tid a rest)
    (get : g.pools.find? pid = some pe) (off : pe.alive = false)
    (auth : a.frameWorld.lookup (.poolDead pid) ≠ .empty)
    (head : PCM.op (ticket pid r m) tail = some a.frameWorld)
    (refund : ∀ less, PCM.op (ticket pid r m) less = some g.globalWorld →
      ∃ pay : Refund p s g t a pid pe less r m dst, P pay.returned) :
    ∃ b y, ∃ out : Delivery p s g b t a rest tail (ticket pid r m) y dst, P y ∧ out.base = out.gw := by
  obtain ⟨_,part,allT⟩ := PCM.op_assoc_right head fr.frame
  obtain ⟨less,pre,all⟩ := PCM.op_assoc_right allT old.separated.total
  obtain ⟨pay,prop⟩ := refund less all
  obtain ⟨_,_,prod,both,alter⟩ := update_total get old.separated.pools
  obtain ⟨_,outer,removed⟩ := PCM.op_assoc_right (pay.part _ prod) both
  obtain ⟨_,small,split⟩ := PCM.op_assoc_swap removed pre
  obtain ⟨newG,paid⟩ := pay.fits _ _ split
  obtain ⟨_,newT,opG⟩ := PCM.op_assoc_left small paid
  obtain ⟨_,newF,opT⟩ := PCM.op_assoc_left part newT
  have total := alter _ _ _ pay.prod outer
  have same := pay.safe.frame split paid
  have ticketEq : ∀ q l i, newG.lookup (.reclaim q l i) = less.lookup (.reclaim q l i) := same.ticket
  have change : LoanChange pid g.globalWorld newG := by
    constructor
    · intro l i
      rw [same_key all (ticket_out (fun _ _ _ h => by contradiction))]
      exact same _
    intro k other ne
    rw [same_key all (ticket_out (fun _ _ _ => other _ _))]
    have eq := SortedFinMap.op_lookup paid k
    rw [pay.same k ne] at eq
    exact Option.some.inj (eq.symm.trans (SortedFinMap.op_lookup split k))
  have retained : Retained newG g.pools (checkOut g.pools pid pay.entry) :=
    fun k e z hit find l i used => pay.kept k e z hit find l i
      (fun bad => used ((ticketEq k l i).trans bad))
  have heap := old.heap _ (packLogExt_refl _) old.history
  have sh := shift_update get pay.relation
  have tr := sh.returned heap.loans total (Factor.right opG) retained
  have ok := change_heap heap get sh tr change (pay.loan.reticket (ticketEq pid)) (by
    intro l i
    rw [ticketEq]
    intro ne
    obtain ⟨_,hit,up,lt,st⟩ := heap.heap.tickets _ _ _ ((Factor.right all).lookup ne)
    exact ⟨_,hit,up,lt,fun static => perm_static (Factor.right all) ne (st static)⟩)
  have thread := Factor.trans ⟨_,opT⟩ ⟨_,opG⟩
  exact ⟨_,_,⟨_,_,_,_,_,sh,tr,(Factor.right opT).trans ⟨_,opG⟩,
    (Factor.right newF).trans thread,newF,opT,opG,total,ok,
    pay.token _ (Factor.trans ⟨_,newF⟩ thread) tr,pay.exchange,
    return_flow get off auth pay head newF change prod⟩,prop,rfl⟩

private theorem refund_step {rest tail r m dst}
    (old : ConcGhost.Valid p types s env g) (fr : FrameRest g tid a rest)
    (get : g.pools.find? pid = some pe) (off : pe.alive = false)
    (auth : a.frameWorld.lookup (.poolDead pid) ≠ .empty)
    (head : PCM.op (ticket pid r m) tail = some a.frameWorld)
    (refund : ∀ less, PCM.op (ticket pid r m) less = some g.globalWorld →
      Nonempty (Refund p s g t a pid pe less r m dst)) :
    ∃ b y, Nonempty (Delivery p s g b t a rest tail (ticket pid r m) y dst) := by
  obtain ⟨_,_,out,_⟩ := refund_result (P := fun _ => True) old fr get off auth head (fun less bill => by
    obtain ⟨pay⟩ := refund less bill
    exact ⟨pay,True.intro⟩)
  exact ⟨_,_,⟨out⟩⟩

private def repay (m : Perm) := if m = .empty then Perm.empty else .share .one

private theorem rw_return {c l z less} {r : ByteRange}
    (heap : ConcHeapSat p s g.log g.pools g.atoms g.globalWorld)
    (get : g.pools.find? pid = some pe) (mode : pe.mode = .rw) (dead : pe.alive = false)
    (br : a.inst.byteRange c l z = some r) (live : r.live s.heap.raw)
    (seen : RangeVisible s.heap r t.curView)
    (bill : PCM.op (ticket pid r .uninit) less = some g.globalWorld) :
    Nonempty (Refund p s g t a pid pe less r .uninit (.mem byte c l z .uninit)) := by
  have tab := loan_prior heap.loans get
  have tk := tab.tickets
  have entry := tab.entry
  rw [PoolEntry.Tickets,mode] at tk
  rw [EntryOk,mode] at entry
  obtain ⟨w,look⟩ := from_tickets pid repay rfl less
  let e := {pe with rwBytes := w}
  have values (l i) : w.lookup (.slot l i) = repay (less.lookup (.reclaim pid l i)) := look _
  have billAt (l i) := SortedFinMap.op_lookup bill (.reclaim pid l i)
  have oldVal (l i) : pe.rwBytes.lookup (.slot l i) = repay (g.globalWorld.lookup (.reclaim pid l i)) := by
    rw [tk.2]
    by_cases zero : pe.rwBytes.lookup (.slot l i) = .empty
    · rw [zero]; rfl
    obtain ⟨_,_,_,full⟩ := tk.1 _ zero
    rw [full]; rfl
  have split : PCM.op (r.world (.share .one)) w = some pe.rwBytes := by
    apply op_pointwise
    have outside (k) (ne : ∀ l i, k ≠ Key.slot l i) : pe.rwBytes.lookup k = .empty := by
      by_cases zero : pe.rwBytes.lookup k = .empty
      · exact zero
      obtain ⟨_,_,bad,_⟩ := tk.1 _ zero
      exact False.elim (ne _ _ bad)
    have none (k) (ne : ∀ l i, k ≠ Key.slot l i) (zero : rekey pid repay less k = .empty) :
        PCM.op ((r.world (.share .one)).lookup k) (w.lookup k) = some (pe.rwBytes.lookup k) := by
      have empty : (r.world (.share .one)).lookup k = .empty :=
        WorldPerm.lookup_slotRange_ne (fun i _ _ => ne _ i)
      rw [empty,Perm.op_empty_left,look,zero,outside _ ne]
    intro k
    cases k <;> try exact none _ (fun _ _ h => by contradiction) rfl
    rename_i l i
    have eq := billAt l i
    rw [ticket_slot,ByteRange.world,slotRange] at eq
    rw [values,oldVal,ByteRange.world,slotRange]
    by_cases same : l = r.loc
    · subst l
      rw [WorldPerm.lookup_slotRange_eq] at eq ⊢
      split at eq <;> rename_i cond
      · rw [ite_eq_left cond]
        have empty := Perm.exclusive_uninit _ _ eq
        rw [empty,PCM.op_unit_right] at eq
        rw [← Option.some.inj eq,empty]
        rfl
      rw [ite_eq_right cond,Perm.op_empty_left]
      rw [Perm.op_empty_left] at eq
      rw [Option.some.inj eq]
    have ne : ∀ j, r.lo ≤ j → j < r.hi → Key.slot l i ≠ .slot r.loc j :=
      fun _ _ _ h => same (Key.slot.inj h).1
    rw [WorldPerm.lookup_slotRange_ne ne,Perm.op_empty_left] at eq ⊢
    rw [Option.some.inj eq]
  have ok : LoanOk p s.heap g.pools g.atoms g.log less pid e := by
    refine ⟨?_,fun _ => ⟨(tab.writes mode).1,fun up => by cases dead.symm.trans up⟩,
      (fun _ m => by cases mode.symm.trans m),?_⟩
    · rw [PoolEntry.Tickets,show e.mode = .rw from mode]
      constructor
      · intro k used
        change w.lookup k ≠ .empty at used
        rw [look] at used
        cases k <;> try exact False.elim (used rfl)
        rename_i l i
        refine ⟨_,_,rfl,?_⟩
        change w.lookup _ = _
        rw [values,repay]
        split
        · rename_i eq; rw [rekey,eq] at used; exact False.elim (used rfl)
        rfl
      intro l i
      change less.lookup (.reclaim pid l i) = if w.lookup (.slot l i) = .empty then .empty else .uninit
      rw [values]
      by_cases zero : less.lookup (.reclaim pid l i) = .empty
      · rw [zero]; rfl
      have eq := billAt l i
      rw [ticket_slot,tk.2] at eq
      have no : (r.world .uninit).lookup (.slot l i) = .empty := by
        by_cases no : (r.world .uninit).lookup (.slot l i) = .empty
        · exact no
        obtain ⟨_,lo,hi,same⟩ := within_range no
        cases same; rw [occupied lo hi] at eq
        exact False.elim (zero (Perm.exclusive_uninit _ _ eq))
      rw [no,Perm.op_empty_left] at eq
      rw [repay,ite_eq_right zero]
      split at eq
      · exact False.elim (zero (Option.some.inj eq))
      exact Option.some.inj eq
    rw [EntryOk,show e.mode = .rw from mode]
    exact ⟨entry.1,entry.2.1,entry.2.2.1,fun up => by cases dead.symm.trans up⟩
  refine ⟨⟨e,r.world (.share .one),r.world .uninit,w,dead_change dead rfl dead rfl rfl,ok,
    retained_at get (fun _ _ _ _ _ _ _ => Iff.rfl),?_,(rw_prod (pe := e) mode).mpr rfl,
    safe_range (fun _ => .forget),WorldPerm.slotRange_fpu_share_one_to_uninit _ _ _,
    fun k out => (WorldPerm.lookup_slotRange_ne (fun i _ _ => out _ i)).trans
      (WorldPerm.lookup_slotRange_ne (fun i _ _ => out _ i)).symm,
    slots_clear,range_support (by intro h; cases h),
    ⟨range_seen seen,?_,fun _ _ _ hit mem => .inl (keep_owned (e := e) get (fun _ => id) _ _ _ hit mem)⟩,
    ?_⟩⟩
  · intro _ prod; rw [← (rw_prod mode).mp prod]; exact split
  · intro k _ _ slot
    have ne : (ticket pid r .uninit).lookup k ≠ .empty := by rw [slot]; intro h; cases h
    obtain ⟨_,lo,hi,rfl⟩ := reclaim_support ne
    rw [ticket_slot,occupied lo hi] at slot; cases slot
  intro _ _ _
  cases r
  exact .flat (uninit_world br) ⟨_,_,byte_span br live⟩ True.intro True.intro

private structure Peel (pe : PoolEntry) (r : ByteRange) (m : Perm) (v : View)
    (es : List RoOwnedElem) (inner : WorldPerm) : Prop where
  prod : worldProduct (es.map RoOwnedElem.world) = some inner
  nd : es.Pairwise (fun a b => a ≠ b)
  sub : ∀ a ∈ es, a ∈ pe.roOwned
  inside : ∀ a ∈ es, m = .share .one ∧ a.range.loc = r.loc ∧ r.lo ≤ a.range.lo ∧
    a.range.hi ≤ r.hi ∧ a.initView.le v
  apart : ∀ e ∈ pe.roOwned, (∀ a ∈ es, Separate a e) →
    ∀ k, r.lo ≤ k → k < r.hi → e.range.loc = r.loc → k < e.range.lo ∨ e.range.hi ≤ k

private theorem peel_own {r u es sync}
    (loan : LoanOk p h b atoms log gw pid pe) (mode : pe.mode = .ro sync)
    (range : RoOwnedRange p h b atoms log R tid frame v pe r u es w) :
    Peel pe r (.share .one) v es w := by
  have entry := loan.entry
  rw [EntryOk,mode] at entry
  refine ⟨range.worldProduct,?_,fun _ m => (range.bounds _ m).1,
    fun _ m => ⟨rfl,(range.bounds _ m).2⟩,?_⟩
  · have pos : ∀ a ∈ es, a.range.lo < a.range.hi :=
      fun _ m => (entry.2.2.2.1 _ (range.bounds _ m).1).1
    have pair := range.ordered
    clear range
    induction pair with
    | nil => exact .nil
    | cons hd _ ih =>
      refine .cons (fun _ m eq => ?_) (ih (fun _ m => pos _ (.tail _ m)))
      subst_vars
      exact Nat.not_lt_of_ge (hd _ m) (pos _ (.head _))
  intro e _ disj k lo hi eq
  induction es generalizing w r with
  | nil => cases range; exact False.elim (Nat.not_lt_of_ge lo hi)
  | cons a es ih =>
    cases range with
    | cons sz pos mem ar iv elem rest op =>
      rcases Nat.lt_or_ge k a.range.hi with lt | ge
      · have ll : a.range.lo ≤ k := by rw [ar]; exact lo
        rcases disj _ (.head _) with ne | le | le
        · rw [ar] at ne; exact False.elim (ne eq.symm)
        · exact .inl (Nat.lt_of_lt_of_le lt le)
        exact .inr (Nat.le_trans le ll)
      rw [ar] at ge
      exact ih rest (fun _ m => disj _ (.tail _ m)) ge hi eq

private theorem ro_outer {r : ByteRange} {m sync less}
    (tk : pe.Tickets pid gw) (mode : pe.mode = .ro sync)
    (bill : PCM.op (ticket pid r m) less = some gw) :
    ∃ x, PCM.op (r.world m) x = some pe.roOuter ∧
      (∀ k, x.lookup k ≠ .empty → ∃ l i, k = .slot l i ∧ (x.lookup k).isReadable = true) ∧
      ∀ l i, less.lookup (.reclaim pid l i) = x.lookup (.slot l i) := by
  rw [PoolEntry.Tickets,mode] at tk
  obtain ⟨w,look⟩ := from_tickets pid id rfl less
  have atSlot (l i) : less.lookup (.reclaim pid l i) = w.lookup (.slot l i) := (look (.slot l i)).symm
  have split : PCM.op (r.world m) w = some pe.roOuter := by
    apply op_pointwise
    have none k (ne : ∀ l i, k ≠ Key.slot l i) (zero : rekey pid id less k = .empty) :
        PCM.op ((r.world m).lookup k) (w.lookup k) = some (pe.roOuter.lookup k) := by
      have empty : (r.world m).lookup k = .empty := WorldPerm.lookup_slotRange_ne (fun i _ _ => ne _ i)
      rw [empty,Perm.op_empty_left,look,zero]
      by_cases eq : pe.roOuter.lookup k = .empty
      · rw [eq]
      obtain ⟨_,_,bad,_⟩ := tk.1 _ eq
      exact False.elim (ne _ _ bad)
    intro k
    cases k <;> try exact none _ (fun _ _ h => by contradiction) rfl
    rename_i l i
    have op := SortedFinMap.op_lookup bill (.reclaim pid l i)
    rw [ticket_slot,atSlot,tk.2] at op
    exact op
  refine ⟨w,split,?_,atSlot⟩
  intro k ne
  obtain ⟨_,_,same,read⟩ := tk.1 _ ((Factor.right split).lookup ne)
  refine ⟨_,_,same,?_⟩
  have op := SortedFinMap.op_lookup ((PCM.op_comm _ _).trans split) k
  cases eq : w.lookup k <;> rw [eq] at op
  · exact False.elim (ne eq)
  · rw [Perm.exclusive_uninit _ _ op,PCM.op_unit_right] at op
    rw [← Option.some.inj op] at read; cases read
  · rfl
  · obtain ⟨_,h⟩ := perm_op_atomic_left op; rw [h] at read; cases read
  rfl

private theorem ro_result {r : ByteRange} {m sync less dst es inner}
    (heap : ConcHeapSat p s g.log g.pools g.atoms g.globalWorld)
    (sep : g.Separated) (get : g.pools.find? pid = some pe)
    (mode : pe.mode = .ro sync) (dead : pe.alive = false)
    (seen : RangeVisible s.heap r t.curView) (wv : WorldVisible s.heap inner t.curView)
    (clear : NoHandles inner) (peel : Peel pe r m t.curView es inner)
    (bill : PCM.op (ticket pid r m) less = some g.globalWorld)
    (restore : ∀ b' gw y, PCM.op (r.world m) inner = some y → Factor inner gw →
        Transfer p s.heap s.heap g.pools b' g.atoms g.atoms g.log (fun w => Factor w gw) →
        Resource p s {g with pools := b'} g.log t a dst y) :
    ∃ pay : Refund p s g t a pid pe less r m dst, PCM.op (r.world m) inner = some pay.returned := by
  have tab := loan_prior heap.loans get
  have entry := tab.entry
  rw [EntryOk,mode] at entry
  obtain ⟨w,split,shape,tk⟩ := ro_outer tab.tickets mode bill
  obtain ⟨rest,order⟩ := remove_many peel.nd peel.sub
  have oldMem : ∀ x ∈ rest, x ∈ pe.roOwned :=
    fun x m => perm_at order.symm (List.mem_append_right _ m)
  obtain ⟨pair,apart⟩ := separate_parts (separate_perm order entry.2.2.1)
  obtain ⟨old,prod,_⟩ := pool_factor sep.pools get
  have whole := prod
  rw [PoolEntry.worlds,mode,worldProduct] at whole
  obtain ⟨_,payload,combine⟩ := option_bind_some whole
  have rearranged := product_reorder RoOwnedElem.world order payload
  rw [List.map_append] at rearranged
  obtain ⟨_,_,esProd,restProd,all⟩ := (product_append _ _).mp rearranged
  cases Option.some.inj (peel.prod.symm.trans esProd)
  obtain ⟨y,z,mem,remaining,total⟩ := regroup split all combine
  let e := {pe with roOuter := w,roOwned := rest}
  have ok : LoanOk p s.heap g.pools g.atoms g.log less pid e := by
    refine ⟨?_,(fun m => by cases mode.symm.trans m),?_,?_⟩
    · rw [PoolEntry.Tickets,show e.mode = .ro sync from mode]; exact ⟨shape,tk⟩
    · exact fun _ _ _ mem => tab.frozen _ mode _ (oldMem _ mem)
    rw [EntryOk,show e.mode = .ro sync from mode]
    refine ⟨entry.1,entry.2.1,pair,?_,fun up => by cases dead.symm.trans up⟩
    intro x prior
    obtain ⟨pos,view,full,frozen⟩ := entry.2.2.2.1 _ (oldMem x prior)
    refine ⟨pos,view,?_,frozen⟩
    intro i lo hi
    have zero : (r.world m).lookup (.slot x.range.loc i) = .empty := by
      apply WorldPerm.lookup_slotRange_ne
      intro j left right eq
      obtain ⟨same,rfl⟩ := Key.slot.inj eq
      rcases peel.apart x (oldMem x prior) (fun _ m => apart _ m _ prior) _ left right same with lt|le
      · exact Nat.not_lt_of_ge lo lt
      exact Nat.not_lt_of_ge le hi
    exact (same_key split zero).symm.trans (full _ lo hi)
  have retained : Retained less g.pools (checkOut g.pools pid e) := by
    apply retained_at get
    intro l i owed x loc lo hi
    refine ⟨fun old => ?_,oldMem _⟩
    rcases List.mem_append.mp (perm_at order old) with gone | kept
    · obtain ⟨rfl,same,left,right,_⟩ := peel.inside _ gone
      rw [← loc,same] at owed
      have op := SortedFinMap.op_lookup bill (.reclaim pid r.loc i)
      rw [ticket_slot,occupied (Nat.le_trans left lo) (Nat.lt_of_lt_of_le hi right)] at op
      exact False.elim (owed (Perm.exclusive_share_one _ _ op))
    exact kept
  have ex : Exchange s.heap g.pools (checkOut g.pools pid e) (ticket pid r m) y t.curView := by
    refine ⟨WorldVisible.join_op mem (range_seen seen) wv,?_,?_⟩
    · intro k d obj slot
      obtain ⟨i,lo,hi,rfl⟩ := reclaim_support (show (ticket pid r m).lookup k ≠ .empty by
        rw [slot]; intro h; cases h)
      rw [ticket_slot,occupied lo hi] at slot
      have eq := SortedFinMap.op_lookup split (.slot r.loc i)
      rw [occupied lo hi,slot] at eq
      obtain ⟨_,bad⟩ := perm_op_atomic_left eq
      have tokens := tab.tickets
      rw [PoolEntry.Tickets,mode] at tokens
      obtain ⟨_,_,_,rd⟩ := tokens.1 _ (by rw [bad]; intro h; cases h)
      rw [bad] at rd; cases rd
    intro q a x hit member
    by_cases same : q = pid
    · subst q; cases Option.some.inj (get.symm.trans hit)
      rcases List.mem_append.mp (perm_at order member) with gone | kept
      · exact .inr ⟨Factor.trans (product_member (in_map RoOwnedElem.world gone) peel.prod)
          (Factor.right mem),(peel.inside _ gone).2.2.2.2⟩
      exact .inl ⟨_,update_at get e,kept⟩
    exact .inl ⟨_,(update_ne same e).trans hit,member⟩
  refine ⟨⟨e,y,y,z,dead_change dead rfl dead rfl rfl,ok,retained,?_,?_,fun _ => .same,
    PCM.fpu_refl _,fun _ _ => rfl,NoHandles.join mem slots_clear clear,(fun h => h),ex,fun _ sub tr =>
      restore _ _ _ mem ((Factor.right mem).trans sub) tr⟩,mem⟩
  · intro _ other; cases Option.some.inj (prod.symm.trans other); exact total
  rw [PoolEntry.worlds,show e.mode = .ro sync from mode,worldProduct]
  change (worldProduct (rest.map RoOwnedElem.world)).bind (PCM.op w) = _
  rw [restProd]; exact remaining

private theorem ro_refund {r : ByteRange} {m sync less dst es inner}
    (heap : ConcHeapSat p s g.log g.pools g.atoms g.globalWorld)
    (sep : g.Separated) (get : g.pools.find? pid = some pe)
    (mode : pe.mode = .ro sync) (dead : pe.alive = false)
    (seen : RangeVisible s.heap r t.curView) (wv : WorldVisible s.heap inner t.curView)
    (clear : NoHandles inner) (peel : Peel pe r m t.curView es inner)
    (bill : PCM.op (ticket pid r m) less = some g.globalWorld)
    (restore : ∀ b' gw y, PCM.op (r.world m) inner = some y → Factor inner gw →
        Transfer p s.heap s.heap g.pools b' g.atoms g.atoms g.log (fun w => Factor w gw) →
        Resource p s {g with pools := b'} g.log t a dst y) :
    Nonempty (Refund p s g t a pid pe less r m dst) := by
  obtain ⟨pay,_⟩ := ro_result heap sep get mode dead seen wv clear peel bill restore
  exact ⟨pay⟩

private theorem read_ticket {pr ty c l z q} {r : ByteRange} {i : Inst}
    (key : i.poolId pr = some pid) (br : i.byteRange c l z = some r)
    (den : denoteFlatCap p.wordWidth i tid frame (.reclaim pr ty c l z (.read q)) = some w) :
    ∃ m, ticket pid r m = w ∧ r.readWorld i q = some (r.world m) := by
  cases r
  rw [ticket_formula key br,footprint] at den
  rw [ByteRange.readWorld]
  split at den
  · rename_i eq
    cases den
    rw [ite_eq_left eq]
    refine ⟨.imm,?_,?_⟩
    · unfold ticket
      dsimp only
      rw [Nat.beq_eq.mp eq,SortedFinMap.range_empty _ (Key.reclaim_strictMono pid _)]
      rfl
    rw [ByteRange.world,slotRange,Nat.beq_eq.mp eq,WorldPerm.slotRange_empty]
  rename_i ne
  obtain ⟨_,read,rfl⟩ := unmap den
  rw [ite_eq_right ne]
  refine ⟨_,rfl,?_⟩
  rw [Inst.flatMode] at read
  rw [read]; rfl

private theorem dead_auth {d pr} (act : Active p types s g g.log t a.toActivation)
    (cap : a.ctx.cap d = some (.poolDead pr)) (key : a.inst.poolId pr = some pid) :
    a.frameWorld.lookup (.poolDead pid) ≠ .empty := by
  obtain ⟨_,res,part⟩ := resource_part (s := s) (g := g) (t := t) (a := a)
    (in_map Prod.snd (Ctx.mem_liveCaps.mpr cap)) act.resources
  cases res with
  | flat den =>
    rw [denoteFlatCap,key] at den
    cases den
    apply part.lookup
    unfold WorldPerm.poolDeadPerm
    rw [SortedFinMap.lookup_singleton_eq]; intro h; cases h

private theorem redeem_step {c : SchedChoice} {mmio ext limit d k j rest}
    (wf : ConcStateWf p types s) (choice : AdmissibleChoice p s c)
    (get : s.threads.find? c.tid = some t) (expr : t.expr = .step (.ghost (.redeem d k j)) next)
    (idx : index p = some env) (old : ConcGhost.Valid p types s env g)
    (look : g.threads.find? c.tid = some a)
    (edge : Verify.ghost env a.ctx (.redeem d k j) = some y)
    (act : Active p types s g g.log t a.toActivation) (fr : FrameRest g c.tid a rest) :
    ∃ s' ev g', stepConc p types mmio ext limit s c = .ok s' ev ∧
      GhostStep p types s env g c s' g' ev := by
  obtain ⟨⟨cap,x⟩,take,tail⟩ := option_bind_some edge
  cases cap <;> try cases tail
  rename_i pr ty cell l z m
  obtain ⟨_,test,bind⟩ := option_bind_some tail
  have dead := of_decide_eq_true (passed test)
  obtain ⟨pid,pe,key,hit,off,wr⟩ := act.linked _ _ (from_take take dead)
  have auth := dead_auth act (from_take take dead) key
  have cl := act.capsClosed _ _ (Ctx.take_inv take).1
  have closed : CapTy.closedIn a.ctx.names (.mem ty cell l z m) = true := by
    simp only [CapTy.closedIn,Bool.and_eq_true] at cl ⊢
    exact ⟨⟨cl.1.1.2,cl.1.2⟩,cl.2⟩
  obtain ⟨w,tail,hd,tl,op⟩ := extract_cap (s := s) (g := g) (t := t) (a := a) take act.resources
  suffices ∃ b y, Nonempty (Delivery p s g b t a rest tail w y (.mem ty cell l z m)) by
    obtain ⟨_,_,⟨out⟩⟩ := this
    exact deliver_cap choice get expr old look edge act fr (fun _ => rfl) take bind
      True.intro True.intro closed op tl out
  have heap := old.heap _ (packLogExt_refl _) old.history
  cases hd with
  | flat den sat linked allowed =>
    cases m with
    | read => cases allowed
    | uninit =>
      obtain ⟨_,r,br,live⟩ := sat
      obtain ⟨_,_,_,_,key',found,_,br',lk⟩ := linked
      cases Option.some.inj (key.symm.trans key')
      cases Option.some.inj (hit.symm.trans found)
      cases Option.some.inj (br.symm.trans br')
      cases mode : pe.mode <;> rw [mode] at lk
      case ro => cases lk
      obtain ⟨rfl,seen⟩ := lk
      have ⟨_,_,_,le,_⟩ := live
      cases Option.some.inj ((issue (q := .uninit) key br le (fun _ => rfl)).symm.trans den)
      have bound := View.join_le (wr mode) (View.refl _)
      exact refund_step old fr hit off auth op (fun _ bill => rw_return heap hit mode off br live
        ⟨fun _ a b => Nat.le_trans (seen _ a b) (bound _)⟩ bill)
  | reclaimCopy den key' found mode sp cp elems seen apart =>
    cases Option.some.inj (key.symm.trans key')
    cases Option.some.inj (hit.symm.trans found)
    obtain ⟨p,rfl,read⟩ := read_ticket key sp.1 den
    apply refund_step old fr hit off auth op
    intro less bill
    refine ro_refund (es := []) heap old.separated hit mode off seen (WorldVisible.empty _ _) (fun _ => rfl)
      ⟨rfl,.nil,(fun _ m => nomatch m),(fun _ m => nomatch m),fun _ h _ => apart _ h⟩ bill ?_
    intro _ _ _ mem _ tr
    cases Option.some.inj ((PCM.op_unit_right _).symm.trans mem)
    exact .copy sp cp read (tr.range tr.owned elems tr.unit)
  | reclaimOwn den key' found mode sp lin range seen wv =>
    cases Option.some.inj (key.symm.trans key')
    cases Option.some.inj (hit.symm.trans found)
    cases Option.some.inj ((issue (q := .share .one) key sp.1 range.order (fun _ => rfl)).symm.trans den)
    apply refund_step old fr hit off auth op
    intro less bill
    refine ro_refund heap old.separated hit mode off seen wv
      (range_clear idx (packs_ok idx wf.verified) range.toElemRangeVisible) (peel_own (loan_prior heap.loans hit)
      mode range) bill ?_
    intro _ _ _ mem part tr
    exact .own sp lin (tr.range tr.owned range.toElemRangeVisible part) mem

end Loans

section Atomic
variable {b : PoolTable} {h : ViewHeap} {atoms : AtomicTable} {v : View}
  {e : PackEntry} {pd : PackDecl} {arm : PackArm} {i : Inst}

private theorem payload_at {past ts xs j ty x}
    (vs : ConcPayloadSat p h.raw b past i ts xs)
    (gt : listGet ts j = some ty) (gx : listGet xs j = some x) :
    ConcValSat p h.raw b past i ty x := by
  induction vs generalizing j with
  | nil | pad => cases j <;> cases gt
  | cons hd _ ih =>
    cases j with
    | zero => cases gt; cases gx; exact hd
    | succ j => exact ih gt gx

private theorem slot_strict {l u lo hi}
    (sat : ConcEntrySat p h.raw b log e pd arm) (strict : strictRange arm l u = true)
    (low : e.armInst.evalPos l = some lo) (high : e.armInst.evalPos u = some hi) :
    lo < hi := by
  obtain ⟨past,_,vs,zs⟩ := sat.payload
  have step {s n x : Nat} (lhs : e.armInst.evalPos l = some x)
      (rhs : e.armInst.evalPos u = some (x+s*n)) (hs : 0 < s) (hn : 0 < n) : lo < hi := by
    cases Option.some.inj (lhs.symm.trans low)
    cases Option.some.inj (rhs.symm.trans high)
    exact Nat.lt_add_of_pos_right (Nat.mul_pos hs hn)
  rcases (Bool.or_eq_true _ _).mp strict with first | last
  · rcases (Bool.or_eq_true _ _).mp first with base | wit
    · obtain ⟨eq,lt⟩ := (Bool.and_eq_true _ _).mp base
      unfold Inst.evalPos at low high
      rw [Nat.beq_eq.mp eq] at low
      cases g : e.armInst.pos.find? u.baseVar <;> rw [g] at low high <;> cases low
      cases high
      exact Nat.add_lt_add_left (of_decide_eq_true lt) _
    obtain ⟨ty,m,vok⟩ := any_true wit
    have vsat := zs ty m
    cases ty <;> try cases vok
    case isOne =>
      obtain ⟨rfl,rfl⟩ := of_decide_eq_true ((Bool.and_eq_true _ _).mp vok).2
      obtain ⟨_,x,y,pos,_⟩ := vsat
      exact step x y pos (Nat.zero_lt_succ _)
    case ltPos =>
      obtain ⟨rfl,rfl⟩ := of_decide_eq_true vok
      obtain ⟨_,_,x,y,lt⟩ := vsat
      cases Option.some.inj (low.symm.trans x)
      cases Option.some.inj (high.symm.trans y)
      exact lt
  have pick {ts xs t} (pl : ConcPayloadSat p h.raw b past e.armInst ts xs) (m : t ∈ ts) :
      ∃ x, ConcValSat p h.raw b past e.armInst t x := by
    induction pl with
    | nil | pad => cases m
    | cons hd _ ih =>
      rcases List.mem_cons.mp m with rfl | m
      · exact ⟨_,hd⟩
      exact ih m
  obtain ⟨ty,m,vok⟩ := any_true last
  obtain ⟨x,sx⟩ := pick vs (in_map _ m)
  cases ty <;> try cases vok
  obtain ⟨rfl,rfl⟩ := of_decide_eq_true ((Bool.and_eq_true _ _).mp vok).2
  cases x <;> cases sx
  rename_i n sn
  obtain ⟨⟨_,x,y,pos,_⟩,lt⟩ := sn
  exact step x y pos (Nat.lt_of_le_of_lt (Nat.zero_le _) lt)

private theorem param_id {j q} (atP : listGet e.pools j = some q) :
    e.armInst.poolId (e.ref (.param j)) = some q := by
  rw [PackEntry.ref,atP]
  split
  · rename_i eq; cases eq; rfl
  have get (ns : List Nat) (k : Nat) (base : SortedMap Nat Nat) :
      ∀ j q, listGet ns j = some q →
        ((ns.zipIdx k).foldl (fun m x => m.insert (2*x.2) x.1) base).find? (2*(k+j)) = some q := by
    induction ns generalizing k base with
    | nil => intro j; cases j <;> intro _ h <;> cases h
    | cons n xs ih =>
      intro j q hit
      rw [List.zipIdx_cons,List.foldl_cons]
      cases j with
      | zero =>
        cases hit
        have before (ys : List Nat) (z : Nat) (m : SortedMap Nat Nat) (lt : k < z) :
            ((ys.zipIdx z).foldl (fun m x => m.insert (2*x.2) x.1) m).find? (2*k) = m.find? (2*k) := by
          induction ys generalizing z m with
          | nil => rfl
          | cons x ys ih =>
            rw [List.zipIdx_cons,List.foldl_cons,ih _ _ (Nat.lt_succ_of_lt lt)]
            exact SortedMap.find?_insert_ne _ _ (Nat.ne_of_lt (Nat.mul_lt_mul_of_pos_left lt (by decide)))
        exact (before xs (k+1) _ (Nat.lt_succ_self k)).trans (SortedMap.find?_insert_same ..)
      | succ j =>
        rw [show k+j.succ = k+1+j from (Nat.add_right_comm k j 1)]
        exact ih _ _ _ _ hit
  have id : e.armInst.evalNom .pool (2*j) = some q := by
    have result := get e.pools 0
      (e.witnessInst.noms.pool.entries.foldl (fun m x => m.insert (2*x.1+1) x.2)
        (SortedMap.empty : SortedMap Nat Nat)) j q atP
    rw [Nat.zero_add] at result
    exact result
  rw [Inst.poolId,Inst.evalPoolRef,id]
  cases q <;> rfl

private def TargetLive (b : PoolTable) (e : PackEntry) : Option DeclPool → Prop
  | none => False
  | some .static => True
  | some (.param j) => ∃ q, listGet e.pools j = some q ∧ PoolLive b q

private theorem live_target {copy r slot} (ok : poolSlot copy r = some slot)
    (live : TargetLive b e slot.target) : ∃ q, e.armInst.poolId (e.ref r) = some q ∧ PoolLive b q := by
  cases r with
  | «local» => cases ok
  | static => exact ⟨0,rfl,.inl rfl⟩
  | param j =>
    cases copy <;> cases ok
    obtain ⟨_,get,up⟩ := live
    exact ⟨_,param_id get,up⟩

private theorem join_target {i k nullNiche x y z} (ok : joinSlot i k nullNiche x y = some z)
    (nz : z.target ≠ none) : y.target = z.target ∧ ∀ t, x = some t → t.target = z.target := by
  unfold joinSlot at ok
  split at ok
  · obtain ⟨_,hg,step⟩ := option_bind_some ok
    cases x with
    | some => cases passed hg
    | none =>
      cases nullNiche <;> simp only [Bool.false_eq_true,↓reduceIte] at step
      all_goals
        obtain ⟨_,_,res⟩ := option_bind_some step
        cases res
        first | exact False.elim (nz rfl) | exact ⟨rfl,fun _ bad => by cases bad⟩
  obtain ⟨yr,yt⟩ := y
  cases x with
  | none =>
    cases yr with
    | word b => cases b <;> cases ok; exact ⟨rfl,fun _ bad => by cases bad⟩
    | ptr => cases ok
    | optPtr => cases ok; exact ⟨rfl,fun _ bad => by cases bad⟩
  | some x =>
    obtain ⟨xr,xt⟩ := x
    cases xr <;> cases yr
    case word.word => cases ok; exact False.elim (nz rfl)
    all_goals
      obtain ⟨_,g,res⟩ := option_bind_some ok
      cases res
      have eq := of_decide_eq_true (passed g)
      constructor
      · first | rfl | exact eq.symm
      intro _ same
      cases same
      first | rfl | exact eq.1

private theorem target_slot {known} {slots : List Slot} {j : Nat} {s : Slot} {ty : ValTy PackPool}
    (st : storage pd known = some slots) (mem : arm ∈ pd.arms)
    (val : arm.valTypes[j]? = some ty) (get : slots[j]? = some s)
    (nz : s.target ≠ none) :
    ∃ z, slot known pd.isCopy arm ty = some z ∧ z.target = s.target := by
  unfold storage at st
  obtain ⟨_,_,run⟩ := option_bind_some st
  split at run
  · rename_i _ _ arms
    rw [arms] at mem
    cases mem with
    | tail _ bad => cases bad
    | head =>
      obtain ⟨_,_,mapping⟩ := option_bind_some run
      obtain ⟨_,hit,ok⟩ := (mapM_inv mapping).2 _ _ val
      cases Option.some.inj (hit.symm.trans get)
      exact ⟨_,ok,rfl⟩
  all_goals try (solve | cases run)
  all_goals
    rename_i k a b _ arms
    obtain ⟨_,_,run⟩ := option_bind_some run
    obtain ⟨xs,mx,run⟩ := option_bind_some run
    obtain ⟨ys,my,mz⟩ := option_bind_some run
    obtain ⟨bound,_⟩ := List.getElem?_eq_some_iff.mp get
    rw [(mapM_inv mz).1,List.length_zipIdx] at bound
    have hit := List.getElem?_eq_getElem bound
    have zip : ys.zipIdx[j]? = some (ys[j],j) := by
      rw [List.getElem?_zipIdx,hit,Nat.zero_add]; rfl
    obtain ⟨_,eq,join⟩ := (mapM_inv mz).2 j _ zip
    cases Option.some.inj (eq.symm.trans get)
    dsimp only at join
    rw [List.getElem?_toArray] at join
    obtain ⟨right,left⟩ := join_target join nz
    rw [arms] at mem
    rcases List.mem_cons.mp mem with rfl | m
    · obtain ⟨_,found,ok⟩ := (mapM_inv mx).2 _ _ val
      exact ⟨_,ok,left _ found⟩
    cases m with
    | tail _ bad => cases bad
    | head =>
      obtain ⟨_,found,ok⟩ := (mapM_inv my).2 _ _ val
      cases Option.some.inj (found.symm.trans hit)
      exact ⟨_,ok,right⟩

private def PointsToLive (p : Prog) (h : ViewHeap) (b : PoolTable) (atoms : AtomicTable)
    (log : PackLog) (rows : Reps) :=
  ∀ (e : PackEntry) v, OwnedEntry p h b atoms log v e →
    ∀ row, rows.get e.pid = some row → ∀ (j : Nat) (s : Slot) l off, row[j]? = some s →
    listGet e.slotVals j = some (.ptr l off) → TargetLive b e s.target →
      ∃ blk, h.raw.getBlock l = some blk ∧ blk.alive = true

private theorem target_nonempty {target} (live : TargetLive b e target) : target ≠ none :=
  fun eq => by subst target; exact live

private theorem target_points (idx : index p = some env) :
    PointsToLive p h b atoms log env.reps := by
  apply Storage.indexed_rows idx
  · intro e _ _ _ get
    have nil (k n : Nat) : Table.read (α := Array Slot) k n .nil = none := by cases n <;> rfl
    rw [Table.get,nil] at get; cases get
  intro rows k pd slots ih decl st e v owned row hr
  by_cases same : e.pid = k
  · rw [same,Table.get_put_same] at hr; cases hr
    intro j s l off hit value live
    rw [List.getElem?_toArray] at hit
    obtain ⟨d,a,sat,vis⟩ := owned.unfold
    cases Option.some.inj (sat.decl.symm.trans (same.symm ▸ decl))
    obtain ⟨_,_,vs,_⟩ := sat.payload
    have find {ts xs i past} (pl : ConcPayloadSat p h.raw b past i ts xs)
        (gx : listGet xs j = some (.ptr l off)) : ∃ ty, listGet ts j = some ty := by
      clear value hit
      induction pl generalizing j with
      | nil => cases j <;> cases gx
      | pad _ ih => cases j with
        | zero => cases gx
        | succ j => exact ih j gx
      | cons _ _ ih => cases j with
        | zero => exact ⟨_,rfl⟩
        | succ j => exact ih j gx
    obtain ⟨_,gt⟩ := find vs value
    have val := payload_at (h := h) vs gt value
    rw [listGet_eq,List.getElem?_map] at gt
    obtain ⟨ty,atV,rfl⟩ := unmap gt
    obtain ⟨ptr,unused,sub⟩ := vis _ _ _ ((listGet_eq _ _).trans atV) value
    obtain ⟨z,ok,eq⟩ := target_slot st (List.mem_of_getElem? ((listGet_eq _ _).symm.trans sat.arm))
      atV hit (target_nonempty live)
    rw [← eq] at live
    cases ty <;> try cases ok <;> try cases live
    case bits rep => cases rep <;> cases ok <;> cases live
    case ptr t o x y =>
      cases o with
      | cell =>
        rw [slot] at ok
        split at ok <;> cases ok; cases live
      | pool r dep =>
        cases dep <;> try cases ok
        rw [slot] at ok
        split at ok
        · rename_i strict
          obtain ⟨_,key,up⟩ := live_target ok live
          obtain ⟨_,_,_,id,lo,hi,_,back⟩ := ptr
          cases Option.some.inj (key.symm.trans id)
          obtain ⟨_,get,alive,_⟩ := (back up).block
          exact ⟨_,get,alive (slot_strict (h := h) sat strict lo hi)⟩
        cases ok
    case closure =>
      obtain ⟨_,key,up⟩ := live_target ok live
      obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,id,spec,_,_,back⟩ := ptr
      cases Option.some.inj (key.symm.trans id)
      obtain ⟨_,get,alive,_⟩ := (back up).block
      exact ⟨_,get,alive (Nat.lt_add_of_pos_right spec.pos)⟩
    case packSlot k ps pv n dep owner =>
      cases dep <;> cases owner <;> try cases ok
      obtain ⟨inner,ref,atS,hid,_⟩ := sub _ _ _ _ _ _ rfl
      obtain ⟨_,_,_,pid,resolve⟩ := ref.toLogRef
      obtain ⟨row,get,rest⟩ := option_bind_some ok
      obtain ⟨slot,look,run⟩ := option_bind_some rest
      apply ih inner v (hid rfl) row (pid.symm ▸ get) n slot _ _ look atS
      cases target : slot.target with
      | none => rw [target] at run; cases run; rw [target] at live; cases live
      | some t =>
        cases t with
        | static => trivial
        | param i =>
          rw [target] at run
          obtain ⟨r,arg,action⟩ := option_bind_some run
          obtain ⟨_,pool,out⟩ := option_bind_some action
          cases out
          obtain ⟨q,key,on⟩ := live_target pool live
          rw [listGet_eq] at arg
          have atR := (List.getElem?_map (f := e.ref) (l := ps) (i := i)).trans
            (congrArg (Option.map e.ref) arg)
          obtain ⟨_,find,name⟩ := (mapM_inv resolve).2 i _ atR
          cases Option.some.inj (name.symm.trans key)
          exact ⟨_,(listGet_eq _ _).trans find,on⟩
  rw [Table.get_put_ne _ _ same] at hr
  exact ih e v owned row hr

private def containsAddr (addr : Nat) (b : AllocBlock) :=
  b.alive && b.baseAddr ≤ addr && addr < b.baseAddr + b.size

private theorem unique_addr {heap : RawHeap} {addr blk}
    (wf : heap.wellFormed ww = true) (mem : blk ∈ heap.blocks) (hit : containsAddr addr blk = true) :
    heap.blocks.filter (containsAddr addr) = [blk] := by
  obtain ⟨bs,n,st,code⟩ := heap
  induction bs with
  | nil => cases mem
  | cons x xs ih =>
    let tail := RawHeap.mk xs n st code
    change (decide (x.loc < n) && x.bytes.length == x.size && x.align > 0 &&
      0 < x.baseAddr && x.baseAddr % x.align == 0 && x.baseAddr + x.size < ww.maxAddr &&
      (!x.isStatic || (x.alive && !x.isStack)) &&
      (xs.all fun a => a.loc != x.loc && (!a.alive || !x.alive ||
        a.baseAddr+a.size ≤ x.baseAddr || x.baseAddr+x.size ≤ a.baseAddr)) &&
      tail.wellFormed ww) = true at wf
    obtain ⟨prev,rest⟩ := (Bool.and_eq_true _ _).mp wf
    have disjoint (a) (m : a ∈ xs) (ha : containsAddr addr a = true) (hx : containsAddr addr x = true) :
        False := by
      have sep := ((Bool.and_eq_true _ _).mp (all_at ((Bool.and_eq_true _ _).mp prev).2 _ m)).2
      simp only [containsAddr,Bool.and_eq_true,decide_eq_true_iff] at ha hx
      rw [ha.1.1,hx.1.1] at sep
      rcases (Bool.or_eq_true _ _).mp sep with left | right
      · have le := of_decide_eq_true (((Bool.or_eq_true _ _).mp left).resolve_left (by decide))
        exact Nat.not_lt_of_ge (Nat.le_trans le hx.1.2) ha.2
      exact Nat.not_lt_of_ge (Nat.le_trans (of_decide_eq_true right) ha.1.2) hx.2
    change (x::xs).filter _ = _
    rw [List.filter_cons]
    cases mem with
    | head =>
      rw [ite_eq_left hit]
      have empty (ys : List AllocBlock) (sub : ∀ a ∈ ys, a ∈ xs) :
          ys.filter (containsAddr addr) = [] := by
        induction ys with
        | nil => rfl
        | cons a ys ih =>
          rw [List.filter_cons,ite_eq_right (fun eq => disjoint _ (sub _ (.head _)) eq hit)]
          exact ih (fun _ m => sub _ (.tail _ m))
      rw [empty xs (fun _ => id)]
    | tail _ m =>
      rw [ite_eq_right (disjoint _ m hit)]
      exact ih rest m

private theorem resolve_word {heap : RawHeap} {l off w blk}
    (wf : heap.wellFormed ww = true) (get : heap.getBlock l = some blk) (up : blk.alive = true)
    (enc : heap.ptrWord ww l off = some w) :
    Conc.resolvePtr heap w = some (.ptr l off) ∧ off < blk.size := by
  obtain ⟨_,hit,rest⟩ := option_bind_some enc
  cases Option.some.inj (get.symm.trans hit)
  obtain ⟨_,test,out⟩ := option_bind_some rest
  cases out
  have guardOk := passed test
  simp only [Bool.and_eq_true,decide_eq_true_iff] at guardOk
  obtain ⟨⟨lt,_⟩,bound⟩ := guardOk
  have member : blk ∈ heap.blocks := by
    obtain ⟨xs,n,ss,cs⟩ := heap
    clear wf hit enc
    induction xs with
    | nil => cases get
    | cons x xs ih =>
      change (if x.loc = l then some x else (RawHeap.mk xs n ss cs).getBlock l) = some blk at get
      split at get
      · cases get; exact .head _
      exact .tail _ (ih get)
  have addr := unique_addr (addr := blk.baseAddr+off) wf member (by
    simp only [containsAddr,Bool.and_eq_true,decide_eq_true_iff]
    exact ⟨⟨up,Nat.le_add_right _ _⟩,Nat.add_lt_add_left lt _⟩)
  refine ⟨?_,lt⟩
  rw [Conc.resolvePtr,uint64_toNat_ofNat_lt (Nat.lt_of_lt_of_le bound ww.maxAddr_le_u64)]
  unfold containsAddr at addr
  rw [addr]
  dsimp only
  rw [found_loc get,Nat.add_sub_cancel_left] <;> rfl

private theorem decode_word_slot {heap : RawHeap} {rep x word}
    (wf : heap.wellFormed ww = true) (kind : rep = SlotRep.ptr ∨ rep = .optPtr)
    (enc : heap.slotWord ww rep x = some word)
    (alive : ∀ l off, x = .ptr l off → ∃ blk, heap.getBlock l = some blk ∧ blk.alive = true) :
    Conc.decodeSlotBytes ww heap [rep] (encodeWidth ww.intWidth word) = some [x] ∧
    ∀ l off, x = .ptr l off → ∃ blk, heap.getBlock l = some blk ∧ blk.alive = true ∧ off < blk.size := by
  have len : (encodeWidth ww.intWidth word).length = ww.byteWidth := encodeWidth_length ..
  have take : (encodeWidth ww.intWidth word).take ww.byteWidth = encodeWidth ww.intWidth word := List.take_of_length_le (Nat.le_of_eq len)
  have drop : (encodeWidth ww.intWidth word).drop ww.byteWidth = [] := List.drop_eq_nil_of_le (Nat.le_of_eq len)
  rw [Conc.decodeSlotBytes,take,drop,decodeWidth_encodeWidth,WordWidth.trunc64_word (RawHeap.slotWord_bound enc),Option.bind_eq_bind,Option.bind_some]
  cases x with
  | ptr l off =>
    obtain ⟨blk,get,up⟩ := alive _ _ rfl
    have pw : heap.ptrWord ww l off = some word := by rcases kind with rfl|rfl <;> exact enc
    obtain ⟨resolve,lt⟩ := resolve_word wf get up pw
    refine ⟨?_,?_⟩
    · have nz := slot_nz (heap := heap) (x := .ptr l off) (.inl rfl) pw
      rcases kind with rfl|rfl
      · dsimp only; rw [resolve]; rfl
      dsimp only
      rw [ite_eq_right (show (word.toNat == 0) ≠ true from fun eq => nz (Nat.beq_eq.mp eq)),resolve]; rfl
    intro _ _ eq; cases eq; exact ⟨_,get,up,lt⟩
  | word w =>
    rcases kind with rfl|rfl
    · cases enc
    rw [RawHeap.slotWord] at enc
    split at enc <;> try contradiction
    rename_i zero
    cases enc
    have eq : word = 0 := UInt64.toNat_inj.mp zero
    subst word
    exact ⟨rfl,fun _ _ h => nomatch h⟩
  | _ => rcases kind with rfl|rfl <;> cases enc

private theorem entry_values (own : OwnedEntry p h b atoms log v e)
    (sat : ConcEntrySat p h.raw b log e pd arm) :
    ∀ j ty x, listGet arm.valTypes j = some ty → listGet e.slotVals j = some x →
      ValVisible p h b atoms log e.armInst v v (ty.mapPool e.ref) x := by
  obtain ⟨_,_,other,all⟩ := own.unfold
  cases Option.some.inj (sat.decl.symm.trans other.decl)
  cases Option.some.inj (sat.arm.symm.trans other.arm)
  intro j ty x gt gx
  obtain ⟨ptr,tag,slot⟩ := all j ty x gt gx
  generalize ty.mapPool e.ref = u at *
  cases u <;> try exact ptr
  case packTag k ps pv owner =>
    obtain ⟨_,_,rfl,ref,arm,owned,ro⟩ := tag _ _ _ _ rfl
    refine ⟨_,ref,arm,?_⟩
    cases owner with
    | own => exact owned rfl
    | ro => exact ro _ rfl
  case packSlot k ps pv n dep owner =>
    obtain ⟨_,ref,hit,owned,ro⟩ := slot _ _ _ _ _ _ rfl
    dsimp only [ValVisible]
    rw [ite_self]
    refine ⟨_,ref,hit,?_⟩
    cases owner with
    | own => exact owned rfl
    | ro => exact ro _ rfl
  all_goals cases x <;> exact ptr

private theorem atomic_pointer {row rep target bytes} (idx : index p = some env)
    (wf : h.raw.wellFormed p.wordWidth = true) (own : OwnedEntry p h b atoms log v e)
    (get : env.reps.get e.pid = some row) (one : row.toList = [⟨rep,some target⟩])
    (kind : rep = SlotRep.ptr ∨ rep = .optPtr) (live : TargetLive b e (some target))
    (enc : h.raw.slotBytes p.wordWidth [rep] e.slotVals = some bytes) :
    Conc.decodeSlotBytes p.wordWidth h.raw [rep] bytes = some e.slotVals ∧
      ∀ l off, RawVal.ptr l off ∈ e.slotVals →
        ∃ blk, h.raw.getBlock l = some blk ∧ blk.alive = true ∧ off < blk.size := by
  cases eq : e.slotVals with
  | nil => rw [eq] at enc; cases enc
  | cons x xs =>
    rw [eq] at enc
    obtain ⟨w,word,tail⟩ := option_bind_some enc
    obtain ⟨_,nil,last⟩ := option_bind_some tail
    cases xs <;> cases nil
    cases last
    rw [List.append_nil]
    have gs : row[0]? = some ⟨rep,some target⟩ := by rw [← Array.getElem?_toList,one]; rfl
    obtain ⟨dec,ok⟩ := decode_word_slot wf kind word (fun _ _ same =>
      target_points idx e v own row get 0 _ _ _ gs (by rw [eq,same]; rfl) live)
    refine ⟨dec,?_⟩
    intro l off m
    cases m with
    | head => exact ok _ _ rfl
    | tail _ bad => cases bad

private def ResolvedAtomic (i : Inst) (ty : AtomicTy PoolRef) (a : AtomicTy Nat) : Prop :=
  match ty with
  | .scalar w => a = .scalar w
  | .pair128 t => a = .pair128 t
  | .ptr pid ps => ∃ qs, ps.mapM i.poolId = some qs ∧ a = .ptr pid qs

private inductive PhaseTy (p : Prog) (env : Env) (i : Inst) :
    AtomicTy PoolRef → E → AtomicTy Nat → ElemTy Nat → Prop where
  | scalar (w) : PhaseTy p env i (.scalar w) (.bits (.int w)) (.scalar w) (.bits (.int w))
  | pair {t cl} : p.schema.lookup? t = some cl → cl.byteSize = 16 → cl.align = 16 →
      cl.poolArity = 0 → ElemTy.isPod p.schema (.data (P := PoolRef) t []) = true →
      PhaseTy p env i (.pair128 t) (.data t []) (.pair128 t) (.data t [])
  | ptr {k ps qs pd row rep target} :
      env.packIndex.get k = some pd → pd.isCopy = true →
      ps.length = pd.poolArity → ps.length ≤ 1 →
      env.reps.get k = some row → row.toList = [⟨rep,some target⟩] →
      (rep = SlotRep.ptr ∨ rep = .optPtr) → ps.mapM i.poolId = some qs →
      (∀ j, target = .param j → ∃ q, listGet qs j = some q) →
      PhaseTy p env i (.ptr k ps) (.pack k ps [rep]) (.ptr k qs) (.pack k qs [rep])

variable {ty : AtomicTy PoolRef} {et : E} {atTy : AtomicTy Nat} {u : ElemTy Nat}

private theorem phase_ty {x is} (idx : index p = some env)
    (atom : atomicElem env ty = some et) (auth : authorities env x et is = true)
    (ok : (∃ u, resolveElem i.poolId et = some u) ∨ ∃ atTy, ResolvedAtomic i ty atTy) :
    ∃ atTy u, PhaseTy p env i ty et atTy u := by
  cases ty with
  | scalar w => rw [atomicElem] at atom; split at atom <;> cases atom; exact ⟨_,_,.scalar w⟩
  | pair128 t =>
    obtain ⟨cl,get,rest⟩ := option_bind_some atom
    obtain ⟨_,test,out⟩ := option_bind_some rest
    cases out
    have q := passed test
    simp only [Bool.and_eq_true] at q
    obtain ⟨⟨⟨⟨_,size⟩,al⟩,arity⟩,pod⟩ := q
    rw [(index_sound idx).prog] at pod
    exact ⟨_,_,.pair ((index_layouts idx _).symm.trans get)
      (Nat.beq_eq.mp size) (Nat.beq_eq.mp al) (Nat.beq_eq.mp arity) pod⟩
  | ptr k ps =>
    obtain ⟨pd,get,rest⟩ := option_bind_some atom
    obtain ⟨_,test,rest⟩ := option_bind_some rest
    obtain ⟨row,hit,out⟩ := option_bind_some rest
    have q := passed test
    simp only [Bool.and_eq_true] at q
    obtain ⟨⟨copy,len⟩,le⟩ := q
    split at out <;> try contradiction
    rename_i rep target one
    obtain ⟨_,guardRep,res⟩ := option_bind_some out
    cases res
    have kind := passed guardRep
    simp only [Bool.or_eq_true,decide_eq_true_iff] at kind
    have mapped : ∃ qs, ps.mapM i.poolId = some qs := by
      rcases ok with ⟨_,r⟩ | ⟨_,q,ids,_⟩
      · obtain ⟨_,ids,_⟩ := option_bind_some r; exact ⟨_,ids⟩
      exact ⟨_,ids⟩
    obtain ⟨qs,ids⟩ := mapped
    refine ⟨_,_,.ptr get copy (Nat.beq_eq.mp len) (of_decide_eq_true le) hit one kind ids ?_⟩
    intro j eq
    subst target
    unfold authorities at auth
    have present {α} {x : Option α} (yes : x.isSome = true) : ∃ a, x = some a := by
      cases x with
      | none => cases yes
      | some a => exact ⟨a,rfl⟩
    obtain ⟨_,run⟩ := present auth
    obtain ⟨_,lookup,_⟩ := option_bind_some run
    obtain ⟨_,found,run⟩ := option_bind_some lookup
    cases Option.some.inj (hit.symm.trans found)
    rw [one] at run
    dsimp only [List.filterMap] at run
    rw [Verify.mapM_cons] at run
    obtain ⟨_,arg,_⟩ := option_bind_some run
    rw [listGet_eq] at arg ⊢
    obtain ⟨_,atQ,_⟩ := (mapM_inv ids).2 _ _ arg
    exact ⟨_,atQ⟩

private theorem PhaseTy.facts (form : PhaseTy p env i ty et atTy u) (idx : index p = some env) :
    resolveElem i.poolId et = some u ∧ ResolvedAtomic i ty atTy ∧
    (ty.byteWidth p.wordWidth) = (atTy.byteWidth p.wordWidth) ∧ 0 < (ty.byteWidth p.wordWidth) ∧
    u.byteSize? p.wordWidth p.schema = some (ty.byteWidth p.wordWidth) ∧ u.align? p.wordWidth p.schema = some (ty.byteWidth p.wordWidth) ∧
    et.isCopy p.schema p.packs = true ∧ AtomicObjectElemOk p atTy u := by
  cases form with
  | scalar w => exact ⟨rfl,rfl,rfl,w.byteWidth_pos,rfl,rfl,rfl,rfl⟩
  | pair cl size al _ pod =>
    refine ⟨rfl,rfl,rfl,Nat.zero_lt_succ _,?_,?_,(plain_of_pod pod).2,rfl⟩
    · rw [ElemTy.byteSize?,cl,Option.map_some,size]; rfl
    rw [ElemTy.align?,cl,Option.map_some,al]; rfl
  | ptr get cp ar bound row one kind ids _ =>
    refine ⟨by rw [resolveElem,ids]; rfl,⟨_,ids,rfl⟩,rfl,p.wordWidth.byteWidth_pos,congrArg some (Nat.one_mul _),rfl,?_,?_⟩
    · change (p.packs.lookup? _).any PackDecl.isCopy = true
      rw [← index_packs idx,get]; exact cp
    intro e eq
    cases Option.some.inj (idx.symm.trans eq)
    exact ⟨_,_,_,_,get,cp,(mapM_inv ids).1.trans ar,
      Nat.le_trans (Nat.le_of_eq (mapM_inv ids).1) bound,row,one,kind,rfl⟩

private theorem PhaseTy.unique {other} (form : PhaseTy p env i ty et atTy u)
    (link : ResolvedAtomic i ty other) : other = atTy := by
  cases form with
  | scalar | pair => exact link
  | ptr _ _ _ _ _ _ _ ids _ =>
    obtain ⟨_,other,eq⟩ := link
    cases Option.some.inj (ids.symm.trans other)
    exact eq

private theorem read_size {heap : RawHeap} {l o n bs} (read : heap.readBytes l o n = some bs) :
    bs.length = n := by
  unfold RawHeap.readBytes at read
  split at read
  · contradiction
  rename_i blk get
  split at read
  · rename_i ok
    have le : n ≤ (blk.bytes.drop o).length := by
      rw [List.length_drop,ok.2.2]; exact Nat.le_sub_of_add_le' ok.2.1
    rw [← List.length_take_of_le le]
    generalize (blk.bytes.drop o).take n = xs at read ⊢
    induction xs generalizing bs with
    | nil => cases read; rfl
    | cons hd xs ih =>
      cases hd with
      | none => cases read
      | some x =>
        change Option.map (x :: ·) _ = some bs at read
        obtain ⟨_,tail,rfl⟩ := unmap read
        exact congrArg Nat.succ (ih tail)
  contradiction

private theorem encoded {bs : List UInt8} {w : IntWidth} (len : bs.length = w.byteWidth) :
    ∃ x, bs = encodeWidth w x := by
  have eq : decodeWidth w bs = some (UInt64.ofNat (decodeBytesNat bs)) := by
    rw [decodeWidth,ite_eq_left (show (bs.length == w.byteWidth) = true from Nat.beq_eq.mpr len)]
  exact ⟨_,(encodeWidth_decodeWidth eq).symm⟩

private theorem PhaseTy.encode {tid frame l o}
    (form : PhaseTy p env i ty et atTy u) (idx : index p = some env)
    (sc : schemaOK env = true) (wf : h.raw.wellFormed p.wordWidth = true)
    (vis : ElemVisible p h b atoms log (OwnedEntry p h b atoms log) tid frame v true l o u .empty) :
    ∃ bs, h.raw.readBytes l o (ty.byteWidth p.wordWidth) = some bs ∧
      ∀ msg : MemMsg, msg.bytes = bs → msg.relView = v → AtomicEncoding p h log b atoms msg atTy u := by
  cases form with
  | scalar w =>
    cases vis with
    | bits read => exact ⟨_,read,fun _ eq _ => ⟨rfl,encoded (eq ▸ read_size read)⟩⟩
  | @pair t cl get sz _ _ pod =>
    have size : (ElemTy.data (P := Nat) t []).byteSize? p.wordWidth p.schema = some 16 := by
      rw [ElemTy.byteSize?,get,Option.map_some,sz]
    have init := plain_initialized idx sc (plain_of_pod (p := p) pod).1
      (resolve := i.poolId) rfl size vis
    obtain ⟨bs,read⟩ := read_initialized (by decide : 0 < 16) init
    have len := read_size read
    obtain ⟨x,left⟩ := encoded (w := .u64) (bs := bs.take 8) (by rw [List.length_take,len]; rfl)
    obtain ⟨y,right⟩ := encoded (w := .u64) (bs := bs.drop 8) (by rw [List.length_drop,len]; rfl)
    refine ⟨_,read,fun msg eq _ => ⟨rfl,x,y,?_⟩⟩
    rw [eq,← left,← right,List.take_append_drop]
  | @ptr k ps qs pd row rep target get cp ar bound reps one kind ids param =>
    generalize WorldPerm.empty = world at vis
    cases vis with
    | @pack _ _ _ _ en _ _ _ _ _ hit sat dom _ disc count slot read _ owned =>
      rw [show [rep].length * p.wordWidth.byteWidth = p.wordWidth.byteWidth from Nat.one_mul _] at read
      refine ⟨_,read,?_⟩
      intro msg eq rel
      cases rel
      refine ⟨_,_,_,_,_,rfl,hit,sat,rfl,dom,disc,kind,slot.trans (congrArg some eq.symm),owned,?_⟩
      intro live
      have tgt : TargetLive b en (some target) := by
        cases target with
        | static => trivial
        | param j =>
          obtain ⟨q,atQ⟩ := param j rfl
          exact ⟨q,by rw [← dom.eq]; exact atQ,live _ (List.mem_of_getElem? ((listGet_eq _ _).symm.trans atQ))⟩
      obtain ⟨dec,blocks⟩ := atomic_pointer idx wf owned reps one kind tgt slot
      exact ⟨eq.symm ▸ dec,blocks,entry_values owned sat⟩

private theorem PhaseTy.decode {tid frame l o obj} {msg : MemMsg}
    (form : PhaseTy p env i ty et atTy u) (idx : index p = some env)
    (sc : schemaOK env = true)
    (read : h.raw.readBytes l o (ty.byteWidth p.wordWidth) = some msg.bytes)
    (shape : AtomicObjectElemOk p atTy obj)
    (enc : AtomicEncoding p h log b atoms msg atTy obj) (seen : msg.relView.le v) :
    ElemVisible p h b atoms log (OwnedEntry p h b atoms log) tid frame v false l o u .empty := by
  cases form with
  | scalar => exact .bits read
  | @pair t cl get sz _ ar pod =>
    have size : (ElemTy.data (P := Nat) t []).byteSize? p.wordWidth p.schema = some 16 := by
      rw [ElemTy.byteSize?,get,Option.map_some,sz]
    have valid : validElem env (.data (P := PoolRef) t []) = true := by
      rw [validElem,index_layouts idx,get,Option.any_some,ar]; rfl
    exact initialized_plain idx sc (plain_of_pod (p := p) pod).1 (resolve := i.poolId)
      rfl valid size (by decide) (initialized_read read)
  | @ptr k ps qs pd row rep target get cp ar bound reps one kind ids param =>
    obtain ⟨_,e,_,a,rep',objEq,hit,sat,id,dom,disc,_,slot,own,_⟩ := enc
    obtain ⟨_,_,_,_,_,_,_,_,rp,rowEq,_,eq⟩ := shape env idx
    cases Option.some.inj (reps.symm.trans rp)
    cases one.symm.trans rowEq
    cases eq.symm.trans objEq
    subst k
    cases Option.some.inj (sat.decl.symm.trans ((index_packs idx _).symm.trans get))
    have noHidden := all_at (show pd.arms.all (fun a => a.hiddenCaps.isEmpty) = true from cp)
      _ (List.mem_of_getElem? ((listGet_eq _ _).symm.trans sat.arm))
    have nil : a.hiddenCaps = [] := by cases eq : a.hiddenCaps <;> rw [eq] at noHidden <;> first | rfl | cases noHidden
    have count : [rep].length = pd.slotCount := by
      have n := sat.count
      cases eq : e.slotVals with
      | nil => rw [eq] at slot; cases slot
      | cons x xs =>
        rw [eq] at slot n
        obtain ⟨_,_,tail⟩ := option_bind_some slot
        obtain ⟨_,done,_⟩ := option_bind_some tail
        cases xs <;> cases done; exact n.symm.symm
    rw [← sat.cartesian cp]
    have len : [rep].length * p.wordWidth.byteWidth = p.wordWidth.byteWidth := Nat.one_mul _
    refine .pack hit sat (dom.mono_view seen) (fun _ _ => dom.eq) disc count slot (by rw [len]; exact read) ?_ (own.mono seen)
    rw [PackEntry.caps,nil,sat.cartesian cp]; exact .nil

/- The changed interval is exclusive. All surviving resources, including
   hidden payloads in the pool table, factor through the complementary world. -/
variable {r : ByteRange} {msgs : List MemMsg} {phases : AtomicPhaseMap}
  {spare w gw : WorldPerm} {tab : AtomicTable} {n l o : Nat}

private def inside (r : ByteRange) (l k : Nat) := l = r.loc ∧ r.lo ≤ k ∧ k < r.hi

private def repaint (h : ViewHeap) (msgs : List MemMsg) (phases : AtomicPhaseMap) :=
  {h with msgs, phases}

private structure PhaseFrame (s : ConcState) (g : ConcGhost) (r : ByteRange) (spare : WorldPerm)
    (msgs : List MemMsg) (phases : AtomicPhaseMap) (tab : AtomicTable) : Prop where
  pool : Factor g.poolWorld spare
  total : Factor spare g.globalWorld
  free : ∀ j, r.lo ≤ j → j < r.hi → spare.lookup (.slot r.loc j) = .empty
  dyn : ∀ blk, s.heap.raw.getBlock r.loc = some blk → blk.isStatic = false
  time : ∀ k j, ¬ inside r k j → (repaint s.heap msgs phases).maxTs k j = s.heap.maxTs k j
  retain : ∀ k ob, g.atoms.find? k = some ob → ¬ inside r ob.loc ob.phase.off →
    tab.find? k = some ob

private theorem PhaseFrame.stable (fr : PhaseFrame s g r spare msgs phases tab)
    (part : Factor w spare) {k j} (nz : w.lookup (.slot k j) ≠ .empty) :
    (repaint s.heap msgs phases).maxTs k j = s.heap.maxTs k j := by
  apply fr.time
  rintro ⟨rfl,lo,hi⟩
  exact part.lookup nz (fr.free _ lo hi)

private theorem PhaseFrame.seen (fr : PhaseFrame s g r spare msgs phases tab)
    (part : Factor w spare) (vis : WorldVisible s.heap w v) :
    WorldVisible (repaint s.heap msgs phases) w v := by
  intro k j rd
  have nz : w.lookup (.slot k j) ≠ .empty := by
    intro eq; rw [eq] at rd; rcases rd with bad|bad <;> cases bad
  rw [fr.stable part nz]; exact vis _ _ rd

private theorem phase_den {tid frame c lo hi q}
    (br : i.byteRange c lo hi = some r)
    (den : denoteFlatCap p.wordWidth i tid frame (.atomic ty c lo hi q) = some w) :
    ∃ d, r.lo + (ty.byteWidth p.wordWidth) = r.hi ∧ w = r.world (.atomic d (r.lo,(ty.byteWidth p.wordWidth))) ∧
      i.evalShare q = some d := by
  obtain ⟨_,eq,rest⟩ := option_bind_some den
  cases Option.some.inj (br.symm.trans eq)
  obtain ⟨_,test,tail⟩ := option_bind_some rest
  obtain ⟨_,get,out⟩ := option_bind_some tail
  cases out
  exact ⟨_,Nat.beq_eq.mp (passed test),rfl,get⟩

private theorem in_range {j n : Nat} : j ∈ List.range n ↔ j < n := by
  induction n with
  | zero => exact ⟨fun h => False.elim (List.not_mem_nil h),fun h => False.elim (Nat.not_lt_zero _ h)⟩
  | succ n ih =>
    rw [List.range_succ,List.mem_append,List.mem_singleton,ih]
    exact ⟨fun h => Nat.lt_succ_of_le (h.elim Nat.le_of_lt Nat.le_of_eq),
      fun h => Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h)⟩

private theorem object_bytes {a : AtomicPhaseMap} {ph : AtomicPhase}
    (hit : a.lookupObject l ph.off ph.width = some ph) :
    0 < ph.width ∧ ∀ j, ph.off ≤ j → j < ph.off + ph.width → a.active.find? (l,j) = some ph := by
  obtain ⟨_,_,rest⟩ := option_bind_some hit
  obtain ⟨_,ok,rest⟩ := option_bind_some rest
  obtain ⟨_,valid,ret⟩ := option_bind_some rest
  cases ret
  refine ⟨(passed ok).2.2,?_⟩
  intro j lo hi
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le lo
  exact of_decide_eq_true (all_at (passed valid) d (in_range.mpr (Nat.lt_of_add_lt_add_left hi)))

private theorem PhaseFrame.transfer (fr : PhaseFrame s g r spare msgs phases tab)
    (old : ConcGhost.Valid p types s env g) :
    Transfer p s.heap (repaint s.heap msgs phases) g.pools g.pools g.atoms tab g.log
      (fun w => Factor w spare) := by
  have hs := old.heap _ (packLogExt_refl _) old.history
  have sub : ∀ pid pe, g.pools.find? pid = some pe → ∀ w ∈ pe.worlds, Factor w spare := by
    intro pid pe hit w mem
    obtain ⟨_,prod,part⟩ := pool_factor old.separated.pools hit
    exact (Factor.trans (product_member mem prod) part).trans fr.pool
  have paid : ∀ pid pe, g.pools.find? pid = some pe → ∀ w, Factor w spare → ∀ k j,
      w.lookup (.reclaim pid k j) ≠ .empty →
      (repaint s.heap msgs phases).maxTs k j = s.heap.maxTs k j := by
    intro pid pe hit w part k j used
    obtain ⟨_,mem,nz⟩ := ticket_clean (r := ⟨k,0,0⟩) ((part.trans fr.total).lookup used)
      (hs.loans.tickets _ _ hit)
    exact fr.stable (sub _ _ hit _ mem) nz
  refine ⟨rfl,⟨_,PCM.op_unit_left _⟩,fun op ok =>
    ⟨Factor.trans ⟨_,op⟩ ok,(Factor.right op).trans ok⟩,fun _ _ d => d,
    fun _ _ _ _ _ _ up => up,?_,?_,?_,?_,?_,fun hit _ => ⟨_,hit,rfl⟩,
    fun hit up _ => ⟨_,hit,up,rfl,rfl,fun _ eq => eq,fun _ m => m⟩,?_⟩
  · intro tid frame v i cap w part den sat lk
    cases cap with
    | atomic t c lo hi q =>
      obtain ⟨k,ob,z,get,br,loc,off,width,link⟩ := lk
      refine ⟨k,ob,z,fr.retain k ob get ?_,br,loc,off,width,link⟩
      obtain ⟨_,len,rfl,_⟩ := phase_den br den
      have pos := (object_bytes (hs.atomic.objects k ob get).2.2.2).1
      rw [width] at pos
      have nz := part.lookup (k := .slot z.loc z.lo) (by
        rw [occupied (Nat.le_refl _) (len ▸ Nat.lt_add_of_pos_right pos)]; intro h; cases h)
      rw [loc,off]
      rintro ⟨eq,a,b⟩
      rw [eq] at nz
      exact nz (fr.free _ a b)
    | reclaim pr ty c lo hi m =>
      obtain ⟨pid,pe,et,z,id,get,res,br,link⟩ := lk
      refine ⟨pid,pe,et,z,id,get,res,br,?_⟩
      cases mode : pe.mode <;> rw [mode] at link <;> cases m <;> try exact link
      refine ⟨link.1,?_⟩
      intro j a b
      have eq := issue (p := p) (ty := ty) (tid := tid) (frame := frame) (m := .uninit) (q := .uninit)
        id br (Nat.le_of_lt (Nat.lt_of_le_of_lt a b)) (fun _ => rfl)
      cases Option.some.inj (eq.symm.trans den)
      rw [paid _ _ get _ part z.loc j (by
        rw [ticket,SortedFinMap.lookup_range_in _ (Key.reclaim_strictMono _ _) a b]
        intro h; cases h)]
      exact link.2 j a b
    | _ => exact lk
  · intro tid frame v i pr ty c lo hi q w pid pe sync z et part den id get mode sp rv disj
    exact ⟨_,get,mode,⟨fun j a b => by
      rw [paid _ _ get _ part _ _ (paid_byte den id sp.1 a b)]; exact rv.caught j a b⟩,disj⟩
  · intro tid frame v i pr ty c lo hi w pid pe sync z et inner es part den id get mode sp ran rv wv
    have kept := (owned_factor old.separated.pools get mode ran hs.loans).trans fr.pool
    exact ⟨_,get,mode,⟨fun j a b => by
      rw [paid _ _ get _ part _ _ (paid_byte den id sp.1 a b)]; exact rv.caught j a b⟩,
      fr.seen kept wv,kept,fun e m => (ran.bounds e m).1⟩
  · intro pid w v _ frozen vis
    refine ⟨frozen,?_⟩
    obtain ⟨_,_,_,_,_,_,get,_,_,prod,op⟩ := frozen
    obtain ⟨_,prod',part⟩ := pool_factor old.separated.pools get
    cases Option.some.inj (prod.symm.trans prod')
    have kept := (Factor.trans ⟨_,op⟩ part).trans fr.pool
    exact ⟨fr.seen kept vis,kept⟩
  · intro z v blk get st rv
    refine ⟨fun j a b => ?_⟩
    rw [fr.time _ _ (fun hit => by
      rw [hit.1] at get; cases st.symm.trans (fr.dyn _ get))]
    exact rv.caught j a b
  intro pid q pe l j _ _ hit live cover
  refine ⟨?_,_,hit,live,cover⟩
  rcases cover with ⟨rw,eq⟩ | ⟨w,mem,rd⟩
  · have mem : pe.rwBytes ∈ pe.worlds := by rw [PoolEntry.worlds,rw]; exact .head _
    exact Nat.le_of_eq (fr.stable (sub _ _ hit _ mem) (by rw [eq]; intro h; cases h))
  exact Nat.le_of_eq (fr.stable (sub _ _ hit _ mem) (by intro eq; rw [eq] at rd; cases rd))

private theorem PhaseFrame.heap (fr : PhaseFrame s g r spare msgs phases tab)
    (old : ConcGhost.Valid p types s env g)
    (ok : (repaint s.heap msgs phases).Consistent p.wordWidth)
    (max : s.heap.maxView.le (repaint s.heap msgs phases).maxView)
    (other : ∀ k, (∀ l j, k = .slot l j → inside r l j → False) → gw.lookup k = g.globalWorld.lookup k)
    (used : ∀ j, r.lo ≤ j → j < r.hi → g.globalWorld.lookup (.slot r.loc j) ≠ .empty)
    (atomic : AtomicTableWf p (repaint s.heap msgs phases) g.log g.pools tab)
    (slots : ∀ l j ph, phases.active.find? (l,j) = some ph →
      ∃ d, gw.lookup (.slot l j) = .atomic d (ph.off,ph.width)) :
    ConcHeapSat p {s with heap := repaint s.heap msgs phases} g.log g.pools tab gw := by
  have tr := fr.transfer old
  have hs := old.heap _ (packLogExt_refl _) old.history
  have pools := hs.loans
  have tickets := fun pid l j => other (.reclaim pid l j) (fun _ _ h => nomatch h)
  have keys : FreshKeys s.nextTid s.threads gw := by
    apply hs.toFreshKeys.change
    intro k hk
    apply other
    intro _ _ eq; subst k; cases hk
  refine ⟨keys,ok,hs.code,hs.history,⟨hs.heap.geometry,hs.heap.statics,?_,?_,?_,?_,
    fun v => by rw [other (.feat v) (fun _ _ h => nomatch h)]; exact hs.heap.featImm v⟩,
    ⟨pools.static,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩,atomic,slots,hs.positive,hs.water,
    View.trans hs.fence max,View.trans hs.sc max,fun _ _ h => View.trans (hs.sliceInitBound _ _ h) max,
    fun _ _ h => View.trans (hs.fieldOriginsBound _ _ h) max,
    fun v => by rw [other (.feat v) (fun _ _ h => nomatch h)]; exact hs.featSound v⟩
  · intro l j
    by_cases yes : l = r.loc ∧ r.lo ≤ j ∧ j < r.hi
    · obtain ⟨rfl,lo,hi⟩ := yes
      obtain ⟨_,hit,up,lt,_⟩ := hs.heap.slots _ _ (used _ lo hi)
      exact fun _ => ⟨_,hit,up,lt,fun st => by cases st.symm.trans (fr.dyn _ hit)⟩
    rw [other _ (by intro k i eq; cases eq; exact yes)]; exact hs.heap.slots l j
  · intro l; rw [other (.baseOwn l) (fun _ _ h => nomatch h)]; exact hs.heap.bases l
  · intro l; rw [other (.stackFrame l) (fun _ _ h => nomatch h)]; exact hs.heap.stacks l
  · intro k l j; rw [tickets]; exact hs.heap.tickets k l j
  · rw [other (.poolCap 0) (fun _ _ h => nomatch h)]; exact pools.staticCap
  · intro d m
    obtain ⟨_,hit,vis⟩ := pools.permanent d m
    exact ⟨_,hit,fun j f => tr.range tr.owned (vis j f) tr.unit⟩
  · intro k; rw [other (.poolCap k) (fun _ _ h => nomatch h)]; exact pools.authority k
  · intro k; rw [other (.poolDead k) (fun _ _ h => nomatch h)]; exact pools.destroyed k
  · intro k l j; rw [tickets]; exact pools.present k l j
  · intro pid pe hit
    have tk := pools.tickets _ _ hit
    unfold PoolEntry.Tickets at tk ⊢
    cases m : pe.mode <;> rw [m] at tk <;> exact ⟨tk.1,fun l i => (tickets _ l i).trans (tk.2 l i)⟩
  · intro pid pe hit rw
    obtain ⟨bound,wr⟩ := pools.writes _ _ hit rw
    refine ⟨View.trans bound max,?_⟩
    intro up z mem l j cov full
    obtain ⟨_,prod,sub⟩ := pool_factor old.separated.pools hit
    have part := (Factor.trans (product_member (show pe.rwBytes ∈ pe.worlds by
      rw [PoolEntry.worlds,rw]; exact .head _) prod) sub).trans fr.pool
    exact Nat.le_trans (Nat.le_of_eq (fr.stable part (by rw [full]; intro h; cases h)))
      (wr up z mem l j cov full)
  · intro pid pe sync hit mode e mem
    obtain ⟨bound,seen⟩ := pools.frozen _ _ _ hit mode e mem
    exact ⟨View.trans bound max,seen_bytes (fr.seen
      ((loan_factor old.separated.pools hit mode mem).trans fr.pool) seen.toWorldVisible) ok⟩
  intro pid pe hit
  have entry := pools.entries _ _ hit
  cases mode : pe.mode <;> rw [mode] at entry
  · refine ⟨entry.1,entry.2.1,entry.2.2.1,?_⟩
    intro up z m
    have sat := entry.2.2.2 up z m
    exact ⟨View.trans sat.view max,sat.block,sat.copy,sat.covered,
      fun j f => tr.range tr.owned (sat.initialized j f) tr.unit⟩
  refine ⟨entry.1,entry.2.1,entry.2.2.1,?_,entry.2.2.2.2⟩
  intro e m
  obtain ⟨pos,le,rest⟩ := entry.2.2.2.1 e m
  exact ⟨pos,View.trans le max,rest⟩

private theorem max_byte (v : View) {l j} (lo : o ≤ j) (hi : j < o+n) :
    v.get (l,j) ≤ v.maxRange l o n := by
  induction n generalizing o with
  | zero => exact False.elim (Nat.not_lt_of_le lo hi)
  | succ n ih =>
    rw [View.maxRange]
    by_cases eq : o = j
    · subst j; exact Nat.le_max_left _ _
    exact Nat.le_trans (ih (o := o+1) (Nat.lt_of_le_of_ne lo eq)
      (by rw [Nat.add_right_comm]; exact hi)) (Nat.le_max_right _ _)

private theorem max_eq {v v' : View}
    (eq : ∀ j, o ≤ j → j < o+n → v.get (l,j) = v'.get (l,j)) :
    v.maxRange l o n = v'.maxRange l o n := by
  induction n generalizing o with
  | zero => rfl
  | succ n ih =>
    rw [View.maxRange,View.maxRange,eq o (Nat.le_refl _) (Nat.lt_add_of_pos_right (Nat.zero_lt_succ _)),
      ih (o := o+1) (fun j lo hi => eq j (Nat.le_trans (Nat.le_succ _) lo)
        (by rw [Nat.add_right_comm] at hi; exact hi))]

private theorem lookup_complete {a : AtomicPhaseMap} {ph : AtomicPhase}
    (pos : 0 < ph.width)
    (hit : ∀ j, ph.off ≤ j → j < ph.off + ph.width → a.active.find? (l,j) = some ph) :
    a.lookupObject l ph.off ph.width = some ph := by
  have every := all_intro (xs := List.range ph.width)
    (f := fun j => decide (a.active.find? (l,ph.off+j) = some ph))
    (fun j m => decide_eq_true (hit _ (Nat.le_add_right _ _)
      (Nat.add_lt_add_left (in_range.mp m) _)))
  rw [AtomicPhaseMap.lookupObject,hit _ (Nat.le_refl _) (Nat.lt_add_of_pos_right pos)]
  change (guard (ph.off = ph.off ∧ ph.width = ph.width ∧ 0 < ph.width) >>= fun _ =>
    guard (_ = true) >>= fun _ => some ph) = _
  rw [show (guard (ph.off = ph.off ∧ ph.width = ph.width ∧ 0 < ph.width) : Option Unit) = some () from
    ite_eq_left ⟨rfl,rfl,pos⟩]
  change (guard (_ = true) >>= fun _ => some ph) = _
  rw [every]; rfl

private def Outside (r : ByteRange) (a : AtomicObjectEntry) :=
  ∀ j, a.phase.off ≤ j → j < a.phase.off + a.phase.width → ¬ inside r a.loc j

private structure Published (p : Prog) (s : ConcState) (g : ConcGhost) (r : ByteRange)
    (msgs : List MemMsg) (phases : AtomicPhaseMap) (cur : View)
    (dst : Perm) (k : Nat) (ob : AtomicObjectEntry) : Prop where
  id : ob.phase.phaseId = k
  loc : ob.loc = r.loc
  off : ob.phase.off = r.lo
  span : ob.phase.off + ob.phase.width = r.hi
  width : ob.phase.width = (ob.ty.byteWidth p.wordWidth)
  shape : AtomicObjectElemOk p ob.ty ob.elem
  token : dst = .atomic .one (ob.phase.off,ob.phase.width)
  fresh : s.heap.phases.generation < k
  lookup : phases.lookupObject ob.loc ob.phase.off ob.phase.width = some ob.phase
  message : ∃ m ∈ msgs, m.matchesObject ob.loc ob.phase.off ob.phase.width k = true ∧
    m.ts = (repaint s.heap msgs phases).maxTsRange ob.loc ob.phase.off ob.phase.width ∧
    s.heap.raw.readBytes ob.loc ob.phase.off ob.phase.width = some m.bytes ∧
    m.stamp.le cur ∧ m.relView.le cur ∧ AtomicEncoding p s.heap g.log g.pools g.atoms m ob.ty ob.elem ∧
    ∀ x ∈ msgs, x.isAtomic = true → x.phaseId = k → x = m

private structure PhaseChange (p : Prog) (s : ConcState) (g : ConcGhost) (r : ByteRange)
    (msgs : List MemMsg) (phases : AtomicPhaseMap) (tab : AtomicTable) (cur : View)
    (dst : Perm) : Prop where
  ok : (repaint s.heap msgs phases).Consistent p.wordWidth
  max : s.heap.maxView.le (repaint s.heap msgs phases).maxView
  bound : cur.le (repaint s.heap msgs phases).maxView
  time : ∀ k j, ¬ inside r k j → (repaint s.heap msgs phases).maxTs k j = s.heap.maxTs k j
  retain : ∀ k ob, g.atoms.find? k = some ob → ¬ inside r ob.loc ob.phase.off → tab.find? k = some ob
  objects : ∀ k ob, tab.find? k = some ob →
    (g.atoms.find? k = some ob ∧ Outside r ob) ∨ Published p s g r msgs phases cur dst k ob
  history : ∀ m ∈ s.heap.msgs, m ∈ msgs
  prior : ∀ m ∈ msgs, m.isAtomic = true → m.phaseId ≤ s.heap.phases.generation → m ∈ s.heap.msgs
  generation : ∀ m ∈ msgs, m.isAtomic = true → m.phaseId ≤ phases.generation
  activeGen : ∀ l j ph, phases.active.find? (l,j) = some ph → ph.phaseId ≤ phases.generation
  outside : ∀ l j, ¬ inside r l j → phases.active.find? (l,j) = s.heap.phases.active.find? (l,j)
  active : ∀ l j ph, phases.active.find? (l,j) = some ph →
    ∃ ob, tab.find? ph.phaseId = some ob ∧ ob.loc = l ∧ ob.phase = ph ∧
      ph.off ≤ j ∧ j < ph.off + ph.width

private theorem matching {m : MemMsg} {k} (eq : m.matchesObject l o n k = true) :
    m.isAtomic = true ∧ m.loc = l ∧ m.off = o ∧ m.bytes.length = n ∧ m.phaseId = k :=
  ⟨(Bool.and_eq_true _ _ |>.mp eq).1,of_decide_eq_true (Bool.and_eq_true _ _ |>.mp eq).2⟩

private theorem object_bound {k ob} (hs : AtomicTableWf p h log b atoms)
    (get : atoms.find? k = some ob) : k ≤ h.phases.generation := by
  obtain ⟨m,mem,matchObj,_⟩ := hs.latest _ _ get
  have eq := matching matchObj
  exact eq.2.2.2.2 ▸ hs.generation _ mem eq.1

variable {cur : View} {dst : Perm}

private theorem PhaseChange.table (ch : PhaseChange p s g r msgs phases tab cur dst)
    (old : ConcGhost.Valid p types s env g) (fr : PhaseFrame s g r spare msgs phases tab) :
    AtomicTableWf p (repaint s.heap msgs phases) g.log g.pools tab := by
  have hs := (old.heap _ (packLogExt_refl _) old.history).atomic
  have tr := fr.transfer old
  have prior : ∀ k ob, g.atoms.find? k = some ob → ∀ m ∈ msgs, m.isAtomic = true →
      m.phaseId = k → m ∈ s.heap.msgs :=
    fun k ob hit m mem atomic eq => ch.prior m mem atomic (eq.symm ▸ object_bound hs hit)
  refine ⟨ch.generation,ch.activeGen,ch.active,?_,?_,?_,?_⟩
  · intro k ob find
    rcases ch.objects _ _ find with ⟨hit,out⟩ | new
    · obtain ⟨id,width,shape,full⟩ := hs.objects _ _ hit
      obtain ⟨pos,each⟩ := object_bytes full
      exact ⟨id,width,shape,lookup_complete pos fun j lo hi =>
        (ch.outside _ _ (out j lo hi)).trans (each j lo hi)⟩
    exact ⟨new.id,new.width,new.shape,new.lookup⟩
  · intro k ob find
    rcases ch.objects _ _ find with ⟨hit,out⟩ | new
    · obtain ⟨m,mem,test,ts,read⟩ := hs.latest _ _ hit
      exact ⟨_,ch.history _ mem,test,ts.trans (max_eq fun j lo hi =>
        (ch.time _ _ (out j lo hi)).symm),read⟩
    obtain ⟨_,mem,test,ts,read,_⟩ := new.message
    exact ⟨_,mem,test,ts,read⟩
  · intro k ob find m mem atomic eq
    rcases ch.objects _ _ find with ⟨hit,out⟩ | new
    · exact hs.shape _ _ hit m (prior _ _ hit m mem atomic eq) atomic eq
    obtain ⟨x,_,test,_,_,_,_,_,unique⟩ := new.message
    cases unique _ mem atomic eq
    have facts := (matching test).2
    exact ⟨facts.1,facts.2.1,facts.2.2.1⟩
  intro k ob find m mem eq
  have facts := matching eq
  rcases ch.objects _ _ find with ⟨hit,out⟩ | new
  · obtain ⟨len,le,enc⟩ := hs.messages _ _ hit m (prior _ _ hit m mem facts.1 facts.2.2.2.2) eq
    exact ⟨len,View.trans le ch.max,tr.encoding enc (fun _ _ _ _ _ up => up)⟩
  obtain ⟨x,_,_,_,_,_,le,enc,unique⟩ := new.message
  cases unique _ mem facts.1 facts.2.2.2.2
  exact ⟨facts.2.2.2.1,View.trans le ch.bound,tr.encoding enc (fun _ _ _ _ _ up => up)⟩

private theorem unchanged_slot {src : Perm} {x y f : WorldPerm} {j}
    (pre : PCM.op (r.world src) f = some x) (post : PCM.op (r.world dst) f = some y)
    (out : ¬ inside r l j) : y.lookup (.slot l j) = x.lookup (.slot l j) := by
  have zero : ∀ q, (r.world q).lookup (.slot l j) = .empty :=
    fun _ => WorldPerm.lookup_slotRange_ne fun _ lo hi eq => out (by cases eq; exact ⟨rfl,lo,hi⟩)
  exact (same_key post (zero _)).trans (same_key pre (zero _)).symm

private theorem exclusive_slot {src : Perm} (ex : PCM.Exclusive src) (part : Factor (r.world src) w)
    {j} (lo : r.lo ≤ j) (hi : j < r.hi) : w.lookup (.slot r.loc j) = src := by
  obtain ⟨_,op⟩ := part
  have eq := SortedFinMap.op_lookup op (.slot r.loc j)
  rw [occupied lo hi,vacant_key op ex lo hi,Perm.op_empty_right] at eq
  exact Option.some.inj eq.symm

private theorem PhaseChange.witness {c : SchedChoice} {tw src f} {a' : ThreadGhost} {u : ThreadState}
    (ch : PhaseChange p s g r msgs phases tab cur dst)
    (old : ConcGhost.Valid p types s env g) (get : s.threads.find? c.tid = some t)
    (look : g.threads.find? c.tid = some a)
    (pre : PCM.op (r.world src) f = some a.threadWorld)
    (post : PCM.op (r.world dst) f = some a'.threadWorld)
    (eq : u.curView = cur) (le : t.curView.le cur) :
    (reviseModel g c.tid a' g.pools tab tw g.poolWorld gw).AtomicWitness
      (put {s with heap := repaint s.heap msgs phases} c.tid u) := by
  have hu : (put {s with heap := repaint s.heap msgs phases} c.tid u).threads.find? c.tid = some u :=
    SortedMap.find?_insert_same ..
  have ha : (reviseModel g c.tid a' g.pools tab tw g.poolWorld gw).threads.find? c.tid = some a' :=
    revise_same (tw := tw) (gw := gw) look
  intro k obj msg found mem sameObj
  have facts := matching sameObj
  rcases ch.objects _ _ found with ⟨hit,out⟩ | new
  · have hs := (old.heap _ (packLogExt_refl _) old.history).atomic
    have prior := ch.prior msg mem facts.1 (facts.2.2.2.2.symm ▸ object_bound hs hit)
    rcases old.atomicWitness _ _ _ hit prior sameObj with ⟨j,v,bg,d,hv,hg,slot,ts,rel⟩ | pooled
    · by_cases same : j = c.tid
      · subst j
        rw [get] at hv; cases hv
        rw [look] at hg; cases hg
        have pos := (object_bytes (hs.objects k obj hit).2.2.2).1
        exact .inl ⟨_,_,_,_,hu,ha,(unchanged_slot pre post
          (out _ (Nat.le_refl _) (Nat.lt_add_of_pos_right pos))).trans slot,
          eq.symm ▸ View.trans ts le,eq.symm ▸ View.trans rel le⟩
      exact .inl ⟨j,v,bg,d,(SortedMap.find?_insert_ne _ _ same).trans hv,
        (revise_ne (tw := tw) (gw := gw) same).trans hg,slot,ts,rel⟩
    exact .inr pooled
  obtain ⟨m,_,_,_,_,ts,rel,_,unique⟩ := new.message
  cases unique _ mem facts.1 facts.2.2.2.2
  refine .inl ⟨_,_,_,.one,hu,ha,?_,eq.symm ▸ ts,eq.symm ▸ rel⟩
  have pos := (object_bytes new.lookup).1
  have lt : r.lo < r.hi := by rw [← new.span,← new.off]; exact Nat.lt_add_of_pos_right pos
  have ex : PCM.Exclusive dst := by rw [new.token]; exact Perm.exclusive_atomic_one
  rw [new.loc,new.off,exclusive_slot ex ⟨_,post⟩ (Nat.le_refl _) lt,new.token,new.off]

private theorem phase_flow {tail spare fw src gw}
    (head : PCM.op (r.world src) tail = some a.frameWorld)
    (new : PCM.op (r.world dst) tail = some fw)
    (before : PCM.op (r.world src) spare = some g.globalWorld)
    (after : PCM.op (r.world dst) spare = some gw)
    (exclusive : PCM.Exclusive src) (phase : src = .share .one ∨ dst = .share .one)
    (srcNe : src ≠ .empty) (dstNe : dst ≠ .empty) :
    Flow g g.pools gw a.frameWorld fw := by
  have stable {k} (out : ∀ l i, k ≠ Key.slot l i) : gw.lookup k = g.globalWorld.lookup k :=
    (same_key after (WorldPerm.lookup_slotRange_ne (fun i _ _ => out _ i))).trans
      (same_key before (WorldPerm.lookup_slotRange_ne (fun i _ _ => out _ i))).symm
  refine ⟨fun j => (same_key new (slots_clear j)).trans (same_key head (slots_clear j)).symm,
    stable (fun _ _ h => nomatch h),?_,
    fun q zero ne => False.elim (ne ((stable (k := .poolDead q) (fun _ _ h => nomatch h)).trans zero)),
    ?_,?_,fun hit mem h => .inl ⟨_,_,hit,mem,h⟩,?_,fun hit held => .inl ⟨_,hit,rfl,held⟩⟩
  · intro l i zero
    by_cases empty : gw.lookup (.slot l i) = .empty
    · exact empty
    rcases lookup_join after empty with changed | kept
    · exact False.elim (Factor.lookup ⟨_,before⟩ (range_support srcNe changed) zero)
    exact False.elim ((Factor.right before).lookup kept zero)
  · intro n k _ prev
    by_cases zero : (r.world src).lookup k = .empty
    · have zero' : (r.world dst).lookup k = .empty := by
        by_cases eq : (r.world dst).lookup k = .empty
        · exact eq
        exact False.elim (range_support srcNe eq zero)
      rw [same_key after zero',← same_key before zero]
      exact prev
    obtain ⟨_,lo,hi,rfl⟩ := within_range zero
    rw [exclusive_slot exclusive ⟨_,before⟩ lo hi] at prev
    rcases prev with rfl | empty
    · cases exclusive _ _ Perm.imm_idem
    exact False.elim (srcNe empty)
  · intro n k atom
    rcases causal_join new atom with changed | kept
    · obtain ⟨i,lo,hi,rfl⟩ := within_range (causal_used changed)
      rcases phase with full | full
      · exact .inr (.inl ⟨_,_,rfl,(exclusive_slot exclusive ⟨_,head⟩ lo hi).trans full⟩)
      rw [occupied lo hi,full] at changed
      cases changed
    exact .inl ((Factor.right head).causal kept)
  intro n k _ used
  rcases lookup_join head used with changed | kept
  · exact .inl (Factor.lookup ⟨_,new⟩ (range_support dstNe changed))
  exact .inl ((Factor.right new).lookup kept)

private theorem phase_step {c : SchedChoice} {mmio ext limit op rest tail before after k j ft ev src}
    {ac : View} {ds : RegDep ac} {stores : {w : View // w.le cur}}
    (choice : AdmissibleChoice p s c)
    (get : s.threads.find? c.tid = some t) (expr : t.expr = .step (.ghost op) next)
    (old : ConcGhost.Valid p types s env g)
    (look : g.threads.find? c.tid = some a) (edge : Verify.ghost env a.ctx op = some y)
    (act : Active p types s g g.log t a.toActivation) (fr : FrameRest g c.tid a rest)
    (find : types.get t.funcId = some ft) (agree : ft.Agrees y)
    (runOp : Conc.ghost p.wordWidth ft s {t with expr := next} op =
      some ({s with heap := repaint s.heap msgs phases},schedule t next t.regs cur ac ds stores,ev))
    (take : a.ctx.take k = some (before,x)) (bind : x.bindC j after = some y)
    (inOk : ordinary before) (outOk : ordinary after)
    (closed : after.closedIn a.ctx.names = true)
    (head : PCM.op (r.world src) tail = some a.frameWorld) (tl : Product p s g g.log t a x tail)
    (exclusive : PCM.Exclusive src) (nz : src ≠ .empty) (phase : src = .share .one ∨ dst = .share .one)
    (dyn : ∀ blk, s.heap.raw.getBlock r.loc = some blk → blk.isStatic = false)
    (ch : PhaseChange p s g r msgs phases tab cur dst)
    (action : GhostAction s.heap t a ev msgs) (dstNe : dst ≠ .empty)
    (le : t.curView.le cur) (acq : t.acqView.le ac) (curAc : cur.le ac)
    (acMax : ac.le (repaint s.heap msgs phases).maxView) (deps : ∀ i, ds.get i = t.deps.get i)
    (out : ∀ spare, PhaseFrame s g r spare msgs phases tab →
      CapVis p (repaint s.heap msgs phases) g.pools tab g.log
        (OwnedEntry p (repaint s.heap msgs phases) g.pools tab g.log)
        t.tid t.frameId cur a.inst after (r.world dst))
    (visible : WorldVisible (repaint s.heap msgs phases) (r.world dst) cur) :
    ∃ s' ev g', stepConc p types mmio ext limit s c = .ok s' ev ∧
      GhostStep p types s env g c s' g' ev := by
  obtain ⟨_,part,allT⟩ := PCM.op_assoc_right head fr.frame
  obtain ⟨spare,pre,all⟩ := PCM.op_assoc_right allT old.separated.total
  have pf : PhaseFrame s g r spare msgs phases tab :=
    ⟨Factor.right pre,Factor.right all,fun _ => vacant_key all exclusive,dyn,ch.time,ch.retain⟩
  have tr := pf.transfer old
  have safe := (Factor.right part).trans (show Factor _ spare from ⟨_,pre⟩)
  have kept := Factor.trans ⟨_,part⟩ (show Factor _ spare from ⟨_,pre⟩)
  obtain ⟨newG,post⟩ := free_op (x := r.world dst) (y := spare) (fun key used => by
    obtain ⟨_,lo,hi,rfl⟩ := within_range used
    rw [pf.free _ lo hi]; exact ⟨_,Perm.op_empty_right _⟩)
  obtain ⟨tw,newT,opG⟩ := PCM.op_assoc_left pre post
  obtain ⟨fw,newF,opT⟩ := PCM.op_assoc_left part newT
  have heap : ConcHeapSat p {s with heap := repaint s.heap msgs phases} g.log g.pools tab newG := by
    refine pf.heap old ch.ok ch.max ?_ (fun _ lo hi => by
      rw [exclusive_slot exclusive ⟨_,all⟩ lo hi]; exact nz) (ch.table old pf) ?_
    · intro key out
      have zero : ∀ q, (r.world q).lookup key = .empty :=
        fun _ => WorldPerm.lookup_slotRange_ne fun _ lo hi eq => out _ _ eq ⟨rfl,lo,hi⟩
      exact (same_key post (zero _)).trans (same_key all (zero _)).symm
    intro l i ph active
    obtain ⟨ob,hit,rfl,rfl,lo,hi⟩ := ch.active _ _ _ active
    rcases ch.objects _ _ hit with ⟨_,outside⟩ | new
    · have off := outside i lo hi
      rw [ch.outside _ _ off] at active
      rw [unchanged_slot all post off]
      exact (old.heap _ (packLogExt_refl _) old.history).atomicSlots _ _ _ active
    have ex : PCM.Exclusive dst := by rw [new.token]; exact Perm.exclusive_atomic_one
    rw [new.loc,exclusive_slot ex ⟨_,post⟩ (new.off ▸ lo) (new.span ▸ hi)]
    exact ⟨_,new.token⟩
  obtain ⟨_,done,_⟩ := selected choice get
  have thread := (thread_at old (packLogExt_refl _) get look).2.2.1
  have body := thread.body
  unfold ThreadBodyWf at body
  rw [done] at body
  obtain ⟨_,_,_,_,_,_,prior⟩ := body
  obtain ⟨th,prod,changeTh⟩ := fr.change fw tw opT
  obtain ⟨save,saved,beforeOp⟩ := option_bind_some prior
  have sub := fr.stackPart _ saved
  have afterOp : PCM.op fw save = some th := by
    rw [worldProduct,saved] at prod; exact prod
  obtain ⟨rem,cut,preTh⟩ := PCM.op_assoc_right head beforeOp
  obtain ⟨_,cut',postTh⟩ := PCM.op_assoc_right newF afterOp
  cases Option.some.inj (cut.symm.trans cut')
  have residual := (WorldVisible.factor preTh thread.views.readable.toWorldVisible).2
  have seen := WorldVisible.join_op postTh visible
    ((pf.seen (show Factor rem spare from by
      obtain ⟨_,op⟩ := sub
      obtain ⟨_,join,_⟩ := PCM.op_assoc_left op part
      cases Option.some.inj (cut.symm.trans join)
      exact Factor.trans ⟨_,by assumption⟩ ⟨_,pre⟩) residual).mono le)
  let a' := {a with ctx := y,frameWorld := fw,threadWorld := th}
  let u := schedule t next t.regs cur ac ds stores
  have wx := Ctx.take_wf act.context take
  have ed := (EditOk.take take inOk).trans (EditOk.bind wx bind outOk)
  have caps := insert_cap (s := {s with heap := repaint s.heap msgs phases}) (g := {g with atoms := tab})
    (t := u) (a := a) wx bind (out _ pf)
    ((tr.caps tr.owned tl kept).map_R le (fun _ own => own.mono le)) newF
  refine commit (stores := stores) (h' := repaint s.heap msgs phases) (rs := t.regs) (cur := cur) (ac := ac) (ds := ds)
    (ev := ev) (tw := tw) (pw := g.poolWorld) (gw := newG) choice get expr old look find
    edge (phase_flow (a := a) head newF all post exclusive phase nz dstNe) rfl action runOp
    fr tr safe (prepared old (fun _ up => up))
    (fun _ _ part vis => seen_bytes (pf.seen part vis.toWorldVisible) ch.ok)
    ch.max le acq ed.thread
    ⟨act.func,⟨_,find,agree⟩,ed.wf act.context,?_,?_,act.realizes,?_,caps,context_link caps,ed.stack act.stack⟩
    ⟨View.trans thread.views.release le,curAc,acMax,seen_bytes seen ch.ok⟩ prod heap
    ⟨changeTh a' rfl,old.separated.pools,opG⟩
    (ch.witness (c := c) (u := u) (a' := a') old get look preTh postTh rfl le)
  · unfold Ctx.val
    rw [ed.vs,ed.names]; exact act.valsClosed
  · rw [ed.names]
    intro i u cap
    rcases from_bind wx bind cap with rfl | prior
    · exact closed
    exact act.capsClosed _ _ (from_take take prior)
  unfold Ctx.val
  rw [ed.vs]
  intro i u val
  obtain ⟨_,reg,sat,vis⟩ := act.regsSat _ _ val
  refine ⟨_,reg,sat,(tr.visible (fun _ _ _ up => up) vis).mono le ?_⟩
  rw [deps]; exact View.join_mono le (View.refl _)

private theorem untouched {a : AtomicPhaseMap} {up : Bool} {k j}
    (out : ¬ inside ⟨l,o,o+n⟩ k j) :
    (a.change l o n v up).active.find? (k,j) = a.active.find? (k,j) := by
  apply AtomicPhaseMap.untouched_byte
  intro i lt eq
  cases eq
  exact out ⟨rfl,Nat.le_add_right _ _,Nat.add_lt_add_left lt _⟩

private theorem demotion {k ob} (hs : ConcHeapSat p s g.log g.pools g.atoms g.globalWorld)
    (find : g.atoms.find? k = some ob) (bound : cur.le s.heap.maxView) :
    PhaseChange p s g ⟨ob.loc,ob.phase.off,ob.phase.off+ob.phase.width⟩ s.heap.msgs
      (s.heap.phases.change ob.loc ob.phase.off ob.phase.width .empty false)
      (g.atoms.erase k) cur (.share .one) := by
  have atW := hs.atomic
  obtain ⟨id,_,_,lookup⟩ := atW.objects _ _ find
  obtain ⟨pos,each⟩ := object_bytes lookup
  let r : ByteRange := ⟨ob.loc,ob.phase.off,ob.phase.off+ob.phase.width⟩
  let ph := s.heap.phases.change ob.loc ob.phase.off ob.phase.width .empty false
  have prior : ∀ l j phase, ph.active.find? (l,j) = some phase →
      s.heap.phases.active.find? (l,j) = some phase ∧ ¬ inside r l j := by
    intro l j phase hit
    have out : ¬ inside r l j := by
      rintro ⟨rfl,lo,hi⟩
      obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le lo
      have empty := s.heap.phases.demote_byte ob.loc ob.phase.off ob.phase.width d .empty
        (Nat.lt_of_add_lt_add_left hi)
      cases empty.symm.trans hit
    exact ⟨(untouched out).symm.trans hit,out⟩
  refine ⟨ViewHeap.demoteAtomic_consistent (g := repaint s.heap s.heap.msgs ph) hs.consistent
    (l := ob.loc) (off := ob.phase.off) (n := ob.phase.width) (by
      rw [ViewHeap.demoteAtomic,lookup]; rfl),View.refl _,bound,fun _ _ _ => rfl,?_,?_,
    fun _ m => m,fun _ m _ _ => m,atW.generation,
    fun _ _ _ hit => atW.activeGen _ _ _ (prior _ _ _ hit).1,fun _ _ out => untouched out,?_⟩
  · intro j a hit out
    have ne : j ≠ k := by
      intro eq; subst j
      cases Option.some.inj (find.symm.trans hit)
      exact out ⟨rfl,Nat.le_refl _,Nat.lt_add_of_pos_right pos⟩
    exact (SortedMap.find?_erase_ne _ ne).trans hit
  · intro j a hit
    have ne : j ≠ k := by intro eq; subst j; rw [SortedMap.find?_erase_same] at hit; cases hit
    have get := (SortedMap.find?_erase_ne _ ne).symm.trans hit
    obtain ⟨key,_,_,obj⟩ := atW.objects _ _ get
    refine .inl ⟨get,?_⟩
    intro i lo hi cover
    have byte := (object_bytes obj).2 i lo hi
    rw [cover.1] at byte
    have eq := Option.some.inj (byte.symm.trans (each i cover.2.1 cover.2.2))
    exact ne (key.symm.trans ((congrArg AtomicPhase.phaseId eq).trans id))
  intro l j phase hit
  obtain ⟨pre,out⟩ := prior _ _ _ hit
  obtain ⟨a,get,loc,eq,lo,hi⟩ := atW.active _ _ _ pre
  refine ⟨a,?_,loc,eq,lo,hi⟩
  have ne : phase.phaseId ≠ k := by
    intro same; rw [same,find] at get; cases get
    subst phase
    exact out ⟨loc.symm,lo,hi⟩
  exact (SortedMap.find?_erase_ne _ ne).trans get

private theorem max_limit {v : View} {ts : Nat}
    (each : ∀ j, o ≤ j → j < o+n → v.get (l,j) ≤ ts) : v.maxRange l o n ≤ ts := by
  induction n generalizing o with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    rw [View.maxRange]
    exact Nat.max_le.mpr ⟨each _ (Nat.le_refl _) (Nat.lt_add_of_pos_right (Nat.zero_lt_succ _)),
      ih (o := o+1) (fun j lo hi => each j (Nat.le_trans (Nat.le_succ _) lo)
        (by rw [Nat.add_right_comm] at hi; exact hi))⟩

private def initialPhase (h : ViewHeap) (m : MemMsg) : AtomicPhase :=
  ⟨h.phases.generation+1,m.relView.joinRange m.loc m.off m.bytes.length m.ts,m.off,m.bytes.length⟩

private def promoted (h : ViewHeap) (m : MemMsg) :=
  h.phases.change m.loc m.off m.bytes.length (initialPhase h m).initFrontier true

private theorem promotion {m : MemMsg}
    (hs : ConcHeapSat p s g.log g.pools g.atoms g.globalWorld)
    (ok : (repaint s.heap (m :: s.heap.msgs) (promoted s.heap m)).Consistent p.wordWidth)
    (bound : cur.le (s.heap.maxView.join m.stamp))
    (stamp : m.stamp.le cur) (rel : m.relView.le cur)
    (atomic : m.isAtomic = true) (pid : m.phaseId = s.heap.phases.generation+1)
    (time : m.ts = s.heap.maxTsRange m.loc m.off m.bytes.length + 1)
    (read : s.heap.raw.readBytes m.loc m.off m.bytes.length = some m.bytes)
    (width : m.bytes.length = (atTy.byteWidth p.wordWidth))
    (shape : AtomicObjectElemOk p atTy u)
    (enc : AtomicEncoding p s.heap g.log g.pools g.atoms m atTy u)
    (free : ∀ j, m.off ≤ j → j < m.off + m.bytes.length →
      s.heap.phases.active.find? (m.loc,j) = none) :
    PhaseChange p s g ⟨m.loc,m.off,m.off+m.bytes.length⟩ (m :: s.heap.msgs) (promoted s.heap m)
      (g.atoms.insert (s.heap.phases.generation+1) ⟨m.loc,initialPhase s.heap m,atTy,u⟩)
      cur (.atomic .one (m.off,m.bytes.length)) := by
  let ph := initialPhase s.heap m
  let r : ByteRange := ⟨m.loc,m.off,m.off+m.bytes.length⟩
  let a := promoted s.heap m
  have each : ∀ j, m.off ≤ j → j < m.off+m.bytes.length → a.active.find? (m.loc,j) = some ph := by
    intro j lo hi
    obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le lo
    exact s.heap.phases.promote_byte _ _ _ d ph.initFrontier (Nat.lt_of_add_lt_add_left hi)
  have old := hs.atomic
  have ne : ∀ k ob, g.atoms.find? k = some ob → k ≠ s.heap.phases.generation+1 :=
    fun _ _ hit => Nat.ne_of_lt (Nat.lt_succ_of_le (object_bound old hit))
  have prior : ∀ x ∈ m :: s.heap.msgs, x.isAtomic = true →
      x.phaseId ≤ s.heap.phases.generation → x ∈ s.heap.msgs := by
    intro x mem _ le
    rcases List.mem_cons.mp mem with rfl | mem
    · rw [pid] at le; exact False.elim (Nat.not_succ_le_self _ le)
    exact mem
  have bytes : ∀ l j phase, a.active.find? (l,j) = some phase →
      (phase = ph ∧ inside r l j) ∨ s.heap.phases.active.find? (l,j) = some phase := by
    intro l j phase hit
    by_cases same : l = m.loc ∧ m.off ≤ j ∧ j < m.off+m.bytes.length
    · refine .inl ⟨?_,same⟩
      rw [same.1,each j same.2.1 same.2.2] at hit
      exact (Option.some.inj hit).symm
    exact .inr ((untouched (show ¬ inside r l j from same)).symm.trans hit)
  refine ⟨ok,View.left _ _,bound,?_,fun _ _ hit _ =>
    (SortedMap.find?_insert_ne _ _ (ne _ _ hit)).trans hit,?_,fun _ mem => .tail _ mem,
    prior,?_,?_,fun _ _ out => untouched out,?_⟩
  · intro l j out
    change (s.heap.maxView.join m.stamp).get (l,j) = s.heap.maxView.get (l,j)
    rw [View.get_join,MemMsg.stamp,View.get_range_out (fun i lo hi eq => out (by
      cases eq; exact ⟨rfl,lo,hi⟩)),Nat.max_zero]
  · intro k ob find
    by_cases eq : k = s.heap.phases.generation+1
    · subst k
      rw [SortedMap.find?_insert_same] at find; cases find
      refine .inr ⟨rfl,rfl,rfl,rfl,width,shape,rfl,Nat.lt_succ_self _,
        lookup_complete (ph := ph) m.nonempty each,m,.head _,?_,?_,read,stamp,rel,enc,?_⟩
      · exact (Bool.and_eq_true _ _).mpr ⟨atomic,decide_eq_true ⟨rfl,rfl,rfl,pid⟩⟩
      · change m.ts = (s.heap.maxView.join m.stamp).maxRange m.loc m.off m.bytes.length
        apply Nat.le_antisymm
        · have lo := Nat.le_refl m.off
          have hi := Nat.lt_add_of_pos_right (n := m.off) m.nonempty
          exact Nat.le_trans (by rw [MemMsg.stamp,View.get_range_in lo hi]; exact Nat.le_refl _)
            (Nat.le_trans (View.right s.heap.maxView m.stamp _) (max_byte _ lo hi))
        apply max_limit
        intro j lo hi
        rw [View.get_join,MemMsg.stamp,View.get_range_in lo hi]
        exact Nat.max_le.mpr ⟨time.symm ▸ Nat.le_succ_of_le (max_byte _ lo hi),Nat.le_refl _⟩
      intro x mem atom id
      rcases List.mem_cons.mp mem with eq | tail
      · exact eq
      have le := old.generation x tail atom
      rw [id] at le; exact False.elim (Nat.not_succ_le_self _ le)
    have hit := (SortedMap.find?_insert_ne _ _ eq).symm.trans find
    refine .inl ⟨hit,?_⟩
    intro j lo hi cover
    have byte := (object_bytes (old.objects _ _ hit).2.2.2).2 j lo hi
    rw [cover.1,free _ cover.2.1 cover.2.2] at byte
    cases byte
  · intro x mem atom
    rcases List.mem_cons.mp mem with rfl | tail
    · exact Nat.le_of_eq pid
    exact Nat.le_succ_of_le (old.generation _ tail atom)
  · intro l j phase hit
    rcases bytes _ _ _ hit with ⟨rfl,_⟩ | prior
    · exact Nat.le_refl _
    exact Nat.le_succ_of_le (old.activeGen _ _ _ prior)
  intro l j phase hit
  rcases bytes _ _ _ hit with ⟨rfl,loc,lo,hi⟩ | prior
  · exact ⟨_,SortedMap.find?_insert_same ..,loc.symm,rfl,lo,hi⟩
  obtain ⟨ob,get,rest⟩ := old.active _ _ _ prior
  exact ⟨_,(SortedMap.find?_insert_ne _ _ (ne _ _ get)).trans get,rest⟩

private theorem phase_args {ptr one k target j up}
    (idx : index p = some env) (act : Active p types s g g.log t a.toActivation)
    (edge : Verify.phase env a.ctx up ptr one k target j = some y) :
    ∃ ty et atTy u cell lo hi x w tail l o,
      PhaseTy p env a.inst ty et atTy u ∧
      t.regs.find? ptr = some (.ptr l o) ∧
      a.inst.byteRange cell lo hi = some ⟨l,o,o+(ty.byteWidth p.wordWidth)⟩ ∧
      a.ctx.take k = some ((if up then .mem et cell lo hi full else .atomic ty cell lo hi .one),x) ∧
      x.bindC j (if up then .atomic ty cell lo hi .one else .mem et cell lo hi full) = some y ∧
      Resource p s g g.log t a (if up then .mem et cell lo hi full else .atomic ty cell lo hi .one) w ∧
      Product p s g g.log t a x tail ∧ PCM.op w tail = some a.frameWorld := by
  obtain ⟨v,val,cont⟩ := option_bind_some edge
  cases v <;> try cases cont
  rename_i et owner lo hi
  cases owner <;> try cases cont
  rename_i cell
  have rest : ∃ ty, (do
      guard (decide (atomicElem env ty = some et) && authorities env a.ctx et target.toList)
      let n ← env.sizeOfElem et
      guard (a.ctx.isV one (.isOne n lo hi))
      let b : C := .mem et cell lo hi full
      let d : C := .atomic ty cell lo hi .one
      let x ← a.ctx.useC k (if up then b else d)
      x.bindC j (if up then d else b)) = some y := by
    dsimp only at cont
    split at cont <;> first | contradiction | exact ⟨_,cont⟩
  obtain ⟨ty,cont⟩ := rest
  obtain ⟨_,check,cont⟩ := option_bind_some cont
  obtain ⟨n,size,cont⟩ := option_bind_some cont
  obtain ⟨_,test,cont⟩ := option_bind_some cont
  obtain ⟨x,used,bind⟩ := option_bind_some cont
  have take := Ctx.useC_iff.mp used
  obtain ⟨w,tail,cap,tl,op⟩ := extract_cap (s := s) (g := g) (a := a) (t := t) take act.resources
  obtain ⟨atom,auth⟩ := (Bool.and_eq_true _ _).mp (passed check)
  obtain ⟨atTy,u,form⟩ := phase_ty (i := a.inst) idx (of_decide_eq_true atom) auth (by
    cases up
    · obtain ⟨_,ob,_,_,_,_,_,_,link⟩ := act.linked _ _ (Ctx.take_inv take).1
      exact .inr ⟨ob.ty,link⟩
    obtain ⟨_,_,sp,_⟩ := mem_extent (s := s) (g := g) (t := t) (a := a) cap
    exact .inl ⟨_,sp.2.1⟩)
  obtain ⟨res,_,_,_,sz,_⟩ := form.facts idx
  have eq := Option.some.inj (sz.symm.trans ((size_resolved res).trans ((index_sizeOfElem idx et).symm.trans size)))
  subst n
  obtain ⟨o,left,right⟩ := is_one act (of_decide_eq_true (passed test))
  obtain ⟨value,reg,sat,_⟩ := act.regsSat _ _ val
  cases value <;> try contradiction
  rename_i loc off _
  obtain ⟨blk,stop,al,bytes,hit,owner,left',_⟩ := sat
  cases Option.some.inj (left.symm.trans left')
  have cellEq : a.inst.evalNom .cell cell = some loc := by rw [← found_loc hit]; exact owner
  exact ⟨_,_,_,_,_,_,_,_,_,_,_,_,form,reg,mk_range cellEq left right (Nat.le_add_right _ _),
    take,bind,cap,tl,op⟩

private theorem PhaseTy.closed {cell lo hi names} (form : PhaseTy p env i ty et atTy u) :
    CapTy.closedIn names (.mem et cell lo hi full) = CapTy.closedIn names (.atomic ty cell lo hi .one) := by
  cases form <;> rfl

private theorem promoted_message {tid blk bs} (pos : 0 < n)
    (get : h.raw.getBlock l = some blk) (alive : blk.alive = true) (dyn : blk.isStatic = false)
    (read : h.raw.readBytes l o n = some bs) (seen : h.readBytesAtView v l o n = some bs)
    (free : ∀ j, o ≤ j → j < o+n → h.phases.active.find? (l,j) = none) :
    ∃ m : MemMsg, h.promoteAtomic tid l o n v pos =
        some (repaint h (m :: h.msgs) (promoted h m),m,h.phases.generation+1) ∧
      m.loc = l ∧ m.off = o ∧ m.bytes = bs ∧ m.bytes.length = n ∧
      m.relView = v ∧ m.isAtomic = true ∧ m.phaseId = h.phases.generation+1 ∧
      m.ts = h.maxTsRange m.loc m.off m.bytes.length + 1 := by
  have valid := all_intro (xs := List.range n)
    (f := fun i => (h.phases.active.find? (l,o+i)).isNone) fun i mem => by
      rw [free _ (Nat.le_add_right _ _) (Nat.add_lt_add_left (in_range.mp mem) _)]; rfl
  have len := read_size read
  subst n
  unfold ViewHeap.promoteAtomic
  rw [seen,get]
  dsimp only
  rw [dite_eq_left rfl,ite_eq_left ⟨alive,dyn,read,valid⟩]
  exact ⟨_,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

private theorem phase_source {tid rest tail src}
    (old : ConcGhost.Valid p types s env g) (fr : FrameRest g tid a rest)
    (head : PCM.op (r.world src) tail = some a.frameWorld)
    (ex : PCM.Exclusive src) (ne : src ≠ .imm) (nz : src ≠ .empty) (pos : r.lo < r.hi) :
    (∀ j, r.lo ≤ j → j < r.hi → g.globalWorld.lookup (.slot r.loc j) = src) ∧
    (∀ blk, s.heap.raw.getBlock r.loc = some blk → blk.isStatic = false) ∧
    rest.lookup (.slot r.loc r.lo) = .empty ∧ g.poolWorld.lookup (.slot r.loc r.lo) = .empty := by
  obtain ⟨_,part,allT⟩ := PCM.op_assoc_right head fr.frame
  obtain ⟨_,pre,all⟩ := PCM.op_assoc_right allT old.separated.total
  have slots := fun j lo hi => exclusive_slot ex (show Factor _ g.globalWorld from ⟨_,all⟩)
    (j := j) lo hi
  have key := slots _ (Nat.le_refl _) pos
  have zero := vacant_key all ex (Nat.le_refl _) pos
  refine ⟨slots,?_,?_,?_⟩
  · intro blk hit
    obtain ⟨_,get,_,_,st⟩ := (old.heap _ (packLogExt_refl _) old.history).heap.slots _ _
      (fun empty => nz (key.symm.trans empty))
    cases Option.some.inj (hit.symm.trans get)
    cases eq : blk.isStatic
    · rfl
    exact False.elim (ne (key.symm.trans (st eq)))
  · by_cases eq : rest.lookup (.slot r.loc r.lo) = .empty
    · exact eq
    exact False.elim (((Factor.right part).trans ⟨_,pre⟩).lookup eq zero)
  by_cases eq : g.poolWorld.lookup (.slot r.loc r.lo) = .empty
  · exact eq
  exact False.elim ((Factor.right pre).lookup eq zero)

private theorem full_seen {tid rest k ob m}
    (old : ConcGhost.Valid p types s env g) (get : s.threads.find? tid = some t)
    (fr : FrameRest g tid a rest)
    (threads : rest.lookup (.slot ob.loc ob.phase.off) = .empty)
    (pools : g.poolWorld.lookup (.slot ob.loc ob.phase.off) = .empty)
    (find : g.atoms.find? k = some (ob : AtomicObjectEntry))
    (mem : m ∈ s.heap.msgs)
    (test : m.matchesObject ob.loc ob.phase.off ob.phase.width k = true)
    (time : m.ts = s.heap.maxTsRange ob.loc ob.phase.off ob.phase.width) :
    m.relView.le t.curView ∧
    RangeVisible s.heap ⟨ob.loc,ob.phase.off,ob.phase.off+ob.phase.width⟩ t.curView := by
  rcases old.atomicWitness _ _ _ find mem test with ⟨j,v,bg,d,hv,hg,slot,ts,rel⟩ |
      ⟨pid,pe,e,d,key,member,slot,_,_⟩
  · by_cases eq : j = tid
    · subst j
      cases Option.some.inj (get.symm.trans hv)
      refine ⟨rel,⟨fun i lo hi => ?_⟩⟩
      have stamp := ts (ob.loc,i)
      obtain ⟨_,loc,off,len,_⟩ := matching test
      rw [MemMsg.stamp,loc,off,len,View.get_range_in lo hi,time] at stamp
      exact Nat.le_trans (max_byte _ lo hi) stamp
    exact False.elim ((fr.others _ _ eq hg).lookup (by rw [slot]; intro h; cases h) threads)
  cases mode : pe.mode with
  | rw =>
    have entry := (old.heap _ (packLogExt_refl _) old.history).loans.entries _ _ key
    rw [mode] at entry
    rw [entry.2.1] at member; cases member
  | ro =>
    exact False.elim ((loan_factor old.separated.pools key mode member).lookup
      (by rw [slot]; intro h; cases h) pools)

private theorem demote_step {c : SchedChoice} {mmio ext limit ptr one k target j rest ft}
    (wf : ConcStateWf p types s) (choice : AdmissibleChoice p s c)
    (get : s.threads.find? c.tid = some t)
    (expr : t.expr = .step (.ghost (.demoteAtomic ptr one k target j)) next)
    (idx : index p = some env) (old : ConcGhost.Valid p types s env g)
    (look : g.threads.find? c.tid = some a)
    (edge : Verify.phase env a.ctx false ptr one k target j = some y)
    (act : Active p types s g g.log t a.toActivation) (fr : FrameRest g c.tid a rest)
    (find : types.get t.funcId = some ft) (agree : ft.Agrees y) :
    ∃ s' ev g', stepConc p types mmio ext limit s c = .ok s' ev ∧
      GhostStep p types s env g c s' g' ev := by
  obtain ⟨ty,et,atTy,u,cell,lo,hi,x,w,tail,l,o,form,reg,br,take,bind,cap,tl,head⟩ :=
    phase_args idx act edge
  obtain ⟨res,_,_,pos,size,align,copy,_⟩ := form.facts idx
  change Resource p s g g.log t a (.atomic ty cell lo hi .one) w at cap
  cases cap with
  | flat den sat lk _ =>
    obtain ⟨d,_,rfl,eval⟩ := phase_den br den
    cases eval
    obtain ⟨key,ob,_,hit,range,loc,off,width,link⟩ := lk
    cases Option.some.inj (br.symm.trans range)
    obtain ⟨_,_,br',live,aligned,_⟩ := sat
    cases Option.some.inj (br.symm.trans br')
    have hs := old.heap _ (packLogExt_refl _) old.history
    obtain ⟨_,_,shape,obj⟩ := hs.atomic.objects _ _ hit
    obtain ⟨m,mem,test,time,read⟩ := hs.atomic.latest _ _ hit
    obtain ⟨_,_,enc⟩ := hs.atomic.messages _ _ hit m mem test
    obtain ⟨_,dyn,threads,pools⟩ := phase_source old fr head Perm.exclusive_atomic_one
      (fun h => nomatch h) (fun h => nomatch h) (Nat.lt_add_of_pos_right pos)
    obtain ⟨rel,visible⟩ := full_seen old get fr (by rw [loc,off]; exact threads)
      (by rw [loc,off]; exact pools) hit mem test time
    have views := (thread_at old (packLogExt_refl _) get look).2.2.1.views
    have ch := demotion hs hit (View.trans views.current views.acquire)
    rw [loc,off,width] at read visible obj ch
    rw [form.unique link] at enc shape
    have elem := form.decode (tid := t.tid) (frame := t.frameId) idx (schema_ok idx wf.verified)
      read shape enc rel
    have span : Span p s.heap.raw a.inst et cell lo hi ⟨l,o,o+(ty.byteWidth p.wordWidth)⟩ u :=
      ⟨br,res,live,_,_,align,aligned,size,pos,by rw [Nat.add_sub_cancel_left,Nat.mod_self]⟩
    refine phase_step (stores := ⟨t.storeView,t.storeBound⟩) (op := .demoteAtomic ptr one k target j)
      (ev := .demoteAtomic l o (ty.byteWidth p.wordWidth)) (ds := t.deps)
      choice get expr old look edge act fr find agree ?_ take bind True.intro True.intro ?_
      head tl Perm.exclusive_atomic_one (fun h => nomatch h) (.inr rfl) dyn ch .demote (fun h => nomatch h)
      (View.refl _) (View.refl _) views.current views.acquire (fun _ => rfl) ?_ (range_seen (m := .share .one) ⟨visible.caught⟩)
    · obtain ⟨ft',get',agree'⟩ := act.agreement
      cases Option.some.inj (find.symm.trans get')
      have tyAt : ft.capTy k = some (.atomic ty cell lo hi .one) := agree'.caps _ _ (Ctx.take_inv take).1
      have ptrAt : ThreadState.ptr {t with expr := next} ptr = some (l,o) := by
        change t.ptr _ = _
        rw [ThreadState.ptr,reg]; rfl
      rw [Conc.ghost,tyAt,Option.bind_eq_bind,Option.bind_some]
      dsimp only
      rw [ptrAt,Option.bind_eq_bind,Option.bind_some]
      dsimp only
      rw [ViewHeap.demoteAtomic,obj]; rfl
    · exact (form.closed).trans (act.capsClosed _ _ (Ctx.take_inv take).1)
    intro spare pf
    have tr := pf.transfer old
    exact .copy span copy full_world (tr.range tr.owned
      (.cons size pos elem .nil (PCM.op_unit_right _)) tr.unit)

private theorem block_below {raw : RawHeap} {l b} (wf : raw.wellFormed ww = true)
    (get : raw.getBlock l = some b) : l < raw.nextLoc := by
  obtain ⟨xs,n,st,code⟩ := raw
  induction xs with
  | nil => cases get
  | cons x xs ih =>
    let tail := RawHeap.mk xs n st code
    change (if x.loc = l then some x else tail.getBlock l) = some b at get
    change (_ && tail.wellFormed ww) = true at wf
    obtain ⟨first,good⟩ := Bool.and_eq_true_iff.mp wf
    split at get
    · rename_i eq
      subst l
      repeat rw [Bool.and_eq_true] at first
      exact of_decide_eq_true first.1.1.1.1.1.1.1
    exact ih good get

private theorem promote_step {c : SchedChoice} {mmio ext limit ptr one k target j rest ft}
    (wf : ConcStateWf p types s) (choice : AdmissibleChoice p s c)
    (get : s.threads.find? c.tid = some t)
    (expr : t.expr = .step (.ghost (.promoteAtomic ptr one k target j)) next)
    (idx : index p = some env) (old : ConcGhost.Valid p types s env g)
    (look : g.threads.find? c.tid = some a)
    (edge : Verify.phase env a.ctx true ptr one k target j = some y)
    (act : Active p types s g g.log t a.toActivation) (fr : FrameRest g c.tid a rest)
    (find : types.get t.funcId = some ft) (agree : ft.Agrees y) :
    ∃ s' ev g', stepConc p types mmio ext limit s c = .ok s' ev ∧
      GhostStep p types s env g c s' g' ev := by
  obtain ⟨ty,et,atTy,u,cell,lo,hi,x,w,tail,l,o,form,reg,br,take,bind,cap,tl,head⟩ :=
    phase_args idx act edge
  obtain ⟨res,link,width,pos,size,align,copy,shape⟩ := form.facts idx
  change Resource p s g g.log t a (.mem et cell lo hi (.read (.share .one))) w at cap
  cases cap with
  | flat _ sat _ _ => cases sat
  | own _ no _ _ => cases copy.symm.trans no
  | copy span _ rd elems =>
    cases Option.some.inj (br.symm.trans span.1)
    cases Option.some.inj (res.symm.trans span.2.1)
    cases Option.some.inj (full_world.symm.trans rd)
    obtain ⟨_,_,live,_,_,al,aligned,_⟩ := span
    cases Option.some.inj (align.symm.trans al)
    have live' := live
    have aligned' := aligned
    obtain ⟨blk,hit,alive,_,bound⟩ := live
    obtain ⟨_,hit',_,mod⟩ := aligned
    cases Option.some.inj (hit.symm.trans hit')
    have lt : o < o+(ty.byteWidth p.wordWidth) := Nat.lt_add_of_pos_right pos
    obtain ⟨slots,dyn,_,_⟩ := phase_source old fr head Perm.exclusive_share_one
      (fun h => nomatch h) (fun h => nomatch h) lt
    have hs := old.heap _ (packLogExt_refl _) old.history
    have free : ∀ i, o ≤ i → i < o+(ty.byteWidth p.wordWidth) → s.heap.phases.active.find? (l,i) = none := by
      intro i lo hi
      cases eq : s.heap.phases.active.find? (l,i) with
      | none => rfl
      | some ph =>
        obtain ⟨_,bad⟩ := hs.atomicSlots _ _ _ eq
        cases (slots i lo hi).symm.trans bad
    have views := (thread_at old (packLogExt_refl _) get look).2.2.1.views
    have le := View.refl t.curView
    have seen := byte_seen (WorldVisible.factor head (frame_seen old get look
      (selected choice get).2.1).1).1 (.inl rfl)
    obtain ⟨bs,read,encoded⟩ := form.encode idx (schema_ok idx wf.verified) hs.heap.geometry
      (singleton_vis (elems.map_R le (fun _ own => own.mono le)) size pos)
    obtain ⟨m,run,ml,mo,mb,len,rel,atomic,pid,time⟩ := promoted_message (tid := t.tid) pos
      hit (alive lt) (dyn _ hit) read (((seen.mono le).read hs.consistent (Nat.le_refl _) (Nat.le_refl _)).trans read) free
    let d := m.stamp
    let cur := t.curView.join d
    let ac := t.acqView.join d
    have current : cur.le ac := View.join_mono views.current (View.refl _)
    have acMax : ac.le (s.heap.maxView.join m.stamp) :=
      View.join_le (View.trans views.acquire (View.left _ _))
        (View.right _ _)
    have ch := promotion (cur := cur) hs (ViewHeap.promoteAtomic_consistent hs.consistent run)
      (View.trans current acMax) (View.right _ _)
      (by rw [rel]; exact View.left _ _) atomic pid time
      (by rw [ml,mo,len,mb]; exact read) (len.trans width) shape (encoded m mb rel)
      (by rw [ml,mo,len]; exact free)
    rw [ml,mo,len] at ch
    have action : GhostAction s.heap t a
        (.promoteAtomic l o (ty.byteWidth p.wordWidth) (s.heap.phases.generation+1) m.ts) (m :: s.heap.msgs) := by
      have readMsg : s.heap.raw.readBytes m.loc m.off m.bytes.length = some m.bytes := by
        rw [ml,mo,len,mb]; exact read
      have body := (thread_at old (packLogExt_refl _) get look).2.2.1.body
      unfold ThreadBodyWf at body
      rw [(selected choice get).2.1] at body
      obtain ⟨_,_,op⟩ := option_bind_some body.2.2.2.2.2.2
      have part := Factor.trans ⟨_,head⟩ (show Factor a.frameWorld a.threadWorld from ⟨_,op⟩)
      have event := GhostAction.promote (h := s.heap) (t := t) (a := a) m readMsg
        (by rw [len]; exact pos) (by rw [ml]; exact block_below hs.heap.geometry hit)
        (by rw [ml,mo,len]; exact seen)
        (by rw [ml,mo,len]; exact fun _ => exclusive_slot Perm.exclusive_share_one part)
      rw [ml,mo,len,pid] at event
      exact event
    refine phase_step (stores := ⟨t.storeView.join m.stamp,
        View.lub (View.trans t.storeBound (View.left _ _)) (View.right _ _)⟩)
      (op := .promoteAtomic ptr one k target j)
      (ev := .promoteAtomic l o (ty.byteWidth p.wordWidth) (s.heap.phases.generation+1) m.ts)
      (ds := t.deps.grow (View.left _ d))
      choice get expr old look edge act fr find agree ?_ take bind True.intro True.intro ?_
      head tl Perm.exclusive_share_one (fun h => nomatch h) (.inl rfl) dyn ch action (fun h => nomatch h)
      (View.left _ _) (View.left _ _) current acMax (fun _ => RegDep.get_grow ..) ?_ ?_
    · have tyAt : ft.capTy j = some (.atomic ty cell lo hi .one) :=
        agree.caps _ _ (Ctx.bindC_cap_same bind (Ctx.take_wf act.context take).floor)
      have ptrAt : ThreadState.ptr {t with expr := next} ptr = some (l,o) := by
        change t.ptr _ = _
        rw [ThreadState.ptr,reg]; rfl
      have addr : Conc.address s.heap.raw {t with expr := next} ptr = some (blk.baseAddr + o) := by
        rw [Conc.address,ptrAt,Option.bind_eq_bind,Option.bind_some]
        dsimp only
        rw [hit,Option.bind_eq_bind,Option.bind_some,guard,ite_eq_left (Nat.le_trans (Nat.le_of_lt lt) bound)]
        rfl
      rw [Conc.ghost,tyAt,Option.bind_eq_bind,Option.bind_some]
      dsimp only
      rw [ptrAt,Option.bind_eq_bind,Option.bind_some]
      dsimp only
      rw [addr,Option.bind_eq_bind,Option.bind_some,guard,ite_eq_left (show ((blk.baseAddr + o) % (ty.byteWidth p.wordWidth) == 0) = true
        from Nat.beq_eq.mpr mod)]
      dsimp only [pure,bind,Option.bind]
      rw [dite_eq_left pos]
      change (s.heap.promoteAtomic t.tid l o (ty.byteWidth p.wordWidth) t.curView pos >>= _) = _
      rw [run]; rfl
    · exact (form.closed).symm.trans (act.capsClosed _ _ (Ctx.take_inv take).1)
    · intro _ _
      refine .flat (cap := .atomic ty cell lo hi .one) ?_ ⟨_,_,br,live',aligned',read⟩
        ⟨_,_,_,SortedMap.find?_insert_same ..,br,rfl,mo,len,link⟩ True.intro
      rw [denoteFlatCap,br,Option.bind_eq_bind,Option.bind_some]
      dsimp only
      rw [guard,ite_eq_left (show (o + (ty.byteWidth p.wordWidth) == o + (ty.byteWidth p.wordWidth)) = true from Nat.beq_eq.mpr rfl)]; rfl
    intro k j rd
    by_cases zero : (ByteRange.world ⟨l,o,o+(ty.byteWidth p.wordWidth)⟩ (.atomic .one (o,(ty.byteWidth p.wordWidth)))).lookup
        (.slot k j) = .empty
    · rw [zero] at rd; rcases rd with h|h <;> cases h
    obtain ⟨_,lo,hi,eq⟩ := within_range zero
    cases eq
    rw [occupied lo hi] at rd
    rcases rd with h|h <;> cases h

end Atomic

end SoundnessPureGhost

/-- Each checked ghost operation transports the given model and accounts for its permissions. -/
theorem step_ghost_ghost {p : Prog} {types : ProgTypes} {s : ConcState} {env : Verify.Env}
    {g : ConcGhost} {c : SchedChoice} {t : ThreadState} {op : GhostOp} {next : Expr}
    {mmio : MmioOracle} {ext : ExternOracle} {limit : Nat}
    (ver : verifyProg p = .ok ()) (col : collectProgTypes p = some types)
    (idx : Verify.index p = some env) (valid : ConcGhost.Valid p types s env g)
    (choice : AdmissibleChoice p s c)
    (get : s.threads.find? c.tid = some t) (expr : t.expr = .step (.ghost op) next) :
    ∃ s' ev g', stepConc p types mmio ext limit s c = .ok s' ev ∧
      GhostStep p types s env g c s' g' ev := by
  have wf : ConcStateWf p types s :=
    ⟨ver,col,(by rw [choice.1]; intro h; cases h),fun _ => ⟨env,g,idx,valid⟩⟩
  obtain ⟨_,done,_⟩ := selected choice get
  obtain ⟨a,look⟩ := find_ghost valid get
  have body := (thread_at valid (packLogExt_refl g.log) get look).2.2.1.body
  unfold ThreadBodyWf at body
  rw [done] at body
  obtain ⟨_,act,⟨ft,find,trace,_⟩,_,_,_,prod⟩ := body
  rw [expr] at trace
  obtain ⟨y,edge,agree,_⟩ := trace.step_inv
  change Verify.ghost env a.ctx op = some y at edge
  change Active p types s g g.log t a.toActivation at act
  have factor := factor_world valid look prod
  have update : (∀ ft, Conc.ghost p.wordWidth ft s {t with expr := next} op =
      some (s,{t with expr := next},.ghost)) → Update p types s g t a y →
      ∃ s' ev g', stepConc p types mmio ext limit s c = .ok s' ev ∧
        GhostStep p types s env g c s' g' ev := by
    rintro move ⟨_,_,ok⟩
    exact reframe_sound choice get expr valid look edge move ok
  cases op with
  | promoteAtomic =>
    obtain ⟨_,r⟩ := frame_rest valid.separated look prod
    exact promote_step wf choice get expr idx valid look edge act r find agree
  | demoteAtomic =>
    obtain ⟨_,r⟩ := frame_rest valid.separated look prod
    exact demote_step wf choice get expr idx valid look edge act r find agree
  | redeem =>
    obtain ⟨_,r⟩ := frame_rest valid.separated look prod
    exact redeem_step wf choice get expr idx valid look edge act r
  | deposit =>
    obtain ⟨_,r⟩ := frame_rest valid.separated look prod
    exact deposit_step wf choice get expr idx valid look edge act r
  | reclaimUninit =>
    obtain ⟨_,r⟩ := frame_rest valid.separated look prod
    exact lend_uninit choice get expr valid look edge act r
  | poolNew =>
    obtain ⟨_,r⟩ := frame_rest valid.separated look prod
    exact create_pool choice get expr valid look edge act r
  | poolDestroy =>
    obtain ⟨_,r⟩ := frame_rest valid.separated look prod
    exact destroy_pool choice get expr valid look edge act r
  | splitFields i o fs ds =>
    exact local_step choice get expr valid look edge (fun _ => rfl)
      (split_checked (src := i) (one := o) (fs := fs) (ds := ds) (tags := none) idx
        (schema_ok idx wf.verified) act edge)
  | splitUninitVariant k n i o tag fs ds =>
    exact local_step choice get expr valid look edge (fun _ => rfl)
      (split_checked (src := i) (one := o) (fs := fs) (ds := ds) (tags := some (k,n,tag)) idx
        (schema_ok idx wf.verified) act edge)
  | joinFields k c m fs ds o d ps =>
    exact update (fun _ => rfl) (join_checked (k := k) (c := c) (perm := m) (ps := ps) (one := o)
      (fs := fs) (ds := ds) (dst := d) (tags := none) idx (schema_ok idx wf.verified) act edge)
  | joinVariant k n c m tag fs ds o d ps =>
    exact update (fun _ => rfl) (join_checked (k := k) (c := c) (perm := m) (ps := ps) (one := o)
      (fs := fs) (ds := ds) (dst := d) (tags := some (n,tag)) idx (schema_ok idx wf.verified) act edge)
  | castMem ty d r ar lr i j =>
    obtain ⟨_,_,gz,ok⟩ := cast_checked (ty := ty) (d := d) (ptr := r) (k := i) (j := j)
      (proofs := some (ar,lr)) idx (schema_ok idx wf.verified) act (fun h => nomatch h) edge
    refine reframe_sound choice get expr valid look edge ?_ ok
    intro ft
    rw [Conc.ghost,cast_move gz]; rfl
  | uncastMem d r caps =>
    cases caps with
    | none =>
      obtain ⟨_,_,move,ok⟩ := pool_uncast (next := next) idx (schema_ok idx wf.verified) act edge
      exact local_step choice get expr valid look edge move ok
    | some pair =>
      obtain ⟨i,j⟩ := pair
      obtain ⟨_,_,gz,ok⟩ := cast_checked (ty := byte) (d := d) (ptr := r) (k := i) (j := j)
        (proofs := none) idx (schema_ok idx wf.verified) act (fun _ => rfl) edge
      refine reframe_sound choice get expr valid look edge ?_ ok
      intro ft
      rw [Conc.ghost,cast_move gz]; rfl
  | dropImm => exact update (fun _ => rfl) (drop_imm act edge)
  | dropBrand => exact update (fun _ => rfl) (drop_brand act edge)
  | brandNew => exact update (fun _ => rfl) (new_brand act factor edge)
  | staticCap => exact update (fun _ => rfl) (static_cap valid act factor edge)
  | dropMem => exact update (fun _ => rfl) (drop_mem idx act edge)
  | dropTag => exact update (fun _ => rfl) (drop_tag act edge)
  | padUninit => exact update (fun _ => rfl) (pad_uninit act edge)
  | uninitPad => exact update (fun _ => rfl) (uninit_pad act edge)
  | castPosVal =>
    obtain ⟨_,_,move,ok⟩ := cast_pos (next := next) (a := a) act edge
    exact local_step choice get expr valid look edge move ok
  | castPosCap => exact local_step choice get expr valid look edge (fun _ => rfl) (cast_cap act edge)
  | alignWeaken => exact local_step choice get expr valid look edge (fun _ => rfl) (weaken act edge)
  | alignStep => exact local_step choice get expr valid look edge (fun _ => rfl) (align_step act edge)
  | emptyMem => exact local_step choice get expr valid look edge (fun _ => rfl) (empty_mem act edge)
  | dupImm => exact local_step choice get expr valid look edge (fun _ => rfl) (dup_imm act edge)
  | splitCap => exact local_step choice get expr valid look edge (fun _ => rfl) (split_cap idx act edge)
  | joinCap => exact local_step choice get expr valid look edge (fun _ => rfl) (join_cap act edge)
  | memSplit =>
    exact local_step choice get expr valid look edge (fun _ => rfl)
      (divide_sound (flag := false) wf idx act edge)
  | joinMem =>
    exact local_step choice get expr valid look edge (fun _ => rfl)
      (append_sound (flag := false) valid idx act edge)
  | reclaimSplit =>
    exact local_step choice get expr valid look edge (fun _ => rfl)
      (divide_sound (flag := true) wf idx act edge)
  | joinReclaim =>
    exact local_step choice get expr valid look edge (fun _ => rfl)
      (append_sound (flag := true) valid idx act edge)

/-- Every checked ghost instruction can step and preserves the concrete state invariant. -/
theorem step_ghost_sound {p types s c t op next mmio ext limit}
    (wf : ConcStateWf p types s) (choice : AdmissibleChoice p s c)
    (get : s.threads.find? c.tid = some t) (expr : t.expr = .step (.ghost op) next) :
    ∃ s' ev, stepConc p types mmio ext limit s c = .ok s' ev ∧ ConcStateWf p types s' := by
  obtain ⟨env,g,idx,valid⟩ := wf.model choice.1
  obtain ⟨_,_,_,step,gs⟩ :=
    step_ghost_ghost (mmio := mmio) (ext := ext) (limit := limit)
      wf.verified wf.collected idx valid choice get expr
  exact ⟨_,_,step,gs.toStateWf wf.verified wf.collected idx⟩


/-! ## Provenance for ghost instructions

The tagged proofs split the product of live capabilities once. Projecting each
tagged factor to visibility retains its world, including hidden pack resources.
Local edits reuse the existing step witnesses. Changes to pools and atomic
phases use the same frame and pool decomposition as the machine step. -/
namespace SoundnessPureGhost.Tagged
open Prov

variable {p : Prog} {types : ProgTypes} {s : ConcState} {g : ConcGhost} {env : Env}
  {t : ThreadState} {a : ThreadGhost} {x y : Ctx} {next : Expr}
  {bm : Placement.ByteMap} {z : Placement.MsgMap}
  {w w₁ w₂ : WorldPerm} {i : Inst} {c : CellVar} {l m h : PosExpr} {pr : PoolRef}
  {lo mid hi n : Nat} {ty : E} {perm : MemPerm}

private abbrev One (p s g bm) (t : ThreadState) (a : ThreadGhost) :=
  TagCapLive p s g bm t.tid t.frameId t.curView a.inst

private abbrev Many (p s g bm) (t : ThreadState) (a : ThreadGhost) (x : Ctx) :=
  TagCapListLive p s g bm t.tid t.frameId t.curView a.inst (x.liveCaps.map Prod.snd)

private theorem extract_cap {i c w} (take : x.take i = some (c,y))
    (all : Many p s g bm t a x w) :
    ∃ b r, One p s g bm t a c b ∧ Many p s g bm t a y r ∧ PCM.op b r = some w := by
  have res := all.of_perm (project_caps (Ctx.take_liveCaps take))
  rw [List.map_cons] at res
  cases res with
  | cons hd tl op => exact ⟨_,_,hd,tl,op⟩

private theorem insert_cap {i c b r w} (wf : CtxWf x) (bind : x.bindC i c = some y)
    (hd : One p s g bm t a c b) (tl : Many p s g bm t a x r)
    (op : PCM.op b r = some w) : Many p s g bm t a y w := by
  unfold Many
  rw [Ctx.bindC_liveCaps bind wf.floor,List.map_cons]
  exact .cons hd tl op


private theorem paid {r : ByteRange} {q : ReadPerm}
    (rd : r.readWorld i q = some w) {k} (low : r.lo ≤ k) (high : k < r.hi) :
    ByteIn s.heap.raw w r.loc k := by
  rw [ByteRange.readWorld,ite_eq_right (fun eq : (r.lo == r.hi) = true =>
    Nat.ne_of_lt (Nat.lt_of_le_of_lt low high) (Nat.beq_eq.mp eq))] at rd
  obtain ⟨_,mode,rfl⟩ := unmap rd
  right
  rw [occupied low high]
  cases q with
  | imm => cases mode; rfl
  | share => obtain ⟨_,_,rfl⟩ := unmap mode; rfl

private theorem split_mem {perm : MemPerm}
    (idx : index p = some env) (sc : schemaOK env = true)
    (size : ty.byteSize? p.wordWidth p.schema = some n)
    (cut : Cut a.inst l m h n lo mid hi)
    (vis : One p s g bm t a (.mem ty c l h perm) w) :
    ∃ x y, One p s g bm t a (.mem ty c l m perm) x ∧
      One p s g bm t a (.mem ty c m h perm) y ∧ PCM.op x y = some w := by
  cases vis with
  | other den sat =>
    cases perm with
    | read => cases sat
    | uninit =>
      obtain ⟨⟨k,b,e⟩,_,span⟩ := sat
      obtain ⟨hlo,hhi,left,right⟩ := span_cut idx sc size cut span
      change b = lo at hlo
      change e = hi at hhi
      subst b; subst e
      rw [uninit_world span.1] at den
      cases den
      exact ⟨_,_,.other (uninit_world left.1) ⟨_,_,left⟩ True.intro True.intro,
        .other (uninit_world right.1) ⟨_,_,right⟩ True.intro True.intro,
        WorldPerm.slotRange_split cut.low cut.high⟩
  | memCopy span copy rd elems =>
    obtain ⟨hlo,hhi,left,right⟩ := span_cut idx sc size cut span
    subst lo; subst hi
    obtain ⟨_,_,part,pre,post⟩ := elems.split ((size_resolved span.2.1).trans size) mid
      cut.low cut.high (Nat.mod_eq_zero_of_dvd cut.dividesLeft)
    obtain ⟨_,_,wx,wy,op⟩ := (read_law cut.low cut.high).mp rd
    cases empty_left part
    rw [PCM.op_comm] at part
    cases empty_left part
    exact ⟨_,_,.memCopy left copy wx (pre.rebindCover idx sc (fun _ x y _ => paid wx x y)),.memCopy right copy wy (post.rebindCover idx sc (fun _ x y _ => paid wy x y)),op⟩
  | memOwn span lin elems op =>
    obtain ⟨hlo,hhi,left,right⟩ := span_cut idx sc size cut span
    subst lo; subst hi
    obtain ⟨_,_,part,pre,post⟩ := elems.split ((size_resolved span.2.1).trans size) mid
      cut.low cut.high (Nat.mod_eq_zero_of_dvd cut.dividesLeft)
    obtain ⟨_,_,wx,wy,res⟩ := interchange (WorldPerm.slotRange_split cut.low cut.high) part op
    exact ⟨_,_,.memOwn left lin (pre.rebindCover idx sc (fun _ x y _ => paid (i := a.inst) full_world x y)) wx,.memOwn right lin (post.rebindCover idx sc (fun _ x y _ => paid (i := a.inst) full_world x y)) wy,res⟩

private theorem join_mem {perm : MemPerm}
    (left : One p s g bm t a (.mem ty c l m perm) w₁)
    (right : One p s g bm t a (.mem ty c m h perm) w₂) (op : PCM.op w₁ w₂ = some w) :
    One p s g bm t a (.mem ty c l h perm) w := by
  cases left with
  | other den sat =>
    cases perm with
    | read => cases sat
    | uninit =>
      cases right with
      | other den' sat' =>
        obtain ⟨⟨k,b,e⟩,_,sp⟩ := sat
        obtain ⟨⟨k',b',e'⟩,_,sp'⟩ := sat'
        obtain ⟨rfl,rfl⟩ := adjacent sp.1 sp'.1
        cases Option.some.inj (sp.2.1.symm.trans sp'.2.1)
        have span := join_span sp sp'
        rw [uninit_world sp.1] at den
        rw [uninit_world sp'.1] at den'
        cases den; cases den'
        obtain ⟨_,_,_,low,_⟩ := sp.2.2.1
        obtain ⟨_,_,_,high,_⟩ := sp'.2.2.1
        rw [WorldPerm.slotRange_split low high] at op
        cases op
        exact .other (uninit_world span.1) ⟨_,_,span⟩ True.intro True.intro
  | @memCopy _ _ _ _ _ _ r _ _ sp copy rd elems =>
    cases right with
    | other _ sat => cases sat
    | memOwn _ lin => rw [copy] at lin; cases lin
    | @memCopy _ _ _ _ _ _ r' _ _ sp' _ rd' elems' =>
      cases r; cases r'
      obtain ⟨rfl,rfl⟩ := adjacent sp.1 sp'.1
      cases Option.some.inj (sp.2.1.symm.trans sp'.2.1)
      exact .memCopy (join_span sp sp') copy
        ((read_law elems.ordered elems'.ordered).mpr ⟨_,_,rd,rd',op⟩)
        ((elems.mapCover (fun _ _ b => b.monoW ⟨_,op⟩)).append
          (elems'.mapCover (fun _ _ b => b.monoW ⟨_,(PCM.op_comm ..).trans op⟩)) (PCM.op_unit_left _))
  | @memOwn _ _ _ _ _ r _ _ _ sp lin elems join =>
    cases right with
    | other _ sat => cases sat
    | memCopy _ copy => rw [copy] at lin; cases lin
    | @memOwn _ _ _ _ _ r' _ _ _ sp' _ elems' join' =>
      cases r; cases r'
      obtain ⟨rfl,rfl⟩ := adjacent sp.1 sp'.1
      cases Option.some.inj (sp.2.1.symm.trans sp'.2.1)
      obtain ⟨_,_,outer,inner,res⟩ := interchange join join' op
      unfold ByteRange.world slotRange at outer
      have parts := outer
      rw [WorldPerm.slotRange_split elems.ordered elems'.ordered] at outer
      cases outer
      exact .memOwn (join_span sp sp') lin
        ((elems.mapCover (fun _ _ b => b.monoW ⟨_,parts⟩)).append
          (elems'.mapCover (fun _ _ b => b.monoW ⟨_,(PCM.op_comm ..).trans parts⟩)) inner) res

private theorem split_ticket
    (idx : index p = some env) (sc : schemaOK env = true)
    (size : ty.byteSize? p.wordWidth p.schema = some n)
    (cut : Cut a.inst l m h n lo mid hi)
    (vis : One p s g bm t a (.reclaim pr ty c l h perm) w) :
    ∃ x y, One p s g bm t a (.reclaim pr ty c l m perm) x ∧
      One p s g bm t a (.reclaim pr ty c m h perm) y ∧ PCM.op x y = some w := by
  cases vis with
  | other den sat lk allow =>
    cases perm with
    | read => cases allow
    | uninit =>
      obtain ⟨dyn,⟨k,b,e⟩,br,⟨blk,get,alive,_,bound⟩⟩ := sat
      obtain ⟨pid,pe,et,r,id,find,res,range,link⟩ := lk
      cases Option.some.inj (range.symm.trans br)
      cases mode : pe.mode <;> rw [mode] at link
      case ro => cases link
      obtain ⟨rfl,seen⟩ := link
      obtain ⟨cell,left,right⟩ := byteRange_inv br
      have eb : b = lo := Option.some.inj (left.symm.trans cut.left)
      have ee : e = hi := Option.some.inj (right.symm.trans cut.right)
      subst b; subst e
      have pre := mk_range cell left cut.center cut.low
      have post := mk_range cell cut.center right cut.high
      obtain ⟨_,_,dx,dy,op⟩ := (ticket_law id pre post cut.low cut.high).mp den
      refine ⟨_,_,.other dx ⟨dyn,_,pre,blk,get,fun lt => alive (Nat.lt_of_lt_of_le lt cut.high),
        cut.low,Nat.le_trans cut.high bound⟩ ⟨_,_,_,_,id,find,res,pre,?_⟩ True.intro,
        .other dy ⟨dyn,_,post,blk,get,fun lt => alive (Nat.lt_of_le_of_lt cut.low lt),
        cut.high,bound⟩ ⟨_,_,_,_,id,find,res,post,?_⟩ True.intro,op⟩
      · rw [mode]; exact ⟨rfl,fun _ a b => seen _ a (Nat.lt_of_lt_of_le b cut.high)⟩
      · rw [mode]; exact ⟨rfl,fun _ a b => seen _ (Nat.le_trans cut.low a) b⟩
  | reclaimCopy den id get mode sp copy elems seen disj =>
    obtain ⟨hlo,hhi,left,right⟩ := span_cut idx sc size cut sp
    subst lo; subst hi
    obtain ⟨_,_,dx,dy,op⟩ := (ticket_law id left.1 right.1 cut.low cut.high).mp den
    obtain ⟨_,_,part,pre,post⟩ := elems.split ((size_resolved sp.2.1).trans size) mid
      cut.low cut.high (Nat.mod_eq_zero_of_dvd cut.dividesLeft)
    cases empty_left part
    rw [PCM.op_comm] at part
    cases empty_left part
    exact ⟨_,_,.reclaimCopy dx id get mode left copy pre
      ⟨fun _ a b => seen.caught _ a (Nat.lt_of_lt_of_le b cut.high)⟩
      (fun e mem k a b => disj e mem k a (Nat.lt_of_lt_of_le b cut.high)),
      .reclaimCopy dy id get mode right copy post
      ⟨fun _ a b => seen.caught _ (Nat.le_trans cut.low a) b⟩
      (fun e mem k a b => disj e mem k (Nat.le_trans cut.low a) b),op⟩
  | reclaimOwn den id get mode sp lin elems seen inner =>
    obtain ⟨hlo,hhi,left,right⟩ := span_cut idx sc size cut sp
    subst lo; subst hi
    obtain ⟨_,_,dx,dy,op⟩ := (ticket_law id left.1 right.1 cut.low cut.high).mp den
    obtain ⟨_,_,_,_,_,part,pre,post⟩ := elems.split ((size_resolved sp.2.1).trans size)
      mid cut.low cut.high (Nat.mod_eq_zero_of_dvd cut.dividesLeft)
    obtain ⟨sa,sb⟩ := WorldVisible.factor part inner
    exact ⟨_,_,.reclaimOwn dx id get mode left lin pre
      ⟨fun _ a b => seen.caught _ a (Nat.lt_of_lt_of_le b cut.high)⟩ sa,
      .reclaimOwn dy id get mode right lin post
      ⟨fun _ a b => seen.caught _ (Nat.le_trans cut.low a) b⟩ sb,op⟩

private theorem join_ticket (old : ConcGhost.Valid p types s env g)
    (left : One p s g bm t a (.reclaim pr ty c l m perm) w₁)
    (right : One p s g bm t a (.reclaim pr ty c m h perm) w₂) (op : PCM.op w₁ w₂ = some w) :
    One p s g bm t a (.reclaim pr ty c l h perm) w := by
  cases left with
  | other den sat lk allow =>
    cases perm with
    | read => cases allow
    | uninit =>
      cases right with
      | other den' sat' lk' =>
        obtain ⟨dyn,⟨k,b,e⟩,br,live⟩ := sat
        obtain ⟨_,⟨k',b',e'⟩,br',live'⟩ := sat'
        obtain ⟨rfl,rfl⟩ := adjacent br br'
        obtain ⟨pid,pe,et,r,id,get,res,range,link⟩ := lk
        obtain ⟨_,_,_,_,id',get',_,range',link'⟩ := lk'
        cases Option.some.inj (range.symm.trans br)
        cases Option.some.inj (range'.symm.trans br')
        cases Option.some.inj (id.symm.trans id')
        cases Option.some.inj (get.symm.trans get')
        cases mode : pe.mode <;> rw [mode] at link link'
        case ro => cases link
        obtain ⟨rfl,seen⟩ := link
        obtain ⟨_,seen'⟩ := link'
        obtain ⟨cell,a',_⟩ := byteRange_inv br
        obtain ⟨_,_,b'⟩ := byteRange_inv br'
        have all := join_live live live'
        obtain ⟨_,_,_,low,_⟩ := live
        obtain ⟨_,_,_,high,_⟩ := live'
        have total := mk_range cell a' b' (Nat.le_trans low high)
        refine .other ((ticket_law id br br' low high).mpr ⟨_,_,den,den',op⟩)
          ⟨dyn,_,total,all⟩ ⟨_,_,_,_,id,get,res,total,?_⟩ True.intro
        rw [mode]
        exact ⟨rfl,fun x l h => (Nat.lt_or_ge x e).elim (seen x l) (fun le => seen' x le h)⟩
  | @reclaimCopy _ _ _ _ _ _ _ r _ _ _ _ _ den id get mode sp copy elems seen disj =>
    cases right with
    | other _ _ _ bad => cases bad
    | reclaimOwn _ _ _ _ _ lin => rw [copy] at lin; cases lin
    | @reclaimCopy _ _ _ _ _ _ _ r' _ _ _ _ _ den' id' get' _ sp' _ elems' seen' disj' =>
      cases r; cases r'
      obtain ⟨rfl,rfl⟩ := adjacent sp.1 sp'.1
      cases Option.some.inj (id.symm.trans id')
      cases Option.some.inj (get.symm.trans get')
      cases Option.some.inj (sp.2.1.symm.trans sp'.2.1)
      refine .reclaimCopy ((ticket_law id sp.1 sp'.1 elems.ordered elems'.ordered).mpr
        ⟨_,_,den,den',op⟩) id get mode (join_span sp sp') copy
        (elems.append elems' (PCM.op_unit_left _)) (join_seen seen seen') ?_
      intro e mem k low high same
      exact (Nat.lt_or_ge k _).elim (fun lt => disj e mem k low lt same)
        (fun le => disj' e mem k le high same)
  | @reclaimOwn _ _ _ _ _ _ r _ _ _ _ _ _ _ den id get mode sp lin elems seen inner =>
    cases right with
    | other _ _ _ bad => cases bad
    | reclaimCopy _ _ _ _ _ copy => rw [copy] at lin; cases lin
    | @reclaimOwn _ _ _ _ _ _ r' _ _ _ _ _ _ _ den' id' get' _ sp' _ elems' seen' inner' =>
      cases r; cases r'
      obtain ⟨rfl,rfl⟩ := adjacent sp.1 sp'.1
      cases Option.some.inj (id.symm.trans id')
      cases Option.some.inj (get.symm.trans get')
      cases Option.some.inj (sp.2.1.symm.trans sp'.2.1)
      obtain ⟨_,part⟩ := join_owned (t := t) old get mode elems.toRoOwnedRange elems'.toRoOwnedRange
      exact .reclaimOwn ((ticket_law id sp.1 sp'.1 elems.toRange.ordered elems'.toRange.ordered).mpr
        ⟨_,_,den,den',op⟩) id get mode (join_span sp sp') lin
        (elems.append elems' part) (join_seen seen seen') (WorldVisible.join_op part inner inner')

private theorem divide_sound {flag k j b r v} (wf : ConcStateWf p types s)
    (idx : index p = some env) (act : Active p types s g g.log t a.toActivation)
    (edge : divide env a.ctx flag k j b r v = some y)
    (tags : Many p s g bm t a a.ctx a.frameWorld) :
    y.vs = a.ctx.vs ∧ Many p s g bm t a y a.frameWorld := by
  obtain ⟨⟨cap,x⟩,take,rest⟩ := option_bind_some edge
  obtain ⟨n,test,rest⟩ := option_bind_some rest
  obtain ⟨τ,ty,c,perm,l,h,rfl,size⟩ := segment_of idx test
  obtain ⟨_,ends,rest⟩ := option_bind_some rest
  rw [segment_ends] at ends
  cases ends
  obtain ⟨m,part,rest⟩ := option_bind_some rest
  obtain ⟨_,lhs,rest⟩ := option_bind_some rest
  rw [segment_range] at lhs
  cases lhs
  obtain ⟨z,left,rest⟩ := option_bind_some rest
  obtain ⟨_,rhs,right⟩ := option_bind_some rest
  rw [segment_range] at rhs
  cases rhs
  have wx := Ctx.take_wf act.context take
  have wz := Ctx.bindC_wf wx left
  have edit := EditOk.take take (segment_ord ..)
  have vals : ∀ r v, x.val r = some v → ∃ z, ConcValSat p s.heap.raw g.pools g.log a.inst v z := by
    unfold Ctx.val
    rw [edit.vs]
    intro r v val
    obtain ⟨z,_,sat,_⟩ := act.regsSat _ _ val
    exact ⟨z,sat⟩
  obtain ⟨lo,mid,hi,cut⟩ := from_lengths vals part
  have split : ∀ {w}, One p s g bm t a (segment τ ty c perm l h) w →
      ∃ x y, One p s g bm t a (segment τ ty c perm l m) x ∧
        One p s g bm t a (segment τ ty c perm m h) y ∧ PCM.op x y = some w := by
    intro w cap
    cases τ with
    | none => exact split_mem idx (schema_ok idx wf.verified) size cut cap
    | some => exact split_ticket idx (schema_ok idx wf.verified) size cut cap
  refine ⟨((edit.trans (.bind wx left (segment_ord ..))).trans
    (.bind wz right (segment_ord ..))).vs,?_⟩
  obtain ⟨_,_,hd,tl,op⟩ := extract_cap (a := a) (t := t) (s := s) (g := g) take tags
  obtain ⟨_,_,pre,post,join⟩ := split hd
  rw [PCM.op_comm] at join
  obtain ⟨_,inner,outer⟩ := PCM.op_assoc_right join op
  exact insert_cap wz right post (insert_cap wx left pre tl inner) outer

private theorem append_sound {flag k j b}
    (old : ConcGhost.Valid p types s env g) (idx : index p = some env)
    (act : Active p types s g g.log t a.toActivation)
    (edge : appendMem env a.ctx flag k j b = some y)
    (tags : Many p s g bm t a a.ctx a.frameWorld) :
    y.vs = a.ctx.vs ∧ Many p s g bm t a y a.frameWorld := by
  obtain ⟨⟨cap,x⟩,take,rest⟩ := option_bind_some edge
  obtain ⟨⟨u,z⟩,next,rest⟩ := option_bind_some rest
  obtain ⟨_,test,rest⟩ := option_bind_some rest
  obtain ⟨τ,ty,c,perm,l,m,rfl,_⟩ := segment_of idx test
  obtain ⟨_,ends,rest⟩ := option_bind_some rest
  rw [segment_ends] at ends
  cases ends
  obtain ⟨⟨_,h⟩,_,rest⟩ := option_bind_some rest
  obtain ⟨_,same,finalBind⟩ := option_bind_some rest
  have eq := of_decide_eq_true (passed same)
  rw [segment_range] at eq
  have hu := Option.some.inj eq
  subst u
  obtain ⟨_,out,bind⟩ := option_bind_some finalBind
  rw [segment_range] at out
  cases out
  have edit := (EditOk.take take (segment_ord ..)).trans (.take next (segment_ord ..))
  have wf := edit.wf act.context
  refine ⟨(edit.trans (.bind wf bind (segment_ord ..))).vs,?_⟩
  obtain ⟨_,_,a₁,tl,op⟩ := extract_cap take tags
  obtain ⟨_,_,a₂,tl',part⟩ := extract_cap next tl
  obtain ⟨_,join,whole⟩ := PCM.op_assoc_left part op
  refine insert_cap wf bind ?_ tl' whole
  cases τ with
  | none => exact join_mem a₁ a₂ join
  | some => exact join_ticket old a₁ a₂ join


private theorem position_resource {w} {c d : C} {l' h' : PosExpr}
    (ends : endpoints c = some (l,h)) (out : rerange l' h' c = some d)
    (eq : ∀ cell, a.inst.byteRange cell l' h' = a.inst.byteRange cell l h)
    (vis : One p s g bm t a c w) : One p s g bm t a d w := by
  obtain ⟨de,fs⟩ := position_flat (s := s) (p := p) (tid := t.tid) (frame := t.frameId) ends out eq
  cases vis with
  | tag den sat lk br bytes pl =>
    cases ends; cases out
    exact .tag (de.trans den) (fs.mpr sat) lk ((eq _).trans br) bytes pl
  | other den sat lk ok =>
    refine .other (de.trans den) (fs.mpr sat) (position_link ends out eq lk) ?_
    cases c <;> cases ends <;> cases out <;> first | exact True.intro | skip
    all_goals cases ‹MemPerm› <;> exact ok
  | memCopy span copy rd elems =>
    cases ends; cases out
    exact .memCopy ⟨(eq _).trans span.1,span.2⟩ copy rd elems
  | memOwn span copy elems op =>
    cases ends; cases out
    exact .memOwn ⟨(eq _).trans span.1,span.2⟩ copy elems op
  | reclaimCopy den id get mode span copy elems seen disj =>
    cases ends; cases out
    exact .reclaimCopy (de.trans den) id get mode ⟨(eq _).trans span.1,span.2⟩ copy elems seen disj
  | reclaimOwn den id get mode span copy elems seen inner =>
    cases ends; cases out
    exact .reclaimOwn (de.trans den) id get mode ⟨(eq _).trans span.1,span.2⟩ copy elems seen inner
  | pack => cases ends

private theorem cast_cap {k sym src dst} (act : Active p types s g g.log t a.toActivation)
    (edge : Verify.ghost env a.ctx (.castPosCap k sym src dst) = some y)
    (tags : Many p s g bm t a a.ctx a.frameWorld) :
    y.vs = a.ctx.vs ∧ Many p s g bm t a y a.frameWorld := by
  obtain ⟨⟨u,v⟩,pr,rest⟩ := option_bind_some edge
  obtain ⟨eq,ch⟩ := cast_pair act pr
  obtain ⟨⟨c,x⟩,take,rest⟩ := option_bind_some rest
  obtain ⟨⟨lo,hi⟩,ends,rest⟩ := option_bind_some rest
  obtain ⟨d,out,bind⟩ := option_bind_some rest
  have range := position_range (replacePos_sound eq lo) (replacePos_sound eq hi)
  obtain ⟨_,_,hd,tl,op⟩ := extract_cap take tags
  exact ⟨(Ctx.bindC_inv bind).2.2.1.trans (Ctx.take_inv take).2.2.1,
    insert_cap (Ctx.take_wf act.context take) bind
    (position_resource ends out range hd) tl op⟩

private theorem empty_mem {b i j} (act : Active p types s g g.log t a.toActivation)
    (edge : Verify.ghost env a.ctx (.emptyMem b i j) = some y)
    (tags : Many p s g bm t a a.ctx a.frameWorld) :
    y.vs = a.ctx.vs ∧ Many p s g bm t a y a.frameWorld := by
  obtain ⟨⟨c,x⟩,take,rest⟩ := option_bind_some edge
  cases c <;> try cases rest
  obtain ⟨_,test,bind⟩ := option_bind_some rest
  obtain ⟨rfl,rfl⟩ := of_decide_eq_true (passed test)
  have wx := Ctx.take_wf act.context take
  obtain ⟨_,_,hd,tl,op⟩ := extract_cap take tags
  refine ⟨((EditOk.take take True.intro).trans (.bind wx bind True.intro)).vs,
    insert_cap wx bind ?_ tl op⟩
  have vis := empty_flip (b := b) hd.toCapVis
  cases b with
  | false => cases vis with | flat den sat lk => exact .other den sat lk trivial
  | true =>
    cases vis with
    | flat _ sat => cases sat
    | copy sp cp rd es =>
      have eq := empty_span sp.1
      cases es with
      | nil => exact .memCopy sp cp rd .nil
      | cons _ pos _ tail =>
        exact False.elim (Nat.not_lt_of_ge (Nat.le_trans (vacant tail).1 (Nat.le_of_eq eq.symm)) (Nat.lt_add_of_pos_right pos))
    | own sp lin es join =>
      have eq := empty_span sp.1
      cases es with
      | nil => exact .memOwn sp lin .nil join
      | cons _ pos _ tail =>
        exact False.elim (Nat.not_lt_of_ge (Nat.le_trans (vacant tail).1 (Nat.le_of_eq eq.symm)) (Nat.lt_add_of_pos_right pos))

private theorem dup_imm {i j k} (act : Active p types s g g.log t a.toActivation)
    (edge : Verify.ghost env a.ctx (.dupImm i j k) = some y)
    (tags : Many p s g bm t a a.ctx a.frameWorld) :
    y.vs = a.ctx.vs ∧ Many p s g bm t a y a.frameWorld := by
  obtain ⟨⟨c,x⟩,take,rest⟩ := option_bind_some edge
  obtain ⟨_,test,both⟩ := option_bind_some rest
  have imm := passed test
  have ord := imm_ordinary imm
  change (x.bindC j c >>= fun z => z.bindC k c >>= fun u => some u) = some y at both
  obtain ⟨z,left,rest⟩ := option_bind_some both
  obtain ⟨_,right,out⟩ := option_bind_some rest
  cases out
  have wx := Ctx.take_wf act.context take
  have wz := Ctx.bindC_wf wx left
  refine ⟨(((EditOk.take take ord).trans (.bind wx left ord)).trans (.bind wz right ord)).vs,?_⟩
  obtain ⟨_,_,hd,tl,op⟩ := extract_cap (a := a) (t := t) (s := s) (g := g) take tags
  obtain ⟨_,inner,outer⟩ := PCM.op_assoc_right (imm_factor imm hd.toCapVis) op
  exact insert_cap wz right hd (insert_cap wx left hd tl inner) outer


private theorem family {f : Family} {q r}
    (idx : index p = some env) (sc : schemaOK env = true)
    (old : One p s g bm t a (f.cap q) w)
    (new : Resource p s g g.log t a (f.cap r) w₁)
    (cp : f.cart p) : One p s g bm t a (f.cap r) w₁ := by
  cases f with
  | mem =>
    cases old with
    | other _ sat => cases sat
    | memOwn _ lin => exact False.elim (Bool.noConfusion (lin.symm.trans cp))
    | memCopy sp copy _ es =>
      cases new with
      | flat _ sat => cases sat
      | own _ lin => cases copy.symm.trans lin
      | copy sp' _ rd =>
        cases Option.some.inj (sp.1.symm.trans sp'.1)
        exact .memCopy sp copy rd (es.rebindCover idx sc (fun _ x y _ => paid rd x y))
  | tag =>
    cases old with
    | other _ _ _ no => cases no
    | tag _ _ _ br _ pl =>
      cases new with
      | flat den sat lk =>
        refine .tag den sat lk br ?_ pl
        intro k low high
        dsimp only [Family.cap] at den
        rw [denoteFlatCap,br,Option.bind_eq_bind,Option.bind_some] at den
        obtain ⟨_,_,tail⟩ := option_bind_some den
        split at tail
        · rename_i eq
          rw [Nat.beq_eq.mp eq] at high
          exact False.elim (Nat.not_lt_of_ge low high)
        obtain ⟨_,mode,out⟩ := option_bind_some tail
        obtain ⟨_,_,rfl⟩ := unmap mode
        cases out
        right
        exact congrArg Perm.isReadable (SortedFinMap.lookup_range_in _ (Key.slot_strictMono _) low high _)
  | _ => cases new with | flat den sat lk => exact .other den sat lk trivial

variable {q₁ q₂ : ShareExpr}
private theorem split_cap {k j n} (idx : index p = some env)
    (sc : schemaOK env = true)
    (act : Active p types s g g.log t a.toActivation)
    (edge : Verify.ghost env a.ctx (.splitCap k j n q₁ q₂) = some y)
    (tags : Many p s g bm t a a.ctx a.frameWorld) :
    y.vs = a.ctx.vs ∧ Many p s g bm t a y a.frameWorld := by
  obtain ⟨⟨c,x⟩,take,rest⟩ := option_bind_some edge
  obtain ⟨d,sh,rest⟩ := option_bind_some rest
  obtain ⟨f,rfl⟩ := as_family sh
  obtain ⟨_,test,rest⟩ := option_bind_some rest
  have sum : q₁.add? q₂ = some d := of_decide_eq_true (passed test)
  obtain ⟨_,left,rest⟩ := option_bind_some rest
  obtain ⟨_,right,rest⟩ := option_bind_some rest
  rw [f.reshare] at left right
  cases left; cases right
  obtain ⟨_,valid,both⟩ := option_bind_some rest
  obtain ⟨vl,vr⟩ := (Bool.and_eq_true _ _).mp (passed valid)
  have cart : f.cart p := (one_pair sum).elim (f.copy_valid idx vl) (f.copy_valid idx vr)
  change (x.bindC j (f.cap q₁) >>= fun z => z.bindC n (f.cap q₂) >>= fun u => some u) = some y at both
  obtain ⟨z,left,rest⟩ := option_bind_some both
  obtain ⟨_,right,out⟩ := option_bind_some rest
  cases out
  have wx := Ctx.take_wf act.context take
  have wz := Ctx.bindC_wf wx left
  have edit := EditOk.take take (f.ord _)
  refine ⟨((edit.trans (.bind wx left (f.ord _))).trans (.bind wz right (f.ord _))).vs,?_⟩
  obtain ⟨_,_,hd,tl,op⟩ := extract_cap (a := a) (t := t) (s := s) (g := g) take tags
  obtain ⟨_,add,val,iff⟩ := model cart hd.toCapVis
  obtain ⟨_,_,v₁,v₂,join⟩ := (add sum _).mp val
  rw [PCM.op_comm] at join
  obtain ⟨_,part,whole⟩ := PCM.op_assoc_right join op
  exact insert_cap wz right (family idx sc hd ((iff _ _).mpr v₂) cart)
    (insert_cap wx left (family idx sc hd ((iff _ _).mpr v₁) cart) tl part) whole

private theorem join_cap {k j n}
    (idx : index p = some env) (sc : schemaOK env = true)
    (act : Active p types s g g.log t a.toActivation)
    (edge : Verify.ghost env a.ctx (.joinCap k j n) = some y)
    (tags : Many p s g bm t a a.ctx a.frameWorld) :
    y.vs = a.ctx.vs ∧ Many p s g bm t a y a.frameWorld := by
  obtain ⟨⟨c,x⟩,take,rest⟩ := option_bind_some edge
  obtain ⟨⟨u,z⟩,next,rest⟩ := option_bind_some rest
  obtain ⟨a₁,_,rest⟩ := option_bind_some rest
  obtain ⟨a₂,sh,rest⟩ := option_bind_some rest
  obtain ⟨f,rfl⟩ := as_family sh
  obtain ⟨_,test,rest⟩ := option_bind_some rest
  have eq := of_decide_eq_true (passed test)
  rw [f.reshare] at eq
  cases eq
  obtain ⟨d,sum,rest⟩ := option_bind_some rest
  obtain ⟨_,out,bind⟩ := option_bind_some rest
  rw [f.reshare] at out
  cases out
  have edit := (EditOk.take take (f.ord _)).trans (EditOk.take next (f.ord _))
  have wf := edit.wf act.context
  refine ⟨(edit.trans (.bind wf bind (f.ord _))).vs,?_⟩
  obtain ⟨_,_,v₁,tl,op⟩ := extract_cap (a := a) (t := t) (s := s) (g := g) take tags
  obtain ⟨_,_,v₂,tl',part⟩ := extract_cap next tl
  obtain ⟨_,join,whole⟩ := PCM.op_assoc_left part op
  have cart := (one_pair sum).elim (Family.copy_vis v₁.toCapVis) (Family.copy_vis v₂.toCapVis)
  obtain ⟨_,add,val,iff⟩ := model cart v₁.toCapVis
  exact insert_cap wf bind (family idx sc v₁ ((iff _ _).mpr ((add sum _).mpr
    ⟨_,_,val,(iff _ _).mp v₂.toCapVis,join⟩)) cart) tl' whole



private def Values (p : Prog) (s : ConcState) (g : ConcGhost) (bm : Placement.ByteMap)
    (i : Inst) (x : Ctx) (rs : RegEnv) (cur : View) (eff : Nat → View) :=
  ∀ j v z, x.val j = some v → rs.find? j = some z → ValProv p s g bm i cur (eff j) v z

private theorem values_bind {d v u} {rs : RegEnv} {cur : View} {eff eff' : Nat → View}
    (bind : x.bindV d v = some y)
    (vals : Values p s g bm i x rs cur eff) (keep : ∀ j, j ≠ d → eff' j = eff j)
    (value : ValProv p s g bm i cur (eff' d) v u) :
    Values p s g bm i y (rs.insert d u) cur eff' := by
  intro j ty val hv get
  by_cases same : j = d
  · subst j
    cases Option.some.inj ((Ctx.bindV_val_same bind).symm.trans hv)
    rw [SortedMap.find?_insert_same] at get
    cases get
    exact value
  rw [SortedMap.find?_insert_ne _ _ same] at get
  rw [keep j same]
  exact vals _ _ _ ((Ctx.bindV_val_ne bind same).symm.trans hv) get

private theorem values_erase {d v u} {rs : RegEnv}
    (bind : x.bindV d v = some y)
    (vals : Values p s g bm i x rs t.curView t.effView)
    (value : ValProv p s g bm i t.curView (t.curView.join ((t.deps.erase d).get d)) v u) :
    Values p s g bm i y (rs.insert d u) t.curView (fun j => t.curView.join ((t.deps.erase d).get j)) := by
  refine values_bind bind vals ?_ value
  intro j ne
  unfold ThreadState.effView RegDep.erase RegDep.get
  dsimp only
  rw [SortedMap.find?_erase_ne _ ne]

private theorem cast_val {v u x cur eff}
    (eq : i.evalPos l = i.evalPos h) (cast : castV l h v = some u)
    (val : ValProv p s g bm i cur eff v x) : ValProv p s g bm i cur eff u x := by
  cases v <;> cases cast <;> try exact True.intro
  cases ‹Owner PoolRef› <;> cases x <;> try exact True.intro
  intro pid lo hi ty key live left right res
  exact val _ _ _ _ key live ((replacePos_sound eq _).symm.trans left)
    ((replacePos_sound eq _).symm.trans right) res

private def Success (p : Prog) (types : ProgTypes) (env : Env) (s : ConcState) (g : ConcGhost)
    (bm : Placement.ByteMap) (z : Placement.MsgMap) (c : SchedChoice)
    (mmio : MmioOracle) (ext : ExternOracle) (limit : Nat) :=
  ∃ s' ev g' ed, stepConc p types mmio ext limit s c = .ok s' ev ∧
    GhostStep p types s env g c s' g' ev ∧
    ProvInv p types env s' g' (ed.bytes bm) (ed.messages z) ∧
    UnaryEdit p types s s' bm ev ed

private theorem step_local {c : SchedChoice} {mmio ext limit op rs ds}
    (ver : verifyProg p = .ok ()) (idx : index p = some env)
    (inv : ProvInv p types env s g bm z)
    (choice : AdmissibleChoice p s c)
    (get : s.threads.find? c.tid = some t) (expr : t.expr = .step (.ghost op) next)
    (old : ConcGhost.Valid p types s env g)
    (look : g.threads.find? c.tid = some a)
    (edge : Verify.ghost env a.ctx op = some y)
    (move : ∀ ft, Conc.ghost p.wordWidth ft s {t with expr := next} op = some (s,resume t next rs ds,.ghost))
    (ok : Local p types s g t a y rs ds)
    (out : Many p s g bm t a y a.frameWorld)
    (vs : Values p s g bm a.inst y rs t.curView (fun j => t.curView.join (ds.get j))) :
    Success p types env s g bm z c mmio ext limit := by
  obtain ⟨run,gs⟩ := local_run (mmio := mmio) (ext := ext) (limit := limit)
    choice get expr old look edge move ok
  refine ⟨_,_,_,.keep,run,gs,?_,.keep rfl rfl⟩
  apply inv.ofSameHeap ver idx old (gs.valid' choice.1) rfl rfl rfl rfl (packLogExt_refl _)
  intro k b r gh th
  change (s.threads.insert c.tid (resume t next rs ds)).find? k = some r at th
  by_cases eq : k = c.tid
  · subst k
    rw [ctx_same look] at gh
    rw [SortedMap.find?_insert_same] at th
    cases gh
    cases th
    right
    have done := (selected choice get).2.1
    refine ⟨fun _ => ?_,fun _ h => by cases done.symm.trans h⟩
    obtain ⟨_,_,frames,ret⟩ := inv.threads _ _ _ look get done
    have f := inv.sameHeapFrame (s' := put s c.tid (resume t next rs ds))
      (g' := putCtx g c.tid y) ver idx old rfl rfl rfl rfl (packLogExt_refl _)
    have body := (thread_at old (packLogExt_refl _) get look).2.2.1.body
    unfold ThreadBodyWf at body
    rw [done] at body
    obtain ⟨_,_,_,_,saved,_,prod⟩ := body
    obtain ⟨_,tail,_⟩ := option_bind_some prod
    have tid := (selected choice get).1
    rw [← tid] at frames
    have stack := f.saved saved frames tail trivial
    unfold Many at out
    rw [tid] at stack out
    exact ⟨⟨⟨f.capList f.live out trivial,fun _ _ _ hv reg =>
      f.val f.live (vs _ _ _ hv reg) (.inl rfl)⟩,stack⟩,ret⟩
  rw [ctx_ne eq] at gh
  rw [SortedMap.find?_insert_ne _ _ eq] at th
  exact .inl ⟨gh,th⟩


private def Update (p : Prog) (types : ProgTypes) (s : ConcState) (g : ConcGhost)
    (bm : Placement.ByteMap) (t : ThreadState) (a : ThreadGhost) (y : Ctx)
    (rs : RegEnv := t.regs) (ds : RegDep t.acqView := t.deps) :=
  ∃ i w, Reframe p types s g t a y i w rs ds ∧
    TagCapListLive p s g bm t.tid t.frameId t.curView i (y.liveCaps.map Prod.snd) w ∧
    Values p s g bm i y rs t.curView (fun j => t.curView.join (ds.get j))

private theorem step_frame {c : SchedChoice} {mmio ext limit op rs ds}
    (ver : verifyProg p = .ok ()) (idx : index p = some env)
    (inv : ProvInv p types env s g bm z)
    (choice : AdmissibleChoice p s c)
    (get : s.threads.find? c.tid = some t) (expr : t.expr = .step (.ghost op) next)
    (old : ConcGhost.Valid p types s env g)
    (look : g.threads.find? c.tid = some a) (edge : Verify.ghost env a.ctx op = some y)
    (move : ∀ ft, Conc.ghost p.wordWidth ft s {t with expr := next} op = some (s,resume t next rs ds,.ghost))
    (ok : Update p types s g bm t a y rs ds) :
    Success p types env s g bm z c mmio ext limit := by
  obtain ⟨i,w,refineStep,out,vals⟩ := ok
  obtain ⟨th,tw,gw,prod,run,gs⟩ := reframe_run (mmio := mmio) (ext := ext) (limit := limit)
    choice get expr old look edge move refineStep
  let b := {a with ctx := y, inst := i, frameWorld := w, threadWorld := th}
  let g' := revise g c.tid b tw gw
  let s' := put s c.tid (resume t next rs ds)
  have valid : ConcGhost.Valid p types s' env g' := gs.valid' choice.1
  have base := inv.sameHeapFrame (s' := s') (g' := g) ver idx old rfl rfl rfl rfl (packLogExt_refl _)
  have pool : Prov.poolsW g = g.poolWorld := by
    unfold Prov.poolsW
    rw [old.separated.pools]; rfl
  have poolSafe : Prov.Factor (Prov.poolsW g) g'.globalWorld := by
    rw [pool]
    exact ⟨_,(PCM.op_comm ..).trans valid.separated.total⟩
  have f : HeapFrame p s s' g g' bm (fun x => Prov.Factor x g'.globalWorld) True :=
    ⟨⟨base.schema,old.history,packLogExt_refl _,rfl,old.separated.pools,poolSafe,
      base.roFactor,base.roots,base.unique,fun h safe => h.trans safe,fun safe _ => safe,base.stable,
      fun _ h => ⟨h,rfl⟩,fun _ _ _ h => h,fun _ _ h => h,fun _ _ _ _ _ _ _ h => h,base.times⟩,
      fun h => h,rfl,rfl,rfl,base.block,rfl,base.back,base.both,base.realized,fun _ _ _ _ h => h⟩
  refine ⟨_,_,_,.keep,run,gs,f.rebuild ver idx old valid inv ?_,.keep rfl rfl⟩
  intro k d r gh hit
  change (revise g c.tid b tw gw).threads.find? k = some d at gh
  change (s.threads.insert c.tid (resume t next rs ds)).find? k = some r at hit
  by_cases eq : k = c.tid
  · subst k
    rw [revise_same look] at gh
    rw [SortedMap.find?_insert_same] at hit
    cases gh; cases hit
    have done := (selected choice get).2.1
    right
    refine ⟨fun _ => ?_,fun _ h => by cases done.symm.trans h⟩
    obtain ⟨_,_,frames,ret⟩ := inv.threads _ _ _ look get done
    have body := (thread_at old (packLogExt_refl _) get look).2.2.1.body
    unfold ThreadBodyWf at body
    rw [done] at body
    obtain ⟨_,_,_,_,saved,_⟩ := body
    obtain ⟨_,tail,op⟩ := option_bind_some prod
    have tid := (selected choice get).1
    rw [← tid] at frames
    have part : Prov.Factor th g'.globalWorld := by
      obtain ⟨_,_,_,_,op'⟩ := ConcStateWf.thread_disjoint_world valid
        (show g'.threads.find? c.tid = some b from revise_same look)
      exact ⟨_,op'⟩
    have stack := f.saved saved frames tail (f.smaller ⟨_,(PCM.op_comm ..).trans op⟩ part)
    rw [tid] at stack out
    exact ⟨⟨⟨f.capList f.live out (f.smaller ⟨_,op⟩ part),fun _ _ _ hv reg =>
      f.val f.live (vals _ _ _ hv reg) (.inl rfl)⟩,stack⟩,ret.ofStep (tg := a) old look get done refineStep.scope⟩
  rw [revise_ne eq] at gh
  rw [SortedMap.find?_insert_ne _ _ eq] at hit
  exact .inl ⟨gh,hit⟩

private theorem update_caps
    (edit : EditOk a.ctx y) (safe : Safe a.frameWorld w) (fits : Fits g.globalWorld a.frameWorld w)
    (closed : ∀ k c, y.cap k = some c → c.closedIn a.ctx.names = true)
    (linked : ∀ k c, y.cap k = some c → CapLinked p.wordWidth s.heap g.pools g.atoms a.inst t.curView c)
    (prod : Many p s g bm t a y w)
    (vals : Values p s g bm a.inst a.ctx t.regs t.curView t.effView) : Update p types s g bm t a y := by
  refine ⟨a.inst,w,?_,prod,?_⟩
  case refine_2 =>
    unfold Values Ctx.val
    rw [edit.vs]
    exact vals
  refine ⟨.same edit.vs edit.names,edit.joins,edit.loop,fun _ _ _ _ h => ⟨edit.old _ _ h id,rfl⟩,
    safe,fits,?_⟩
  intro l le act agree
  refine ⟨act.func,agree,edit.wf act.context,?_,?_,act.realizes,?_,
    prod.toCapListVis.mono_log le (fun _ e => e.mono_log le),linked,edit.stack act.stack⟩
  · rw [edit.names]
    unfold Ctx.val
    rw [edit.vs]
    exact act.valsClosed
  · rw [edit.names]
    exact closed
  · unfold Ctx.val
    rw [edit.vs]
    exact act.regsSat

private theorem replace_cap {i j c d}
    (act : Active p types s g g.log t a.toActivation)
    (take : a.ctx.take i = some (c,x)) (bind : x.bindC j d = some y)
    (src : ordinary c) (dst : ordinary d)
    (cl : d.closedIn a.ctx.names = true) (lk : CapLinked p.wordWidth s.heap g.pools g.atoms a.inst t.curView d)
    (convert : ∀ w, One p s g bm t a c w →
      ∃ w', One p s g bm t a d w' ∧ Safe w w' ∧ PCM.FPU w w') :
    Many p s g bm t a a.ctx a.frameWorld → Values p s g bm a.inst a.ctx t.regs t.curView t.effView →
    Update p types s g bm t a y := by
  intro tags vals
  have wf := Ctx.take_wf act.context take
  obtain ⟨_,_,hd,tl,op⟩ := extract_cap (a := a) (t := t) (s := s) (g := g) take tags
  obtain ⟨_,new,safe,upd⟩ := convert _ hd
  obtain ⟨_,op',lifted⟩ := PCM.fpu_frame upd op
  refine update_caps ((EditOk.take take src).trans (.bind wf bind dst))
    (safe.frame op op') (fun _ h => lifted _ _ h) ?_ ?_ (insert_cap wf bind new tl op') vals
  · intro k u h
    rcases from_bind wf bind h with rfl | old
    · exact cl
    exact act.capsClosed _ _ (from_take take old)
  · intro k u h
    rcases from_bind wf bind h with rfl | old
    · exact lk
    exact act.linked _ _ (from_take take old)

private theorem discard_cap {i c}
    (act : Active p types s g g.log t a.toActivation)
    (take : a.ctx.take i = some (c,y)) (ord : ordinary c)
    (safe : ∀ w, One p s g bm t a c w → Safe w .empty) :
    Many p s g bm t a a.ctx a.frameWorld → Values p s g bm a.inst a.ctx t.regs t.curView t.effView →
    Update p types s g bm t a y := by
  intro tags vals
  obtain ⟨_,r,hd,tl,op⟩ := extract_cap (a := a) (t := t) (s := s) (g := g) take tags
  refine update_caps (EditOk.take take ord) ((safe _ hd).frame op (PCM.op_unit_left r)) ?_
    (fun _ _ h => act.capsClosed _ _ (from_take take h))
    (fun _ _ h => act.linked _ _ (from_take take h)) tl vals
  intro rest all
  obtain ⟨_,part,_⟩ := PCM.op_assoc_right op all
  exact ⟨_,part⟩

private theorem drop_imm {k} (act : Active p types s g g.log t a.toActivation)
    (edge : Verify.ghost env a.ctx (.dropImm k) = some y) :
    Many p s g bm t a a.ctx a.frameWorld → Values p s g bm a.inst a.ctx t.regs t.curView t.effView →
    Update p types s g bm t a y := by
  obtain ⟨⟨c,x⟩,take,rest⟩ := option_bind_some edge
  obtain ⟨_,guard,out⟩ := option_bind_some rest
  cases out
  exact discard_cap act take (imm_ordinary (passed guard)) (fun _ => fun hd => imm_erase (passed guard) hd.toCapVis)

private theorem drop_brand {k} (act : Active p types s g g.log t a.toActivation)
    (edge : Verify.ghost env a.ctx (.dropBrand k) = some y) :
    Many p s g bm t a a.ctx a.frameWorld → Values p s g bm a.inst a.ctx t.regs t.curView t.effView →
    Update p types s g bm t a y := by
  obtain ⟨⟨c,x⟩,take,rest⟩ := option_bind_some edge
  cases c <;> cases rest
  apply discard_cap act take True.intro
  intro w vis
  cases vis with
  | other den =>
    rw [denoteFlatCap] at den
    cases den' : a.inst.evalNom .brand _ <;> rw [den'] at den <;> cases den
    exact safe_singleton .discard

private theorem static_cap {k} (old : ConcGhost.Valid p types s env g)
    (act : Active p types s g g.log t a.toActivation)
    (factor : ∃ r, PCM.op a.frameWorld r = some g.globalWorld)
    (edge : Verify.ghost env a.ctx (.staticCap k) = some y) :
    Many p s g bm t a a.ctx a.frameWorld → Values p s g bm a.inst a.ctx t.regs t.curView t.effView →
    Update p types s g bm t a y := by
  intro tags vals
  have allowed : ∀ f : Perm × Perm, PCM.op f.1 f.2 = some (g.globalWorld.lookup (.poolCap 0)) →
      ∃ d, PCM.op Perm.imm f.1 = some d := by
    rintro ⟨v,u⟩ op
    change PCM.op v u = _ at op
    have static := (old.heap _ (packLogExt_refl g.log) old.history).loans.staticCap
    cases v with
    | empty => exact ⟨_,rfl⟩
    | imm => exact ⟨_,rfl⟩
    | share =>
      obtain ⟨_,eq⟩ := perm_op_share_left op
      rw [eq] at static; rcases static with h | h <;> cases h
    | atomic =>
      obtain ⟨_,eq⟩ := perm_op_atomic_left op
      rw [eq] at static; rcases static with h | h <;> cases h
    | uninit =>
      rw [Perm.exclusive_uninit _ _ op] at op
      rw [← Option.some.inj (show some Perm.uninit = _ from op)] at static
      rcases static with h | h <;> cases h
  obtain ⟨_,op,safe,fits⟩ := mint .permanent allowed factor
  change a.ctx.bindC k (.poolCap .static .imm (.ro true)) = some y at edge
  have lk : CapLinked p.wordWidth s.heap g.pools g.atoms a.inst t.curView (.poolCap .static .imm (.ro true)) :=
    ⟨0,rfl,.inl rfl,.inl ⟨rfl,rfl⟩,fun h => by cases h⟩
  have token : One p s g bm t a (.poolCap .static .imm (.ro true))
      (.poolCapPerm 0 .imm) := .other rfl (fun _ => ⟨rfl,rfl⟩) lk True.intro
  refine update_caps (EditOk.bind act.context edge True.intro) safe fits ?_ ?_
    (insert_cap act.context edge token tags op) vals
  · intro j u h
    rcases from_bind act.context edge h with rfl | prior
    · rfl
    exact act.capsClosed _ _ prior
  intro j u h
  rcases from_bind act.context edge h with rfl | prior
  · exact lk
  exact act.linked _ _ prior

private theorem drop_mem {k j} (idx : index p = some env)
    (act : Active p types s g g.log t a.toActivation)
    (edge : Verify.ghost env a.ctx (.dropMem k j) = some y) :
    Many p s g bm t a a.ctx a.frameWorld → Values p s g bm a.inst a.ctx t.regs t.curView t.effView →
    Update p types s g bm t a y := by
  obtain ⟨⟨c,x⟩,take,rest⟩ := option_bind_some edge
  cases c <;> try cases rest
  obtain ⟨_,test,bind⟩ := option_bind_some rest
  obtain ⟨eq,copy⟩ := (Bool.and_eq_true _ _).mp (passed test)
  cases of_decide_eq_true eq
  have closed := act.capsClosed _ _ (Ctx.take_inv take).1
  refine replace_cap act take bind True.intro True.intro closed True.intro ?_
  intro w vis
  cases vis with
  | other _ sat => cases sat
  | memOwn _ lin =>
    rw [← (index_sound idx).prog] at lin
    rw [copy] at lin; cases lin
  | @memCopy _ _ _ _ _ r _ _ _ sp _ rd =>
    cases Option.some.inj ((full_world).symm.trans rd)
    exact ⟨_,.other (uninit_world sp.1) ⟨_,_,sp⟩ True.intro True.intro,
      safe_range (fun _ => .forget),WorldPerm.slotRange_fpu_share_one_to_uninit _ _ _⟩

private theorem drop_tag {k j} (act : Active p types s g g.log t a.toActivation)
    (edge : Verify.ghost env a.ctx (.dropTag k j) = some y) :
    Many p s g bm t a a.ctx a.frameWorld → Values p s g bm a.inst a.ctx t.regs t.curView t.effView →
    Update p types s g bm t a y := by
  obtain ⟨⟨c,x⟩,take,rest⟩ := option_bind_some edge
  cases c <;> try cases rest
  obtain ⟨_,test,bind⟩ := option_bind_some rest
  cases of_decide_eq_true (passed test)
  have cl := act.capsClosed _ _ (Ctx.take_inv take).1
  refine replace_cap act take bind True.intro True.intro cl True.intro ?_
  intro w vis
  cases vis with
  | other _ _ _ no => cases no
  | tag den sat =>
    obtain ⟨r,cl,b,br,blk,alive,low,high,get,al,arm,nunit,disc,_⟩ := sat
    rw [denoteFlatCap,br,Option.bind_eq_bind,Option.bind_some] at den
    obtain ⟨u,test,eq⟩ := option_bind_some den
    cases u
    split at eq
    · rename_i zero
      cases eq
      refine ⟨.empty,.other ?_ ⟨r,cl,b,br,blk,alive,low,high,get,al,arm,nunit,disc,.inl rfl⟩
        True.intro True.intro,fun _ => .same,PCM.fpu_refl _⟩
      rw [denoteFlatCap,br,Option.bind_eq_bind,Option.bind_some,test,
        Option.bind_eq_bind,Option.bind_some,ite_eq_left zero]; rfl
    rename_i ne
    cases eq
    refine ⟨_,.other ?_ ⟨r,cl,b,br,blk,alive,low,high,get,al,arm,nunit,disc,.inl rfl⟩
      True.intro True.intro,safe_range (fun _ => .forget),
      WorldPerm.slotRange_fpu_share_one_to_uninit _ _ _⟩
    rw [denoteFlatCap,br,Option.bind_eq_bind,Option.bind_some,test,
      Option.bind_eq_bind,Option.bind_some,ite_eq_right ne]; rfl

private theorem pad_uninit {k j} (act : Active p types s g g.log t a.toActivation)
    (edge : Verify.ghost env a.ctx (.padUninit k j) = some y) :
    Many p s g bm t a a.ctx a.frameWorld → Values p s g bm a.inst a.ctx t.regs t.curView t.effView →
    Update p types s g bm t a y := by
  obtain ⟨⟨c,x⟩,take,rest⟩ := option_bind_some edge
  cases c <;> try cases rest
  obtain ⟨_,test,bind⟩ := option_bind_some rest
  have cl := act.capsClosed _ _ (Ctx.take_inv take).1
  refine replace_cap act take bind True.intro True.intro ?_ True.intro ?_
  · exact (Bool.and_eq_true _ _).mpr ⟨(Bool.and_eq_true _ _).mpr
      ⟨rfl,((Bool.and_eq_true _ _).mp cl).1⟩,rfl⟩
  intro w vis
  cases vis with
  | other den sat =>
    obtain ⟨r,br,live⟩ := sat
    rcases (Bool.or_eq_true _ _).mp (passed test) with eq | eq <;> cases of_decide_eq_true eq
    · cases Option.some.inj ((pad_world br (m := full) (v := .share .one) rfl).symm.trans den)
      exact ⟨_,.other (uninit_world br) ⟨_,_,byte_span br live⟩ True.intro True.intro,
        safe_range (fun _ => .forget),WorldPerm.slotRange_fpu_share_one_to_uninit _ _ _⟩
    cases Option.some.inj ((pad_world br (m := .uninit) rfl).symm.trans den)
    exact ⟨_,.other (uninit_world br) ⟨_,_,byte_span br live⟩ True.intro True.intro,
      fun _ => .same,PCM.fpu_refl _⟩

private theorem uninit_pad {k j m} (act : Active p types s g g.log t a.toActivation)
    (edge : Verify.ghost env a.ctx (.uninitPad k j m) = some y) :
    Many p s g bm t a a.ctx a.frameWorld → Values p s g bm a.inst a.ctx t.regs t.curView t.effView →
    Update p types s g bm t a y := by
  obtain ⟨⟨c,x⟩,take,rest⟩ := option_bind_some edge
  cases c <;> try cases rest
  rename_i mode
  cases mode <;> try cases rest
  obtain ⟨_,test,bind⟩ := option_bind_some rest
  obtain ⟨ty,choice⟩ := (Bool.and_eq_true _ _).mp (passed test)
  cases of_decide_eq_true ty
  have cl := act.capsClosed _ _ (Ctx.take_inv take).1
  have cell := ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp cl).1).2
  refine replace_cap act take bind True.intro True.intro ?_ True.intro ?_
  · rcases (Bool.or_eq_true _ _).mp choice with eq | eq <;> cases of_decide_eq_true eq <;>
      exact (Bool.and_eq_true _ _).mpr ⟨cell,rfl⟩
  intro w vis
  cases vis with
  | other den sat =>
    obtain ⟨r,_,span⟩ := sat
    cases Option.some.inj ((uninit_world span.1).symm.trans den)
    rcases (Bool.or_eq_true _ _).mp choice with eq | eq <;> cases of_decide_eq_true eq
    · exact ⟨_,.other (pad_world span.1 rfl) ⟨_,span.1,span.2.2.1⟩ True.intro True.intro,
        safe_range (fun _ => .init),WorldPerm.slotRange_fpu_uninit_to_share_one _ _ _⟩
    exact ⟨_,.other (pad_world span.1 rfl) ⟨_,span.1,span.2.2.1⟩ True.intro True.intro,
      fun _ => .same,PCM.fpu_refl _⟩



section Names
variable {Γ : NomScope} {r : Nat} {cur : View} {m : SortedMap Nat Nat}

private theorem brand_res {cap tid frame cur}
    (fresh : Γ.freshNom .brand r = true) (cl : CapTy.closedIn Γ cap = true)
    (vis : TagCapLive p s g bm tid frame cur i cap w) :
    TagCapLive p s g bm tid frame cur (i.setNom .brand r n) cap w := by
  cases vis with
  | tag den sat lk br bytes pl =>
    exact .tag ((brand_den fresh cl).trans den) sat lk br bytes pl
  | other den sat lk ok =>
    refine .other ?_ ?_ (brand_link lk) ok
    · exact (brand_den fresh cl).trans den
    cases cap <;> exact sat
  | memCopy sp cp rd elems =>
    refine .memCopy sp cp ?_ elems
    cases ‹ReadPerm› with
    | imm => exact rd
    | share =>
      dsimp only [ByteRange.readWorld,Inst.readMode]
      rw [(InstStable.set_fresh i n fresh).symm.evalShare ((Bool.and_eq_true _ _).mp cl).2]
      exact rd
  | memOwn sp lin elems op => exact .memOwn sp lin elems op
  | reclaimCopy den id get mode sp copy elems seen disj =>
    exact .reclaimCopy ((brand_den fresh cl).trans den) id get mode sp copy elems seen disj
  | reclaimOwn den id get mode sp lin elems seen inner =>
    exact .reclaimOwn den id get mode sp lin elems seen inner
  | pack ref sat lin caps own val => exact .pack ref sat lin caps own val

private theorem brand_list {xs : CapPorts} {tid frame cur}
    (fresh : Γ.freshNom .brand r = true) (cl : ∀ k c, (k,c) ∈ xs → c.closedIn Γ = true)
    (vis : TagCapListLive p s g bm tid frame cur i (xs.map Prod.snd) w) :
    TagCapListLive p s g bm tid frame cur (i.setNom .brand r n) (xs.map Prod.snd) w := by
  induction xs generalizing w with
  | nil => cases vis; exact .nil
  | cons h xs ih =>
    cases vis with
    | cons hd tl op =>
      exact .cons (brand_res (s := s) (g := g) fresh (cl h.1 h.2 (.head _)) hd)
        (ih (fun _ _ m => cl _ _ (.tail _ m)) tl) op

private theorem extend_one {cap tid frame} (e : Extends Γ i m) (cl : CapTy.closedIn Γ cap = true)
    (vis : TagCapLive p s g bm tid frame cur i cap w) :
    TagCapLive p s g bm tid frame cur (adopt i m) cap w := by
  cases vis with
  | tag den sat lk br bytes pl =>
    exact .tag (e.den cl den) sat lk br bytes pl
  | other den sat lk ok =>
    exact .other (e.den cl den) (e.flat (s := s) cl den sat) (e.link (s := s) (g := g) cl lk) ok
  | memCopy sp cp rd elems =>
    obtain ⟨both,sh⟩ := (Bool.and_eq_true _ _).mp cl
    refine .memCopy (e.span ((Bool.and_eq_true _ _).mp both).1 sp) cp ?_ elems
    cases ‹ReadPerm› with
    | imm => exact rd
    | share =>
      dsimp only [ByteRange.readWorld,Inst.readMode]
      rw [e.share sh]
      exact rd
  | memOwn sp lin elems op =>
    exact .memOwn (e.span ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp cl).1).1 sp) lin elems op
  | reclaimCopy den id get mode sp copy elems seen disj =>
    have cl' := cl
    simp only [CapTy.closedIn,Bool.and_eq_true] at cl'
    exact .reclaimCopy (e.den cl den) (e.pool cl'.1.1.1 id) get mode
      (e.span cl'.1.1.2 sp) copy elems seen disj
  | reclaimOwn den id get mode sp lin elems seen inner =>
    have cl' := cl
    simp only [CapTy.closedIn,Bool.and_eq_true] at cl'
    exact .reclaimOwn (e.den cl den) (e.pool cl'.1.1.1 id) get mode
      (e.span cl'.1.1.2 sp) lin elems seen inner
  | pack ref sat lin caps own val =>
    exact .pack (e.ref ((Bool.and_eq_true _ _).mp cl).2 ref) sat lin caps own val

private theorem extend_many {xs : CapPorts} {tid frame} (e : Extends Γ i m)
    (cl : ∀ k c, (k,c) ∈ xs → c.closedIn Γ = true)
    (vis : TagCapListLive p s g bm tid frame cur i (xs.map Prod.snd) w) :
    TagCapListLive p s g bm tid frame cur (adopt i m) (xs.map Prod.snd) w := by
  induction xs generalizing w with
  | nil => cases vis; exact .nil
  | cons h xs ih =>
    cases vis with
    | cons hd tl op =>
      exact .cons (extend_one e (cl h.1 h.2 (.head _)) hd)
        (ih (fun _ _ m => cl _ _ (.tail _ m)) tl) op


private theorem extend_values {s₁ : ConcState} {g₁ : ConcGhost} (e : Extends a.ctx.names a.inst m)
    (act : Active p types s g g.log t a.toActivation)
    (vals : Values p s₁ g₁ bm a.inst a.ctx t.regs t.curView t.effView) :
    Values p s₁ g₁ bm (adopt a.inst m) a.ctx t.regs t.curView t.effView := by
  intro j v z val get
  have cl := act.valsClosed _ _ val
  have h := vals _ _ _ val get
  obtain ⟨_,hit,_,vis⟩ := act.regsSat _ _ val
  cases Option.some.inj (hit.symm.trans get)
  cases v with
  | ptr _ owner _ _ =>
    cases owner <;> cases z <;> try exact True.intro
    obtain ⟨⟨ct,cp⟩,_⟩ := (by simpa only [ValTy.closedIn,Bool.and_eq_true] using cl : _ ∧ _)
    obtain ⟨_,_,_,key,_,_,res,_⟩ := vis
    intro pid lo hi u key' live left right res'
    cases Option.some.inj ((e.pool cp key).symm.trans key')
    cases Option.some.inj ((e.elem ct res).symm.trans res')
    exact h _ _ _ _ key live left right res
  | closure =>
    cases z <;> try exact True.intro
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,id,_⟩ := vis
    intro pid key
    cases Option.some.inj ((e.pool ((Bool.and_eq_true _ _).mp cl).1 id).symm.trans key)
    intro live
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,spec,res,fac,tags⟩ := h _ id live
    exact ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,spec,e.elem (closure_pools spec.argsMap cl) res,fac,tags⟩
  | packTag _ _ _ o | packSlot _ _ _ _ _ o =>
    cases o <;> cases z <;> first | exact h | exact True.intro | skip
    all_goals
      obtain ⟨_,_,_,_,id,_⟩ := vis
      intro pid j en key
      cases Option.some.inj ((e.pool ((Bool.and_eq_true _ _).mp cl).2 id).symm.trans key)
      exact h _ j en id
  | _ => exact True.intro

private theorem new_brand {k} (act : Active p types s g g.log t a.toActivation)
    (factor : ∃ rest, PCM.op a.frameWorld rest = some g.globalWorld)
    (edge : Verify.ghost env a.ctx (.brandNew r k) = some y)
    (tags : Many p s g bm t a a.ctx a.frameWorld)
    (vals : Values p s g bm a.inst a.ctx t.regs t.curView t.effView) :
    Update p types s g bm t a y := by
  obtain ⟨_,test,bind⟩ := option_bind_some edge
  have fresh := passed test
  obtain ⟨freshId,free⟩ := fresh_brand g.globalWorld
  have allowed : ∀ f : Perm × Perm, PCM.op f.1 f.2 = some (g.globalWorld.lookup (.brand freshId)) →
      ∃ d, PCM.op (Perm.share .one) f.1 = some d := by
    rintro ⟨v,u⟩ op
    rw [free] at op
    change PCM.op v u = some Perm.empty at op
    cases v with
    | empty => exact ⟨_,rfl⟩
    | uninit => rw [Perm.exclusive_uninit _ _ op] at op; cases op
    | imm => cases perm_op_imm_left op
    | share => obtain ⟨_,bad⟩ := perm_op_share_left op; cases bad
    | atomic => obtain ⟨_,bad⟩ := perm_op_atomic_left op; cases bad
  obtain ⟨w,op,safe,fits⟩ := mint .brand allowed factor
  let i := a.inst.setNom .brand r freshId
  let x := {a.ctx with names := a.ctx.names.addNom .brand r}
  have wx : CtxWf x := ⟨act.context.floor,act.context.count,act.context.top,act.context.closed⟩
  have ed := EditOk.bind wx bind True.intro
  have token : TagCapLive p s g bm
      t.tid t.frameId t.curView i (.brand r) (.brandPerm freshId) := by
    refine .other ?_ True.intro True.intro True.intro
    rw [denoteFlatCap,Inst.evalNom_set_same]; rfl
  have prod := brand_list (s := s) (g := g) (n := freshId) fresh
    (fun _ _ m => act.capsClosed _ _ (Ctx.mem_liveCaps.mp m)) tags
  refine ⟨i,w,?_,?_,?_⟩
  case refine_2 =>
    rw [Ctx.bindC_liveCaps bind wx.floor,List.map_cons]
    exact .cons token prod op
  case refine_3 =>
    intro j v z val get
    unfold Ctx.val at val
    rw [ed.vs] at val
    have old := vals _ _ _ val get
    cases v with
    | ptr _ owner _ _ => cases owner <;> cases z <;> exact old
    | packTag _ _ _ o | packSlot _ _ _ _ _ o => cases o <;> cases z <;> exact old
    | _ => cases z <;> exact old
  refine ⟨⟨fun _ _ h => by rw [Ctx.val,ed.vs]; exact h,
    by rw [ed.names]; exact ScopeIncl.add ..,(InstStable.set_fresh _ freshId fresh).keeps⟩,ed.joins,ed.loop,fun _ _ _ _ h => ⟨ed.old _ _ h _root_.id, rfl⟩,safe,fits,?_⟩
  intro l le cur ty
  refine ⟨cur.func,ty,ed.wf wx,?_,?_,⟨?_,act.realizes.2⟩,?_,?_,?_,ed.stack (i := i) cur.stack⟩
  · intro j v val
    unfold Ctx.val at val
    rw [ed.vs] at val
    rw [ed.names]
    have cl := act.valsClosed _ _ val
    cases v <;> exact cl
  · intro j c cap
    rw [ed.names]
    rcases from_bind wx bind cap with rfl | old
    · exact NomScope.memNom_add_same _ _ _
    exact brand_closed (act.capsClosed _ _ old)
  · intro sort v mem
    by_cases same : sort = .brand ∧ v = r
    · obtain ⟨rfl,rfl⟩ := same
      exact ⟨_,Inst.evalNom_set_same ..⟩
    obtain ⟨z,get⟩ := act.realizes.1 _ _ mem
    refine ⟨z,(Inst.evalNom_set_other _ _ ?_).trans get⟩
    by_cases h : sort = .brand
    · exact .inr (fun hv => same ⟨h,hv⟩)
    exact .inl h
  · intro j v val
    unfold Ctx.val at val
    rw [ed.vs] at val
    obtain ⟨z,get,sat,vis⟩ := cur.regsSat _ _ val
    exact ⟨z,get,brand_val (s := s) (g := g) sat vis⟩
  · rw [Ctx.bindC_liveCaps bind wx.floor,List.map_cons]
    exact .cons (token.toCapVis.mono_log le (fun _ e => e.mono_log le))
      (prod.toCapListVis.mono_log le (fun _ e => e.mono_log le)) op
  · intro j c cap
    rcases from_bind wx bind cap with rfl | old
    · exact True.intro
    exact brand_link (s := s) (g := g) (act.linked _ _ old)

end Names


section Pod
open Placement
variable {heap : RawHeap} {loc off n : Nat} {u : ElemTy Nat} {ps : List Nat}
  {cover : Loc → Nat → Prop} {tid frame : Nat} {v : View} {ex : Bool}

private def Marked (heap : RawHeap) (bm : ByteMap) (cover : Loc → Nat → Prop) (loc lo hi : Nat) :=
  ∀ k, lo ≤ k → k < hi → cover loc k ∧
    (∃ b x, heap.getBlock loc = some b ∧ b.alive = true ∧
      b.bytes.length = b.size ∧ b.bytes[k]? = some (some x)) ∧
    ∀ d, cell heap loc k = some d → bm.find? (loc,k) = some (.raw d)

private theorem mark (bytes : ∀ k, off ≤ k → k < off+n → cover loc k)
    (pl : PlainAt (Book bm []) heap loc off n) : Marked heap bm cover loc off (off+n) := by
  obtain ⟨xs,read,labels⟩ := pl
  intro k low high
  refine ⟨bytes k low high,initialized_read read k low high,?_⟩
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le low
  intro d eq
  rw [Placement.Provenance.readCell read j (Nat.lt_of_add_lt_add_left high)] at eq
  exact labels j _ (by rw [List.getElem?_map,eq]; rfl)

private theorem plain (pos : 0 < n) (init : Marked heap bm cover loc off (off+n)) :
    PlainAt (Book bm []) heap loc off n := by
  obtain ⟨xs,read⟩ := read_initialized pos (fun k a b => (init k a b).2.1)
  refine ⟨_,read,?_⟩
  intro j d hit
  rw [List.getElem?_map] at hit
  obtain ⟨x,get,rfl⟩ := unmap hit
  have lt := (List.getElem?_eq_some_iff.mp get).1
  rw [Provenance.readSize read] at lt
  exact (init _ (Nat.le_add_right ..) (Nat.add_lt_add_left lt off)).2.2 x
    ((Placement.Provenance.readCell read j lt).trans get)

private theorem plain_initialized {P : Type} {ty : ElemTy P} {resolve : P → Option Nat}
    (idx : index p = some env) (sc : schemaOK env = true)
    (pl : Plain p.schema ty) (res : resolveElem resolve ty = some u)
    (sz : u.byteSize? p.wordWidth p.schema = some n)
    (vis : TagElemLive p s g bm tid frame v ex cover loc off u w) :
    Marked s.heap.raw bm cover loc off (off+n) := by
  induction pl generalizing off u n w with
  | bits =>
    cases res; cases sz
    cases vis with | bits bytes pl => exact mark bytes pl
  | @data _ k _ cl arm look disc arms pads _ ih =>
    obtain ⟨qs,_,eq⟩ := option_bind_some res
    cases eq
    rw [ElemTy.byteSize?,look] at sz
    cases sz
    cases vis with
    | data found _ _ _ j get _ fields =>
      cases Option.some.inj (look.symm.trans found)
      rw [disc] at j
      cases j
      rw [arms] at get
      cases get
      have valid := Static.layout_of_get idx sc ((index_layouts idx k).trans look)
      have ag : listGet cl.arms 0 = some arm := by rw [arms]; rfl
      obtain ⟨fs,len,atF,part⟩ := geometry_sound (layout_arm valid ag).1
      rw [disc,pads] at part
      change Partition cl.byteSize 0 (fs ++ []) at part
      rw [List.append_nil] at part
      obtain ⟨ordered,perm,til⟩ := part
      intro j low high
      have lt : j-off < cl.byteSize := Nat.lt_of_add_lt_add_left
        (show off+(j-off) < off+cl.byteSize by rw [Nat.add_sub_of_le low]; exact high)
      obtain ⟨x,m,lo,hi⟩ := covers_byte til (Nat.zero_le _) lt
      obtain ⟨i,getX⟩ := List.getElem?_of_mem (perm_at perm.symm m)
      obtain ⟨ltX,_⟩ := List.getElem?_eq_some_iff.mp getX
      have bound : i < arm.fields.length := by rw [← len]; exact ltX
      have getF := List.getElem?_eq_getElem bound
      obtain ⟨_,hit,fa⟩ := atF i _ getF
      cases Option.some.inj (getX.symm.trans hit)
      have mem := List.mem_of_getElem? getF
      obtain ⟨_,_,resolveF,elem,_⟩ := fields.mem mem
      have init := ih _ mem resolveF (field_size idx fa resolveF) elem
      apply init j
      · rw [← fa.offset]
        exact Nat.le_trans (Nat.add_le_add_left lo _) (Nat.le_of_eq (Nat.add_sub_of_le low))
      rw [← fa.offset,Nat.add_assoc]
      have h := Nat.add_lt_add_left hi off
      rw [Nat.add_sub_of_le low] at h
      exact h

private theorem intro_fields {fs : List FieldLayout}
    (ok : ∀ f ∈ fs, ∃ u, resolveElem (DeclPool.inst 0 ps) f.ty = some u ∧
      TagElemLive p s g bm tid frame v ex cover loc (off+f.off) u .empty) :
    TagFieldsWith p s g bm (EntryValProv p s g bm) tid frame v ex cover loc off ps fs .empty := by
  induction fs with
  | nil => exact .nil
  | cons f fs ih =>
    obtain ⟨_,res,elem⟩ := ok _ (.head _)
    exact .cons res elem (ih (fun _ m => ok _ (.tail _ m))) (PCM.op_unit_left _)

private theorem initialized_plain {P : Type} {ty : ElemTy P} {resolve : P → Option Nat}
    (idx : index p = some env) (sc : schemaOK env = true)
    (pl : Plain p.schema ty) (res : resolveElem resolve ty = some u)
    (valid : validElem env ty = true) (sz : u.byteSize? p.wordWidth p.schema = some n) (pos : 0 < n)
    (init : Marked s.heap.raw bm cover loc off (off+n)) :
    TagElemLive p s g bm tid frame v ex cover loc off u .empty := by
  induction pl generalizing off u n with
  | bits =>
    cases res; cases sz
    exact .bits (fun k a b => (init k a b).1) (plain pos init)
  | @data _ k _ cl arm look disc arms pads _ ih =>
    obtain ⟨qs,mapped,eq⟩ := option_bind_some res
    cases eq
    rw [ElemTy.byteSize?,look] at sz
    cases sz
    have get := (index_layouts idx k).trans look
    rw [validElem,get,Option.any_some] at valid
    have arity := (mapM_inv mapped).1.trans (Nat.beq_eq.mp valid)
    have ag : listGet cl.arms 0 = some arm := by rw [arms]; rfl
    refine .data look arity (fun k a b => (init k a b).1) (fun _ => plain pos init)
      (by rw [disc]; rfl) ag (by rw [disc]; exact fun h => False.elim (Nat.not_lt_zero _ h)) (intro_fields ?_)
    intro f m
    obtain ⟨fs,_,atF,ordered,perm,til⟩ :=
      geometry_sound (layout_arm (Static.layout_of_get idx sc get) ag).1
    obtain ⟨i,getF⟩ := List.getElem?_of_mem m
    obtain ⟨x,hit,fa⟩ := atF i _ getF
    obtain ⟨_,positive,bound⟩ := til.bounds.2 x
      (perm_at perm (List.mem_append_left _ (List.mem_of_getElem? hit)))
    obtain ⟨u',resolveF⟩ := field_resolve fa arity
    refine ⟨_,resolveF,ih f m resolveF fa.valid (field_size idx fa resolveF) positive ?_⟩
    intro j low high
    rw [← fa.offset,Nat.add_assoc] at high
    exact init j (Nat.le_trans (Nat.le_add_right _ _) low)
      (Nat.lt_of_lt_of_le high (Nat.add_le_add_left bound _))

theorem initialized_range {P : Type} {ty : ElemTy P} {resolve : P → Option Nat}
    {hi} (idx : index p = some env) (sc : schemaOK env = true)
    (pl : Plain p.schema ty) (res : resolveElem resolve ty = some u)
    (valid : validElem env ty = true) (sz : u.byteSize? p.wordWidth p.schema = some n) (pos : 0 < n)
    (low : off ≤ hi) (div : n ∣ hi-off) (init : Marked s.heap.raw bm cover loc off hi) :
    TagRangeLive p s g bm tid frame v ex cover ⟨loc,off,hi⟩ u .empty := by
  generalize eq : hi-off = fuel
  induction fuel using Nat.strongRecOn generalizing off with
  | ind fuel ih =>
    rcases Nat.eq_or_lt_of_le low with same | lt
    · subst hi; exact .nil
    have le : off+n ≤ hi := Nat.le_trans
      (Nat.add_le_add_left (Nat.le_of_dvd (Nat.sub_pos_of_lt lt) div) off) (Nat.le_of_eq (Nat.add_sub_of_le low))
    have dec : hi-(off+n) < fuel := by
      rw [← eq,Nat.sub_add_eq]; exact Nat.sub_lt (Nat.sub_pos_of_lt lt) pos
    refine .cons sz pos (initialized_plain idx sc pl res valid sz pos ?_)
      (ih _ dec le ?_ ?_ rfl) (PCM.op_unit_left _)
    · exact fun k a b => init k a (Nat.lt_of_lt_of_le b le)
    · rw [Nat.sub_add_eq]; exact Nat.dvd_sub div (Nat.dvd_refl _)
    exact fun k a b => init k (Nat.le_trans (Nat.le_add_right _ _) a) b

theorem range_initialized {P : Type} {ty : ElemTy P} {resolve : P → Option Nat}
    {hi} (idx : index p = some env) (sc : schemaOK env = true)
    (pl : Plain p.schema ty) (res : resolveElem resolve ty = some u)
    (vis : TagRangeLive p s g bm tid frame v ex cover ⟨loc,off,hi⟩ u w) :
    Marked s.heap.raw bm cover loc off hi := by
  intro k low high
  generalize eq : k-off = fuel
  induction fuel using Nat.strongRecOn generalizing off w with
  | ind fuel ih =>
    cases vis with
    | nil => exact False.elim (Nat.not_lt_of_ge low high)
    | @cons _ _ _ _ _ _ n _ _ _ bytes pos elem rest _ =>
      rcases Nat.lt_or_ge k (off+n) with lt | ge
      · exact plain_initialized idx sc pl res bytes elem k low lt
      have dec : k-(off+n) < fuel := by
        rw [← eq,Nat.sub_add_eq]
        exact Nat.sub_lt (Nat.sub_pos_of_lt (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right pos) ge)) pos
      exact ih _ dec rest ge rfl

private theorem byte_range {P : Type} {ty : ElemTy P} {resolve : P → Option Nat}
    {r : ByteRange} (idx : index p = some env) (sc : schemaOK env = true)
    (pl : Plain p.schema ty) (res : resolveElem resolve ty = some u) (le : r.lo ≤ r.hi)
    (vis : TagRangeLive p s g bm tid frame v ex cover r u w) :
    TagRangeLive p s g bm tid frame v false cover r (.bits (.int .u8) true) .empty := by
  exact initialized_range (ty := byte) (resolve := fun _ => some 0) (n := 1) idx sc .bits rfl
    (by change env.wordWidth.admitsInt .u8 = true; cases env.wordWidth <;> decide) rfl (Nat.zero_lt_succ _) le (Nat.one_dvd _) (range_initialized idx sc pl res vis)

end Pod


section Cast
variable {src : E} {u : ElemTy Nat}

private theorem pool_uncast {d r} (idx : index p = some env) (sc : schemaOK env = true)
    (act : Active p types s g g.log t a.toActivation)
    (edge : Verify.ghost env a.ctx (.uncastMem d r none) = some y)
    (tags : Many p s g bm t a a.ctx a.frameWorld)
    (vals : Values p s g bm a.inst a.ctx t.regs t.curView t.effView) :
    ∃ rs ds, (∀ ft, Conc.ghost p.wordWidth ft s {t with expr := next} (.uncastMem d r none) =
      some (s,resume t next rs ds,.ghost)) ∧ Local p types s g t a y rs ds ∧
      Many p s g bm t a y a.frameWorld ∧ Values p s g bm a.inst y rs t.curView (fun j => t.curView.join (ds.get j)) := by
  obtain ⟨rs,ds,move,ok⟩ := SoundnessPureGhost.pool_uncast (next := next) idx sc act edge
  obtain ⟨v,val,h⟩ := option_bind_some edge
  cases v <;> try cases h
  rename_i ty owner l hi
  cases owner <;> try cases h
  obtain ⟨_,test,bind⟩ := option_bind_some h
  have pod : ty.isPod p.schema = true := by rw [← (index_sound idx).prog]; exact passed test
  obtain ⟨z,get,sat,vis⟩ := act.regsSat _ _ val
  obtain ⟨ft,_,_⟩ := act.agreement
  have op := move ft
  rw [Conc.ghost,cast_move get] at op
  have regs := congrArg (fun q => q.2.1.regs) (Option.some.inj op)
  obtain ⟨_,_,out⟩ := option_bind_some bind
  cases out
  refine ⟨rs,ds,move,ok,tags,?_⟩
  change t.regs.insert d z = rs at regs
  rw [← regs]
  have deps (j) : (t.deps.set d (t.deps.get r) (t.deps.get_le r)).get j = ds.get j :=
    congrArg (fun q => q.2.1.deps.get j) (Option.some.inj op)
  refine values_bind bind vals (fun j ne => congrArg (View.join t.curView)
    ((deps j).symm.trans (dep_ne _ ne _ _))) ?_
  rw [← deps,RegDep.get_set]
  cases z <;> try exact True.intro
  obtain ⟨_,_,_,_,block,_,_,_,_⟩ := sat
  obtain ⟨_,_,_,_,_,_,res,_⟩ := vis
  intro pid lo hi u key live left right eq
  cases eq
  obtain ⟨same,_,inner,_,rv,der,range⟩ := vals _ _ _ val get _ _ _ _ key live left right res
  refine ⟨same,.empty,?_,WorldVisible.empty _ _,rv,?_,
    byte_range idx sc (plain_of_pod (p := p) pod).1 res range.ordered range⟩
  case refine_2 =>
    intro ne pe hit on mode lt
    obtain ⟨sl,mem,src⟩ := der ne pe hit on mode lt
    exact ⟨sl,mem,.trans src (uncast_derived pod res block range.ordered)⟩
  rcases inner with ⟨st,_⟩ | ⟨pe,hit,on,fr⟩
  · exact .inl ⟨st,rfl⟩
  refine .inr ⟨_,hit,on,?_⟩
  cases mode : pe.mode <;> rw [mode] at fr
  obtain ⟨_,_,_,_,_,dom,hit,up,ro,prod,_⟩ := fr
  exact ⟨_,_,_,_,_,dom,hit,up,ro,prod,PCM.op_unit_left _⟩

private theorem cast_resource (idx : index p = some env) (sc : schemaOK env = true)
    (valid : validElem env ty = true) (res : resolveElem a.inst.poolId ty = some u)
    (atTy : CastAt p s.heap.raw a.inst ty c l h)
    (pods : ∀ q, perm = .read q → src.isPod p.schema = true ∧ ty.isPod p.schema = true)
    (cap : One p s g bm t a (.mem src c l h perm) w) :
    One p s g bm t a (.mem ty c l h perm) w ∧
      ∃ r, Span p s.heap.raw a.inst ty c l h r u := by
  cases cap with
  | other den sat _ _ =>
    cases perm with
    | read => cases sat
    | uninit =>
      obtain ⟨r,_,old⟩ := sat
      have sp := cast_span res atTy old
      refine ⟨.other ?_ ⟨_,_,sp⟩ True.intro True.intro,_,sp⟩
      cases src <;> cases ty <;> exact den
  | memCopy old _ rd vis =>
    have sp := cast_span res atTy old
    obtain ⟨sPod,tPod⟩ := pods _ rfl
    obtain ⟨pl,copy⟩ := plain_of_pod (p := p) tPod
    obtain ⟨_,n,_,_,size,pos,div⟩ := sp.2.2.2
    exact ⟨.memCopy sp copy rd (initialized_range idx sc pl res valid size pos vis.ordered
      (Nat.dvd_of_mod_eq_zero div) (range_initialized idx sc (plain_of_pod (p := p) sPod).1 old.2.1 vis)),_,sp⟩
  | memOwn _ lin _ _ =>
    rw [(plain_of_pod (p := p) (pods _ rfl).1).2] at lin
    cases lin

private theorem cast_bind {d ptr k j b}
    (idx : index p = some env) (sc : schemaOK env = true)
    (act : Active p types s g g.log t a.toActivation)
    (val : a.ctx.val ptr = some (.ptr src (.cell c) l h))
    (take : a.ctx.take k = some (.mem src c l h perm,x))
    (valid : validElem env ty = true) (closed : ty.closedIn x.names = true)
    (atTy : CastAt p s.heap.raw a.inst ty c l h)
    (pods : ∀ q, perm = .read q → src.isPod p.schema = true ∧ ty.isPod p.schema = true)
    (bv : x.bindV d (.ptr ty (.cell c) l h) = some b)
    (bc : b.bindC j (.mem ty c l h perm) = some y) :
    Many p s g bm t a a.ctx a.frameWorld → Values p s g bm a.inst a.ctx t.regs t.curView t.effView →
    ∃ z, t.regs.find? ptr = some z ∧ Update p types s g bm t a y
      (t.regs.insert d z) (t.deps.set d (t.deps.get ptr) (t.deps.get_le ptr)) := by
  intro tags vals
  obtain ⟨m,u,ext,res⟩ := fill_element a.inst a.ctx.names ty
  let a' := {a with inst := adopt a.inst m}
  have initial : Active p types s g g.log t a'.toActivation := ext.active act
  obtain ⟨z,get,sat,_⟩ := initial.regsSat _ _ val
  have ed := EditOk.take take True.intro
  have clv := act.valsClosed _ _ val
  have clc := act.capsClosed _ _ (Ctx.take_inv take).1
  have closed' := closed
  rw [ed.names] at closed'
  have cv : ValTy.closedIn x.names (.ptr ty (.cell c) l h) = true := by
    rw [ed.names]
    simp only [ValTy.closedIn,Bool.and_eq_true] at clv ⊢
    exact ⟨⟨closed',clv.1.2⟩,clv.2⟩
  have cc : CapTy.closedIn x.names (.mem ty c l h perm) = true := by
    rw [ed.names]
    simp only [CapTy.closedIn,Bool.and_eq_true] at clc ⊢
    exact ⟨⟨closed',clc.1.2⟩,clc.2⟩
  have wx := ed.wf act.context
  have wb := Ctx.bindV_wf wx bv cv
  have bind := EditOk.bind wb bc True.intro
  obtain ⟨_,_,out⟩ := option_bind_some bv
  cases out
  obtain ⟨_,_,hd,tl,op⟩ := extract_cap (a := a') (t := t) (s := s) (g := g) take
    (extend_many ext (fun _ _ h => act.capsClosed _ _ (Ctx.mem_liveCaps.mp h)) tags)
  obtain ⟨cast,_,sp⟩ := cast_resource (a := a') (s := s) (t := t) (g := g) idx sc valid res atTy pods hd
  have ptrsat := cast_pointer (s := s) (g := g) sp sat
  have prod := insert_cap (a := a') (t := t) (s := s) (g := g) wb bc cast tl op
  refine ⟨z,get,a'.inst,a.frameWorld,?_,prod,?_⟩
  case refine_2 =>
    have prev := extend_values ext act vals
    unfold Values Ctx.val at prev ⊢
    rw [bind.vs]
    refine values_bind bv (eff := t.effView) ?_
      (fun _ ne => congrArg (View.join t.curView) (dep_ne _ ne _ _)) ?_
    · unfold Values Ctx.val
      rw [ed.vs]
      exact prev
    cases z <;> exact True.intro
  refine ⟨ScopeStep.trans
    (y := x) (j := a.inst) (.same ed.vs ed.names) ((ScopeStep.bind bv).trans
      ⟨fun _ _ h => by rw [Ctx.val,bind.vs]; exact h,by rw [bind.names]; exact .refl _,
       by dsimp only; rw [ed.names]; exact ext.keeps⟩),bind.joins.trans ed.joins,bind.loop.trans ed.loop,
    fun _ _ _ _ h => ⟨from_take take (bind.old _ _ h id),rfl⟩,fun _ => .same,
    fun _ h => ⟨_,h⟩,?_⟩
  intro log le cur ty'
  have old : Active p types s g log t a'.toActivation := ext.active cur
  refine ⟨old.func,ty',bind.wf wb,?_,?_,old.realizes,?_,
    prod.toCapListVis.mono_log le (fun _ e => e.mono_log le),?_,bind.stack (ed.stack old.stack)⟩
  · rw [bind.names]
    unfold Ctx.val
    rw [bind.vs]
    intro r v val'
    by_cases eq : r = d
    · subst r
      cases Option.some.inj ((Ctx.bindV_val_same bv).symm.trans val')
      exact cv
    have prior := (Ctx.bindV_val_ne bv eq).symm.trans val'
    unfold Ctx.val at prior
    rw [ed.vs] at prior
    rw [ed.names]
    exact old.valsClosed _ _ prior
  · intro r u cap
    rw [bind.names]
    rcases from_bind wb bc cap with rfl | prior
    · exact cc
    have pre := old.capsClosed _ _ (from_take take prior)
    rw [← ed.names] at pre
    exact pre
  · unfold Ctx.val
    rw [bind.vs]
    intro r v val'
    by_cases eq : r = d
    · subst r
      cases Option.some.inj ((Ctx.bindV_val_same bv).symm.trans val')
      exact ⟨z,SortedMap.find?_insert_same ..,ptrsat.mono_log le,by cases z <;> trivial⟩
    have prior := (Ctx.bindV_val_ne bv eq).symm.trans val'
    unfold Ctx.val at prior
    rw [ed.vs] at prior
    obtain ⟨u,get',ok,vis⟩ := old.regsSat _ _ prior
    refine ⟨_,(SortedMap.find?_insert_ne _ _ eq).trans get',ok,?_⟩
    dsimp only [resume,ThreadState.effView]
    rw [dep_ne _ eq]
    exact vis
  intro r cap hc
  rcases from_bind wb bc hc with rfl | prior
  · trivial
  exact old.linked _ _ (from_take take prior)

private theorem cast_checked {d ptr k j proofs} (idx : index p = some env)
    (sc : schemaOK env = true) (act : Active p types s g g.log t a.toActivation)
    (target : proofs = none → ty = byte)
    (edge : Verify.castMem env a.ctx ty d ptr k j proofs = some y) :
    Many p s g bm t a a.ctx a.frameWorld → Values p s g bm a.inst a.ctx t.regs t.curView t.effView →
    ∃ z, t.regs.find? ptr = some z ∧ Update p types s g bm t a y
      (t.regs.insert d z) (t.deps.set d (t.deps.get ptr) (t.deps.get_le ptr)) := by
  obtain ⟨v,val,hv⟩ := option_bind_some edge
  cases v <;> try cases hv
  rename_i src owner lo hi
  cases owner <;> try cases hv
  rename_i c
  obtain ⟨⟨cap,x⟩,take,rest⟩ := option_bind_some hv
  cases cap <;> try cases rest
  rename_i _ _ lo hi perm
  obtain ⟨_,test,tail⟩ := option_bind_some rest
  obtain ⟨both,cl⟩ := (Bool.and_eq_true _ _).mp (passed test)
  obtain ⟨eq,valid⟩ := (Bool.and_eq_true _ _).mp both
  obtain ⟨rfl,rfl,rfl,rfl⟩ := of_decide_eq_true eq
  have pods : ∀ q, perm = .read q → src.isPod p.schema = true ∧ ty.isPod p.schema = true := by
    rintro q rfl
    obtain ⟨_,guard,_⟩ := option_bind_some tail
    rw [← (index_sound idx).prog]
    exact (Bool.and_eq_true _ _).mp (passed guard)
  have cut : CastAt p s.heap.raw a.inst ty c lo hi ∧
      ∃ b, x.bindV d (.ptr ty (.cell c) lo hi) = some b ∧
        b.bindC j (.mem ty c lo hi perm) = some y := by
    cases perm
    case' read => obtain ⟨_,_,tail⟩ := option_bind_some tail
    all_goals
      cases proofs with
      | none =>
        have same := target rfl
        subst ty
        exact ⟨fun _ br live => (byte_span (p := p) br live).2.2.2,option_bind_some tail⟩
      | some pair =>
        obtain ⟨ar,lr⟩ := pair
        obtain ⟨_,align,left⟩ := option_bind_some tail
        obtain ⟨_,size,right⟩ := option_bind_some left
        obtain ⟨_,guard,bind⟩ := option_bind_some right
        obtain ⟨both,len⟩ := (Bool.and_eq_true _ _).mp (passed guard)
        have av := of_decide_eq_true ((Bool.and_eq_true _ _).mp both).2
        have lv := of_decide_eq_true len
        unfold Ctx.val at av lv
        rw [(Ctx.take_inv take).2.2.1] at av lv
        exact ⟨cast_at act ((index_alignOfElem idx ty).symm.trans align)
          ((index_sizeOfElem idx ty).symm.trans size) av lv,option_bind_some bind⟩
  obtain ⟨atTy,_,bv,bc⟩ := cut
  exact cast_bind idx sc act val take valid cl atTy pods bv bc

end Cast


section Layout
variable {cs : List C} {ids : List Nat} {x₁ x₂ : WorldPerm}
private abbrev Bundle (p s g bm) (t : ThreadState) (a : ThreadGhost) :=
  TagCapListLive p s g bm t.tid t.frameId t.curView a.inst
private def everywhere (_ _ : Nat) := True

private theorem bundle_append (xs ys : List C) :
    Bundle p s g bm t a (xs ++ ys) w ↔
      ∃ u v, Bundle p s g bm t a xs u ∧ Bundle p s g bm t a ys v ∧ PCM.op u v = some w := by
  induction xs generalizing w with
  | nil =>
    constructor
    · exact fun h => ⟨_,_,.nil,h,PCM.op_unit_left _⟩
    rintro ⟨_,v,hd,tl,op⟩
    cases hd
    cases Option.some.inj ((PCM.op_unit_left v).symm.trans op)
    exact tl
  | cons c xs ih =>
    constructor
    · intro h
      cases h with
      | cons hd tl op =>
        obtain ⟨_,_,left,right,join⟩ := ih.mp tl
        obtain ⟨_,sub,whole⟩ := PCM.op_assoc_left join op
        exact ⟨_,_,.cons hd left sub,right,whole⟩
    rintro ⟨_,_,hd,tl,op⟩
    cases hd with
    | cons h rest pair =>
      obtain ⟨_,sub,whole⟩ := PCM.op_assoc_right pair op
      exact .cons h (ih.mpr ⟨_,_,rest,tl,sub⟩) whole

private theorem take_many (h : x.consume ids cs = some y)
    (vis : Many p s g bm t a x w) :
    ∃ u v, Bundle p s g bm t a cs u ∧ Many p s g bm t a y v ∧ PCM.op u v = some w := by
  obtain ⟨len,perm⟩ := Ctx.consume_liveCaps h
  have res := vis.of_perm (project_caps perm)
  rw [List.map_append,zip_right len] at res
  exact (bundle_append (p := p) (s := s) (g := g) (t := t) (a := a) cs _).mp res

private theorem put_many (wf : CtxWf x) (h : x.bindCs ids cs = some y)
    (new : Bundle p s g bm t a cs x₁) (rest : Many p s g bm t a x x₂)
    (op : PCM.op x₁ x₂ = some w) : Many p s g bm t a y w := by
  obtain ⟨len,perm⟩ := Ctx.bindCs_liveCaps h wf.floor
  apply TagCapListWith.of_perm _ (project_caps perm.symm)
  rw [List.map_append,zip_right len]
  exact (bundle_append (p := p) (s := s) (g := g) (t := t) (a := a) cs _).mpr ⟨_,_,new,rest,op⟩


private theorem range_exact {tid frame v ex cov r u}
    (vis : TagRangeLive p s g bm tid frame v ex cov r u w) :
    TagRangeLive p s g bm tid frame v true cov r u w := by
  apply TagRangeWith.rec
    (motive_1 := fun _ _ _ _ => True) (motive_2 := fun _ _ _ _ => True)
    (motive_3 := fun _ b r u w _ => TagRangeLive p s g bm tid frame v true b r u w)
    (motive_4 := fun _ _ _ _ _ _ _ => True)
    (motive_5 := fun _ b l o ps fs w _ =>
      TagFieldsWith p s g bm (EntryValProv p s g bm) tid frame v true b l o ps fs w)
    (motive_6 := fun _ b l o u w _ => TagElemLive p s g bm tid frame v true b l o u w)
    _ _ _ _ _ _ _ _ _
    .nil (fun sz pos _ _ op hd tl => .cons sz pos hd tl op)
    _ _ .nil (fun res _ _ op hd tl => .cons res hd tl op)
    (fun b pl => .bits b pl)
    (fun b get sat dom _ disc len enc rd tags glob own h caps _ =>
      .pack b get sat dom (fun _ _ => dom.eq) disc len enc rd tags glob own h caps)
    (fun cl len b pod d arm pl _ ih => .data cl len b pod d arm pl ih) vis
  all_goals intros; exact True.intro

private theorem singleton_vis {cov tid frame v ex loc off n u}
    (vis : TagRangeLive p s g bm tid frame v ex cov ⟨loc,off,off+n⟩ u w)
    (sz : u.byteSize? p.wordWidth p.schema = some n) (pos : 0 < n) :
    TagElemLive p s g bm tid frame v true cov loc off u w := by
  have tight := range_exact vis
  generalize eq : off+n = hi at tight
  cases tight with
  | nil => exact False.elim (Nat.ne_of_gt (Nat.lt_add_of_pos_right pos) eq)
  | cons bytes _ elem rest op =>
    cases Option.some.inj (sz.symm.trans bytes)
    rw [(vacant rest.toElemRangeVisible).2 eq] at op
    cases Option.some.inj ((PCM.op_unit_right _).symm.trans op)
    exact elem

variable {cl : ContainerLayout} {arm : ArmLayout} {k : TypeId} {ps : List PoolRef}
    {c : CellVar} {l h : PosExpr} {perm : MemPerm} {i : Inst} {qs : List Nat}
    {tag : Option Nat} {f : FieldLayout} {w : WorldPerm} {loc off n : Nat}

variable {m : Perm}

private def CellPayload (p : Prog) (s : ConcState) (g : ConcGhost) (bm : Placement.ByteMap)
    (t : ThreadState) (_a : ThreadGhost) (loc off : Nat) (u : ElemTy Nat)
    (inner : WorldPerm) : MemPerm → Prop
  | .uninit => inner = .empty
  | .read _ => TagElemLive p s g bm
      t.tid t.frameId t.curView true everywhere loc off u inner

private theorem cell_law {ty u m} (idx : index p = some env) (sc : schemaOK env = true)
    (span : Span p s.heap.raw a.inst ty c l h ⟨loc,off,off+n⟩ u)
    (size : u.byteSize? p.wordWidth p.schema = some n) (pos : 0 < n)
    (allowed : ∀ q, perm = .read q → q = .share .one ∨ ty.isCopy p.schema p.packs = true)
    (mode : a.inst.flatMode perm = some m) :
    One p s g bm t a (.mem ty c l h perm) w ↔
      ∃ inner, CellPayload p s g bm t a loc off u inner perm ∧
        PCM.op (WorldPerm.slotRange loc off (off+n) m) inner = some w := by
  let r : ByteRange := ⟨loc,off,off+n⟩
  have ne : ¬ (r.lo == r.hi) = true := fun eq =>
    Nat.ne_of_lt (Nat.lt_add_of_pos_right pos) (Nat.beq_eq.mp eq)
  have read {q} (eq : perm = .read q) : r.readWorld a.inst q = some (r.world m) := by
    subst perm
    rw [ByteRange.readWorld,ite_eq_right ne]
    exact congrArg (Option.map r.world) mode
  have den (eq : perm = .uninit) :
      denoteFlatCap p.wordWidth a.inst t.tid t.frameId (.mem ty c l h .uninit) = some (r.world m) := by
    subst perm
    have flat : r.flatWorld a.inst .uninit = some (r.world m) := by
      rw [ByteRange.flatWorld,ite_eq_right ne]
      exact congrArg (Option.map r.world) mode
    cases ty <;> change (a.inst.byteRange c l h >>= fun q => q.flatWorld a.inst .uninit) = _
    all_goals rw [span.1]; exact flat
  constructor
  · intro cap
    cases cap with
    | other hd sat _ _ =>
      cases perm with
      | read => cases sat
      | uninit =>
        cases Option.some.inj (hd.symm.trans (den rfl))
        exact ⟨.empty,rfl,PCM.op_unit_right _⟩
    | memCopy sp _ rd vis =>
      cases Option.some.inj (sp.1.symm.trans span.1)
      cases Option.some.inj (sp.2.1.symm.trans span.2.1)
      cases Option.some.inj (rd.symm.trans (read rfl))
      exact ⟨_,(singleton_vis vis size pos).mapCover (fun _ _ _ => trivial),PCM.op_unit_right _⟩
    | memOwn sp _ vis op =>
      cases Option.some.inj (sp.1.symm.trans span.1)
      cases Option.some.inj (sp.2.1.symm.trans span.2.1)
      cases mode
      exact ⟨_,(singleton_vis vis size pos).mapCover (fun _ _ _ => trivial),op⟩
  rintro ⟨inner,payload,op⟩
  cases perm with
  | uninit =>
    cases (show inner = .empty from payload)
    cases Option.some.inj (op.symm.trans (PCM.op_unit_right _))
    exact .other (den rfl) ⟨_,_,span⟩ True.intro True.intro
  | read q =>
    have vis : TagRangeLive p s g bm
        t.tid t.frameId t.curView true everywhere r u inner :=
      .cons size pos payload .nil (PCM.op_unit_right _)
    cases cp : ty.isCopy p.schema p.packs with
    | true =>
      have copy := (ElemTy.isCopy_resolveElem p.schema p.packs span.2.1).trans cp
      cases copy_empty (singleton_vis vis size pos).toElemVisible copy
      cases Option.some.inj (op.symm.trans (PCM.op_unit_right _))
      exact .memCopy span cp (read rfl) (vis.weaken_exact.rebindCover idx sc
        (fun _ low high _ => paid (read rfl) low high))
    | false =>
      rcases allowed q rfl with rfl | bad
      · cases mode; exact .memOwn span cp (vis.rebindCover idx sc
          (fun _ low high _ => paid (i := a.inst) full_world low high)) op
      rw [cp] at bad; cases bad

private theorem field_law (sc : schemaOK env = true) (o : LayoutOf p env cl arm k ps perm tag)
    (room : Room s.heap.raw a.inst cl c l h loc off) (ids : ps.mapM a.inst.poolId = some qs)
    (mode : a.inst.flatMode perm = some m) (mem : f ∈ arm.fields) :
    One p s g bm t a (fieldCap p ps c l perm f) w ↔
      ∃ u inner, resolveElem (DeclPool.inst 0 qs) f.ty = some u ∧
        CellPayload p s g bm t a loc (off+f.off) u inner perm ∧
        PCM.op (pieceWorld loc off m (fieldSpan p f)) inner = some w := by
  obtain ⟨u,res,span,size,pos⟩ := o.field room ids mem
  have allowed : ∀ q, perm = .read q → q = .share .one ∨
      (fieldType ps f).isCopy p.schema p.packs = true := by
    intro q eq
    rcases o.allowed _ eq with same | cp
    · exact .inl same
    right
    rw [fieldType,ElemTy.isCopy_mapPool]
    exact field_copy o.look o.get mem cp
  have law := cell_law (g := g) (t := t) (bm := bm) (w := w) (a := a) (s := s)
    o.index sc span size pos allowed mode
  have align : pieceWorld loc off m (fieldSpan p f) =
      WorldPerm.slotRange loc (off+f.off) (off+f.off+(fieldSpan p f).2) m := by
    rw [pieceWorld,← Nat.add_assoc]; rfl
  rw [align]
  constructor
  · intro cap
    obtain ⟨_,vis,op⟩ := law.mp cap
    exact ⟨_,_,res,vis,op⟩
  rintro ⟨_,_,hit,vis,op⟩
  cases Option.some.inj (res.symm.trans hit)
  exact law.mpr ⟨_,vis,op⟩

private def FieldPayload (p : Prog) (s : ConcState) (g : ConcGhost) (bm : Placement.ByteMap)
    (t : ThreadState) (loc off : Nat) (qs : List Nat) (fs : List FieldLayout)
    (inner : WorldPerm) : MemPerm → Prop
  | .uninit => inner = .empty
  | .read _ => TagFieldsWith p s g bm (EntryValProv p s g bm)
      t.tid t.frameId t.curView true everywhere loc off qs fs inner

private theorem fields_law {fs : List FieldLayout} {outer} (sc : schemaOK env = true)
    (o : LayoutOf p env cl arm k ps perm tag)
    (room : Room s.heap.raw a.inst cl c l h loc off) (ids : ps.mapM a.inst.poolId = some qs)
    (mode : a.inst.flatMode perm = some m) (sub : ∀ f ∈ fs, f ∈ arm.fields)
    (prod : worldProduct ((fs.map (fieldSpan p)).map (pieceWorld loc off m)) = some outer) :
    Bundle p s g bm t a (fs.map (fieldCap p ps c l perm)) w ↔
      ∃ inner, FieldPayload p s g bm t loc off qs fs inner perm ∧ PCM.op outer inner = some w := by
  induction fs generalizing outer w with
  | nil =>
    cases prod
    constructor
    · intro vis
      cases vis
      exact ⟨.empty,(by cases perm with | uninit => rfl | read => exact .nil),PCM.op_unit_left _⟩
    rintro ⟨inner,pay,op⟩
    have eq : inner = .empty := by
      cases perm with
      | uninit => exact pay
      | read => cases pay; rfl
    subst inner
    cases Option.some.inj (op.symm.trans (PCM.op_unit_left _))
    exact .nil
  | cons f fs ih =>
    rw [List.map_cons,List.map_cons,worldProduct] at prod
    obtain ⟨tail,rest,split⟩ := option_bind_some prod
    constructor
    · intro vis
      cases vis with
      | cons head more op =>
        obtain ⟨u,x,hit,elem,first⟩ := (field_law (s := s) (a := a) (g := g) (t := t) (bm := bm)
          sc o room ids mode (sub f (.head _))).mp head
        obtain ⟨y,children,last⟩ := (ih (fun _ m => sub _ (.tail _ m)) rest).mp more
        obtain ⟨z,join,whole⟩ := untangle first last op
        refine ⟨z,?_,whole _ split⟩
        cases perm with
        | uninit =>
          rw [show x = .empty from elem,show y = .empty from children] at join
          exact Option.some.inj (join.symm.trans (PCM.op_unit_left _))
        | read => exact .cons hit elem children join
    rintro ⟨inner,pay,op⟩
    have parts : ∃ u x y, resolveElem (DeclPool.inst 0 qs) f.ty = some u ∧
        CellPayload p s g bm t a loc (off+f.off) u x perm ∧
        FieldPayload p s g bm t loc off qs fs y perm ∧ PCM.op x y = some inner := by
      have resolution := o.field room ids (sub f (.head _))
      cases perm with
      | uninit =>
        obtain ⟨_,res,_⟩ := resolution
        cases (show inner = .empty from pay)
        exact ⟨_,_,_,res,rfl,rfl,PCM.op_unit_left _⟩
      | read =>
        cases pay with | cons hit elem children join => exact ⟨_,_,_,hit,elem,children,join⟩
    obtain ⟨_,_,_,hit,elem,children,join⟩ := parts
    obtain ⟨_,_,first,last,whole⟩ := regroup split join op
    exact .cons ((field_law (s := s) (a := a) (g := g) (t := t) (bm := bm)
      sc o room ids mode (sub f (.head _))).mpr ⟨_,_,hit,elem,first⟩)
      ((ih (fun _ m => sub _ (.tail _ m)) rest).mpr ⟨_,children,last⟩) whole

private theorem pads_law {pads : List Interval} {outer}
    (o : LayoutOf p env cl arm k ps perm tag)
    (room : Room s.heap.raw a.inst cl c l h loc off)
    (mode : a.inst.flatMode perm = some m) (sub : ∀ x ∈ pads, x ∈ arm.pads)
    (prod : worldProduct (pads.map (pieceWorld loc off m)) = some outer) :
    Bundle p s g bm t a (pads.map (padCap c l perm)) w ↔ w = outer := by
  induction pads generalizing w outer with
  | nil =>
    cases prod
    exact ⟨fun h => by cases h; rfl,fun e => by cases e; exact .nil⟩
  | cons x xs ih =>
    rw [List.map_cons,worldProduct] at prod
    obtain ⟨tail,rest,split⟩ := option_bind_some prod
    have bound := o.bounds (List.mem_append_right _ (List.mem_append_left _ (sub x (.head _))))
    obtain ⟨br,live⟩ := room.sub bound.2
    have den : denoteFlatCap p.wordWidth a.inst t.tid t.frameId (padCap c l perm x) =
        some (pieceWorld loc off m x) := pad_world br mode
    constructor
    · intro vis
      cases vis with
      | cons hd tl op =>
        cases hd with
        | other eq _ _ _ =>
          cases Option.some.inj (den.symm.trans eq)
          cases (ih (fun _ m => sub _ (.tail _ m)) rest).mp tl
          exact Option.some.inj (op.symm.trans split)
    intro eq
    subst w
    exact .cons (.other den ⟨_,br,live⟩ True.intro True.intro)
      ((ih (fun _ m => sub _ (.tail _ m)) rest).mpr rfl) split


private def Disc (ww : WordWidth) (heap : RawHeap) (bm : Placement.ByteMap) (cl : ContainerLayout)
    (loc off j : Nat) (perm : MemPerm) :=
  TagReads ww heap cl loc off j perm ∧ ∀ q, perm = .read q →
    let d := discRange ww cl.disc j
    0 < d.2 → Placement.PlainAt (Book bm []) heap loc (off+d.1) d.2

private theorem tag_law {outer}
    (o : LayoutOf p env cl arm k ps perm tag)
    (room : Room s.heap.raw a.inst cl c l h loc off) (mode : a.inst.flatMode perm = some m)
    (prod : worldProduct ((discPieces (discRange p.wordWidth cl.disc (tag.getD 0))).map (pieceWorld loc off m)) =
      some outer) :
    Bundle p s g bm t a (tag.toList.map (tagCap p.wordWidth cl k c l h perm)) w ↔
      w = outer ∧ Disc p.wordWidth s.heap.raw bm cl loc off (tag.getD 0) perm := by
  have law := SoundnessPureGhost.tag_law (s := s) (g := g) (log := g.log)
    (t := t) (a := a) (w := w) o room mode prod
  constructor
  · intro vis
    have pair := law.mp vis.toCapListVis
    refine ⟨pair.1,pair.2,?_⟩
    rintro q rfl
    cases tag with
    | none =>
      rw [show cl.disc = .unit from of_decide_eq_true o.disc.symm]
      exact fun h => False.elim (Nat.not_lt_zero _ h)
    | some j =>
      cases vis with
      | cons hd =>
        cases hd with
        | other _ _ _ bad => cases bad
        | tag _ _ _ br _ pl =>
          cases Option.some.inj (room.range.symm.trans br)
          exact pl
  rintro ⟨eq,read,pl⟩
  have vis := law.mpr ⟨eq,read⟩
  cases tag with
  | none => cases vis; exact .nil
  | some j =>
    cases vis with
    | cons hd tl op =>
      cases tl
      cases hd with
      | flat den sat lk =>
        refine .cons ?_ .nil op
        cases perm with
        | uninit => exact .other den sat lk trivial
        | read q =>
          refine .tag den sat lk room.range ?_ (pl q rfl)
          intro b low high
          dsimp only [tagCap] at den
          rw [denoteFlatCap,room.range,Option.bind_eq_bind,Option.bind_some] at den
          obtain ⟨_,_,tail⟩ := option_bind_some den
          split at tail
          · rename_i eq
            rw [Nat.beq_eq.mp eq] at high
            exact False.elim (Nat.not_lt_of_ge low high)
          obtain ⟨_,pay,out⟩ := option_bind_some tail
          cases out
          right
          rw [slotRange,WorldPerm.slotRange,SortedFinMap.lookup_range_in _ _ low high]
          cases q with
          | imm => cases pay; rfl
          | share => obtain ⟨_,_,rfl⟩ := unmap pay; rfl

private theorem pod_fields {inner}
    (sc : schemaOK env = true) (o : LayoutOf p env cl arm k ps perm tag)
    (fields : TagFieldsWith p s g bm (EntryValProv p s g bm) t.tid t.frameId t.curView
      true everywhere loc off qs arm.fields inner)
    (pod : (ElemTy.data k qs).isPod p.schema = true) :
    Placement.PlainAt (Book bm []) s.heap.raw loc off cl.byteSize := by
  have pl := (plain_of_pod (p := p) pod).1
  cases pl with
  | @data _ _ _ _ arm0 look disc arms pads child =>
    cases Option.some.inj (o.look.symm.trans look)
    have ag := o.get
    rw [arms] at ag
    generalize tag.getD 0 = j at ag
    cases j with
    | succ j => cases j <;> cases ag
    | zero =>
      cases Option.some.inj (show some arm0 = some arm from ag)
      apply plain (cover := everywhere) o.positive
      have idx := o.index
      have ag : listGet cl.arms 0 = some arm := by rw [arms]; rfl
      obtain ⟨fs,len,atF,part⟩ := geometry_sound (layout_arm o.valid ag).1
      rw [disc,pads] at part
      change Partition cl.byteSize 0 (fs ++ []) at part
      rw [List.append_nil] at part
      obtain ⟨ordered,perm,til⟩ := part
      intro j low high
      have lt : j-off < cl.byteSize := Nat.lt_of_add_lt_add_left
        (show off+(j-off) < off+cl.byteSize by rw [Nat.add_sub_of_le low]; exact high)
      obtain ⟨x,m,lo,hi⟩ := covers_byte til (Nat.zero_le _) lt
      obtain ⟨i,getX⟩ := List.getElem?_of_mem (perm_at perm.symm m)
      obtain ⟨ltX,_⟩ := List.getElem?_eq_some_iff.mp getX
      have bound : i < arm.fields.length := by rw [← len]; exact ltX
      have getF := List.getElem?_eq_getElem bound
      obtain ⟨_,hit,fa⟩ := atF i _ getF
      cases Option.some.inj (getX.symm.trans hit)
      have mem := List.mem_of_getElem? getF
      obtain ⟨_,_,resolveF,elem,_⟩ := fields.mem mem
      have init := plain_initialized idx sc (child _ mem) resolveF (field_size idx fa resolveF) elem
      apply init j
      · rw [← fa.offset]
        exact Nat.le_trans (Nat.add_le_add_left lo _) (Nat.le_of_eq (Nat.add_sub_of_le low))
      rw [← fa.offset,Nat.add_assoc]
      have h := Nat.add_lt_add_left hi off
      rw [Nat.add_sub_of_le low] at h
      exact h

private theorem payload_join {inner} (sc : schemaOK env = true) (o : LayoutOf p env cl arm k ps perm tag)
    (ids : ps.mapM a.inst.poolId = some qs)
    (disc : Disc p.wordWidth s.heap.raw bm cl loc off (tag.getD 0) perm)
    (pay : FieldPayload p s g bm t loc off qs arm.fields inner perm) :
    CellPayload p s g bm t a loc off (.data k qs) inner perm := by
  cases perm with
  | uninit => exact pay
  | read q =>
    refine .data o.look ((mapM_inv ids).1.trans o.arity) (fun _ _ _ => trivial)
      (pod_fields (t := t) sc o pay) ?_ o.get (disc.2 q rfl) pay
    have seen := disc.1
    rcases seen with bad | ⟨_,shape,armEq⟩ | read
    · contradiction
    · have geo := (layout_arm o.valid o.get).1
      rw [armEq] at geo ⊢
      exact niche_disc o.index geo shape (TagFieldsWith.toFieldsVisible pay)
    exact read

private theorem payload_split {inner} (o : LayoutOf p env cl arm k ps perm tag)
    (allowed : tag = none ∨ perm = .uninit)
    (pay : CellPayload p s g bm t a loc off (.data k qs) inner perm) :
    Disc p.wordWidth s.heap.raw bm cl loc off (tag.getD 0) perm ∧
    FieldPayload p s g bm t loc off qs arm.fields inner perm := by
  cases perm with
  | uninit => exact ⟨⟨.inl rfl,fun _ bad => nomatch bad⟩,pay⟩
  | read q =>
    cases allowed.resolve_right (fun h => nomatch h)
    have unit : cl.disc = .unit := of_decide_eq_true o.disc.symm
    cases pay with
    | data look _ _ _ read get pl fs =>
      cases Option.some.inj (o.look.symm.trans look)
      rw [unit] at read
      cases read
      cases Option.some.inj (o.get.symm.trans get)
      exact ⟨⟨.inr (.inr (by rw [unit]; rfl)),fun _ _ => pl⟩,fs⟩

theorem arm_law (sc : schemaOK env = true) (o : LayoutOf p env cl arm k ps perm tag)
    (room : Room s.heap.raw a.inst cl c l h loc off) (ids : ps.mapM a.inst.poolId = some qs)
    (mode : a.inst.flatMode perm = some m) :
    Bundle p s g bm t a (armCaps p cl arm k ps c l h perm tag) w ↔
      Disc p.wordWidth s.heap.raw bm cl loc off (tag.getD 0) perm ∧
      ∃ inner, FieldPayload p s g bm t loc off qs arm.fields inner perm ∧
        PCM.op (WorldPerm.slotRange loc off (off+cl.byteSize) m) inner = some w := by
  have prod := tile_world loc off m o.partition.1
  rw [List.map_append,List.map_append,Nat.add_zero] at prod
  obtain ⟨fw,others,fields,rest,op⟩ := (product_append _ _).mp prod
  obtain ⟨pw,tw,pads,disc,op'⟩ := (product_append _ _).mp rest
  unfold armCaps
  rw [List.append_assoc]
  have swap : (armCaps p cl arm k ps c l h perm tag).Perm
      (arm.fields.map (fieldCap p ps c l perm) ++ (arm.pads.map (padCap c l perm) ++
        tag.toList.map (tagCap p.wordWidth cl k c l h perm))) := by
    unfold armCaps
    rw [List.append_assoc]
    exact List.perm_append_comm.trans (by rw [List.append_assoc])
  constructor
  · intro all
    rw [← List.append_assoc] at all
    have vis := all.of_perm swap
    obtain ⟨_,_,left,right,join⟩ :=
      (bundle_append (p := p) (s := s) (g := g) (t := t) (a := a) _ _).mp vis
    obtain ⟨_,_,pv,tv,combine⟩ :=
      (bundle_append (p := p) (s := s) (g := g) (t := t) (a := a) _ _).mp right
    obtain ⟨inner,pay,field⟩ :=
      (fields_law (s := s) (g := g) (a := a) (t := t) sc o room ids mode (fun _ => id) fields).mp left
    cases (pads_law (s := s) (g := g) (a := a) (t := t) o room mode (fun _ => id) pads).mp pv
    obtain ⟨eq,read⟩ := (tag_law (s := s) (g := g) (a := a) (t := t) o room mode disc).mp tv
    cases eq
    cases Option.some.inj (combine.symm.trans op')
    rw [PCM.op_comm] at field
    obtain ⟨_,total,whole⟩ := PCM.op_assoc_right field join
    cases Option.some.inj (total.symm.trans op)
    rw [PCM.op_comm] at whole
    exact ⟨read,inner,pay,whole⟩
  rintro ⟨read,inner,pay,join⟩
  rw [← List.append_assoc]
  apply TagCapListWith.of_perm _ swap.symm
  rw [PCM.op_comm] at join
  obtain ⟨_,sub,whole⟩ := PCM.op_assoc_left op join
  rw [PCM.op_comm] at sub
  apply (bundle_append (s := s) (g := g) (a := a) (t := t) _ _).mpr
  refine ⟨_,_,(fields_law (s := s) (g := g) (a := a) (t := t) sc o room ids mode
    (fun _ => id) fields).mpr ⟨_,pay,sub⟩,?_,whole⟩
  exact (bundle_append (s := s) (g := g) (a := a) (t := t) _ _).mpr
    ⟨_,_,(pads_law (s := s) (g := g) (a := a) (t := t) o room mode (fun _ => id) pads).mpr rfl,
      (tag_law (s := s) (g := g) (a := a) (t := t) o room mode disc).mpr ⟨rfl,read⟩,op'⟩

theorem parent_law (sc : schemaOK env = true) (o : LayoutOf p env cl arm k ps perm tag)
    (room : Room s.heap.raw a.inst cl c l h loc off) (ids : ps.mapM a.inst.poolId = some qs)
    (mode : a.inst.flatMode perm = some m) :
    One p s g bm t a (.mem (.data k ps) c l h perm) w ↔
      ∃ inner, CellPayload p s g bm t a loc off (.data k qs) inner perm ∧
        PCM.op (WorldPerm.slotRange loc off (off+cl.byteSize) m) inner = some w :=
  cell_law o.index sc (o.span room ids) (by rw [ElemTy.byteSize?,o.look]; rfl) o.positive o.allowed mode

private theorem split_layout (sc : schemaOK env = true) (o : LayoutOf p env cl arm k ps perm tag)
    (allowed : tag = none ∨ perm = .uninit)
    (one : ∃ off, a.inst.evalPos l = some off ∧ a.inst.evalPos h = some (off+cl.byteSize))
    (cap : One p s g bm t a (.mem (.data k ps) c l h perm) w) :
    Bundle p s g bm t a (armCaps p cl arm k ps c l h perm tag) w := by
  obtain ⟨off,left,right⟩ := one
  obtain ⟨⟨loc,lo,hi⟩,_,⟨br,res,live,_,_,align,ok,_⟩,mode⟩ := mem_extent cap.toCapVis
  obtain ⟨cell,lo',hi'⟩ := byteRange_inv br
  have loEq : lo = off := Option.some.inj (lo'.symm.trans left)
  have hiEq : hi = off+cl.byteSize := Option.some.inj (hi'.symm.trans right)
  subst lo hi
  obtain ⟨qs,ids,eq⟩ := option_bind_some res
  cases eq
  rw [ElemTy.align?,o.look] at align
  cases align
  have room : Room s.heap.raw a.inst cl c l h loc off := ⟨cell,left,right,live,ok⟩
  obtain ⟨_,flat⟩ := mode (Nat.lt_add_of_pos_right o.positive)
  obtain ⟨inner,pay,join⟩ :=
    (parent_law (s := s) (g := g) (a := a) (t := t) sc o room ids flat).mp cap
  obtain ⟨read,children⟩ := payload_split o allowed pay
  exact (arm_law (s := s) (g := g) (a := a) (t := t) sc o room ids flat).mpr
    ⟨read,inner,children,join⟩

private theorem join_layout (sc : schemaOK env = true) (o : LayoutOf p env cl arm k ps perm tag)
    (align : AlignRule env cl arm ps tag) (ids : ps.mapM a.inst.poolId = some qs)
    (one : ∃ off, a.inst.evalPos l = some off ∧ a.inst.evalPos h = some (off+cl.byteSize))
    (vis : Bundle p s g bm t a (armCaps p cl arm k ps c l h perm tag) w) :
    One p s g bm t a (.mem (.data k ps) c l h perm) w := by
  obtain ⟨off,left,right⟩ := one
  have untagged := vis.toCapListVis
  obtain ⟨loc,b,m,cell,get,live,bd,mode⟩ := arm_occupied o left untagged
  have aligned : ByteRange.aligned ⟨loc,off,off+cl.byteSize⟩ s.heap.raw cl.align := by
    rcases align with tg | unit | ⟨f,mem,al⟩
    · cases tag with
      | none => cases tg
      | some j =>
        obtain ⟨_,cap⟩ := in_bundle (List.mem_append_left _ (List.mem_append_left _
          (in_map _ (show j ∈ (some j).toList from .head _)))) untagged
        cases cap with
        | flat _ sat _ _ =>
          obtain ⟨_,_,_,br,_,_,_,_,look,ok,_⟩ := sat
          cases Option.some.inj (o.look.symm.trans look)
          cases Option.some.inj ((mk_range cell left right (Nat.le_add_right _ _)).symm.trans br)
          exact ok
    · rw [unit]; exact ⟨_,get,Nat.zero_lt_succ _,Nat.mod_one _⟩
    obtain ⟨_,cap⟩ := in_bundle (List.mem_append_left _ (List.mem_append_right _ (in_map _ mem))) untagged
    obtain ⟨_,_,⟨br,res,_,al',_,found,⟨b',blk,positive,ok⟩,_⟩,_⟩ := mem_extent cap
    obtain ⟨cell',start,_⟩ := byteRange_inv br
    rw [Inst.evalPos_shift,left,Option.map_some] at start
    rw [← Option.some.inj (cell.symm.trans cell')] at blk
    cases Option.some.inj (get.symm.trans blk)
    have fa := o.partition.2 f mem
    obtain ⟨_,hit,_,_,offset⟩ := fa.aligned
    have same : env.alignOfElem f.ty = some cl.align := by
      unfold fieldType at al
      cases ty : f.ty <;> rw [ty] at al <;> exact al
    cases Option.some.inj (same.symm.trans hit)
    have name : al' = cl.align := by
      rw [index_alignOfElem o.index] at al
      cases ty : fieldType ps f <;> rw [ty] at res al
      · cases res; exact Option.some.inj (found.symm.trans al)
      all_goals
        obtain ⟨_,_,eq⟩ := option_bind_some res
        cases eq; exact Option.some.inj (found.symm.trans al)
    subst al'
    rw [← Option.some.inj start,← Nat.add_assoc] at ok
    refine ⟨b,get,positive,?_⟩
    exact Nat.mod_eq_zero_of_dvd ((Nat.dvd_add_iff_left (Nat.dvd_of_mod_eq_zero offset)).mpr
      (Nat.dvd_of_mod_eq_zero ok))
  have room : Room s.heap.raw a.inst cl c l h loc off :=
    ⟨cell,left,right,⟨b,get,fun _ => live,Nat.le_add_right _ _,bd⟩,aligned⟩
  obtain ⟨seen,inner,fields,op⟩ :=
    (arm_law (s := s) (g := g) (a := a) (t := t) sc o room ids mode).mp vis
  exact (parent_law (s := s) (g := g) (a := a) (t := t) sc o room ids mode).mpr
    ⟨inner,payload_join sc o ids seen fields,op⟩

private theorem split_checked {src one fs ds tags}
    (idx : index p = some env) (sc : schemaOK env = true)
    (act : Active p types s g g.log t a.toActivation)
    (edge : Verify.splitFields env a.ctx src one fs ds tags = some y)
    (tags0 : Many p s g bm t a a.ctx a.frameWorld) :
    y.vs = a.ctx.vs ∧ Many p s g bm t a y a.frameWorld := by
  obtain ⟨⟨cap,x⟩,take,rest⟩ := option_bind_some edge
  cases cap <;> try cases rest
  rename_i ty c l h perm
  cases ty <;> try cases rest
  obtain ⟨_,guard,rest⟩ := option_bind_some rest
  obtain ⟨_,look,rest⟩ := option_bind_some rest
  obtain ⟨_,test,rest⟩ := option_bind_some rest
  obtain ⟨_,pieces,bind⟩ := option_bind_some rest
  obtain ⟨cl,arm,_,_,o,_,val,rfl⟩ := parse_pieces idx sc pieces
  cases Option.some.inj (look.symm.trans ((index_layouts idx _).trans o.look))
  cases Option.some.inj ((of_decide_eq_true (passed test)).symm.trans val)
  have allowed : tags.map (·.2.1) = none ∨ perm = .uninit := by
    cases tags with
    | none => exact .inl rfl
    | some z => exact .inr (of_decide_eq_true ((Bool.and_eq_true _ _).mp (passed guard)).2)
  have ed := EditOk.take take True.intro
  have wx := ed.wf act.context
  obtain ⟨add,origin⟩ := EditOk.bindMany wx bind (fun _ m => (arm_ordinary m).1)
  have cl := act.capsClosed _ _ (Ctx.take_inv take).1
  unfold Ctx.val at val
  rw [ed.vs] at val
  have single := is_one act val
  refine ⟨(ed.trans add).vs,?_⟩
  obtain ⟨_,_,hd,tl,op⟩ := extract_cap take tags0
  exact put_many wx bind (split_layout sc o allowed single hd) tl op

private theorem join_checked {one fs ds tags dst}
    (idx : index p = some env) (sc : schemaOK env = true)
    (act : Active p types s g g.log t a.toActivation)
    (edge : Verify.joinFields env a.ctx k c perm fs ds one dst ps tags = some y)
    (source : Many p s g bm t a a.ctx a.frameWorld)
    (vals : Values p s g bm a.inst a.ctx t.regs t.curView t.effView) :
    Update p types s g bm t a y := by
  obtain ⟨v,val,rest⟩ := option_bind_some edge
  cases v <;> try cases rest
  rename_i n l0 h0
  obtain ⟨cl0,look,rest⟩ := option_bind_some rest
  obtain ⟨arm0,ag,rest⟩ := option_bind_some rest
  obtain ⟨_,guard,rest⟩ := option_bind_some rest
  obtain ⟨_,pieces,rest⟩ := option_bind_some rest
  obtain ⟨x,consume,bind⟩ := option_bind_some rest
  obtain ⟨cl,arm,l,h,o,⟨cp,cell⟩,single,rfl⟩ := parse_pieces idx sc pieces
  cases Option.some.inj (look.symm.trans ((index_layouts idx _).trans o.look))
  cases Option.some.inj (ag.symm.trans o.get)
  cases Option.some.inj (val.symm.trans single)
  have align : AlignRule env cl0 arm0 ps (tags.map Prod.fst) := by
    rcases (Bool.or_eq_true _ _).mp (passed guard) with both | someField
    · rcases (Bool.or_eq_true _ _).mp both with tg | unit
      · exact .inl (by cases tags <;> exact tg)
      exact .inr (.inl (Nat.beq_eq.mp unit))
    obtain ⟨f,mem,hit⟩ := any_true someField
    refine .inr (.inr ⟨f,mem,?_⟩)
    cases eq : env.alignOfElem (fieldType ps f) with
    | none => rw [eq] at hit; cases hit
    | some al => rw [eq] at hit; exact congrArg some (Nat.beq_eq.mp hit)
  obtain ⟨ed,old⟩ := EditOk.consume act.context consume (fun _ m => (arm_ordinary m).1)
  have wx := ed.wf act.context
  have add := ed.trans (EditOk.bind wx bind True.intro)
  have mode : perm.closedIn a.ctx.names = true := by
    apply mode_closed (c := c) (l := l0) (h := h0) o
    intro cap mem
    obtain ⟨len,per⟩ := Ctx.consume_liveCaps consume
    rw [← zip_right len] at mem
    obtain ⟨⟨j,u⟩,hit,rfl⟩ := from_map mem
    exact act.capsClosed j u (Ctx.mem_liveCaps.mp (perm_at per.symm (List.mem_append_left _ hit)))
  have cv := act.valsClosed _ _ single
  obtain ⟨m,_,ext,res⟩ := fill_element a.inst a.ctx.names (.data k ps)
  obtain ⟨_,ids,_⟩ := option_bind_some res
  let a' := {a with inst := adopt a.inst m}
  refine ⟨a'.inst,a.frameWorld,?_,?_,?_⟩
  case refine_3 =>
    unfold Values Ctx.val
    rw [add.vs]
    exact extend_values ext act vals
  case refine_2 =>
    have pre : Active p types s g g.log t a'.toActivation := ext.active act
    obtain ⟨_,_,hd,tl,op⟩ := take_many (a := a') (t := t) consume
      (extend_many ext (fun _ _ h => act.capsClosed _ _ (Ctx.mem_liveCaps.mp h)) source)
    have out := join_layout (a := a') (t := t) sc o align ids (is_one pre single) hd
    exact insert_cap wx bind out tl op
  refine ⟨
    ⟨fun _ _ h => by rw [Ctx.val,add.vs]; exact h,by rw [add.names]; exact .refl _,ext.keeps⟩,add.joins,add.loop,fun _ _ _ _ h => ⟨add.old _ _ h id,rfl⟩,
    fun _ => .same,fun _ op => ⟨_,op⟩,?_⟩
  intro log _ cur agree
  have pre : Active p types s g log t a'.toActivation := ext.active cur
  obtain ⟨_,_,hd,tl,op⟩ := SoundnessPureGhost.take_many (a := a') (s := s) (t := t) (g := g) consume pre.resources
  have out := SoundnessPureGhost.join_layout (a := a') (s := s) (g := g) (t := t) o align ids (is_one pre single) hd
  refine ⟨pre.func,agree,add.wf act.context,?_,?_,pre.realizes,?_,SoundnessPureGhost.insert_cap wx bind out tl op,?_,
    add.stack pre.stack⟩
  · rw [add.names]
    unfold Ctx.val
    rw [add.vs]
    exact pre.valsClosed
  · rw [add.names]
    intro j u cap
    rcases from_bind wx bind cap with rfl | prior
    · exact (Bool.and_eq_true _ _).mpr ⟨(Bool.and_eq_true _ _).mpr
        ⟨cp,(Bool.and_eq_true _ _).mpr ⟨cell,cv⟩⟩,mode⟩
    exact pre.capsClosed _ _ (old _ _ prior)
  · unfold Ctx.val
    rw [add.vs]
    exact pre.regsSat
  intro j u cap
  rcases from_bind wx bind cap with rfl | prior
  · trivial
  exact pre.linked _ _ (old _ _ prior)

end Layout

private theorem step_align_step {d k j} {c : SchedChoice} {mmio ext limit}
    (ver : verifyProg p = .ok ()) (idx : index p = some env)
    (inv : ProvInv p types env s g bm z)
    (choice : AdmissibleChoice p s c)
    (get0 : s.threads.find? c.tid = some t) (expr : t.expr = .step (.ghost (.alignStep d k j)) next)
    (old : ConcGhost.Valid p types s env g) (look : g.threads.find? c.tid = some a)
    (act : Active p types s g g.log t a.toActivation)
    (edge : Verify.ghost env a.ctx (.alignStep d k j) = some y)
    (tags : Many p s g bm t a a.ctx a.frameWorld)
    (vals : Values p s g bm a.inst a.ctx t.regs t.curView t.effView) :
    Success p types env s g bm z c mmio ext limit := by
  obtain ⟨v,val,h⟩ := option_bind_some edge
  cases v <;> try cases h
  obtain ⟨u,len,h⟩ := option_bind_some h
  cases u <;> try cases h
  obtain ⟨_,_,bind⟩ := option_bind_some h
  obtain ⟨_,_,out⟩ := option_bind_some bind
  cases out
  exact step_local ver idx inv choice get0 expr old look edge (fun _ => rfl)
    (align_step act edge) tags (values_erase bind vals True.intro)

private theorem step_weaken {d k n} {c : SchedChoice} {mmio ext limit}
    (ver : verifyProg p = .ok ()) (idx : index p = some env)
    (inv : ProvInv p types env s g bm z)
    (choice : AdmissibleChoice p s c)
    (get0 : s.threads.find? c.tid = some t) (expr : t.expr = .step (.ghost (.alignWeaken d k n)) next)
    (old : ConcGhost.Valid p types s env g) (look : g.threads.find? c.tid = some a)
    (act : Active p types s g g.log t a.toActivation)
    (edge : Verify.ghost env a.ctx (.alignWeaken d k n) = some y)
    (tags : Many p s g bm t a a.ctx a.frameWorld)
    (vals : Values p s g bm a.inst a.ctx t.regs t.curView t.effView) :
    Success p types env s g bm z c mmio ext limit := by
  obtain ⟨v,val,h⟩ := option_bind_some edge
  cases v <;> try cases h
  obtain ⟨_,_,bind⟩ := option_bind_some h
  obtain ⟨_,_,out⟩ := option_bind_some bind
  cases out
  exact step_local ver idx inv choice get0 expr old look edge (fun _ => rfl)
    (weaken act edge) tags (values_erase bind vals True.intro)

private theorem step_cast_pos {d k r sym} {c : SchedChoice} {mmio ext limit}
    (ver : verifyProg p = .ok ()) (idx : index p = some env)
    (inv : ProvInv p types env s g bm z)
    (choice : AdmissibleChoice p s c)
    (get0 : s.threads.find? c.tid = some t) (expr : t.expr = .step (.ghost (.castPosVal d k r sym)) next)
    (old : ConcGhost.Valid p types s env g) (look : g.threads.find? c.tid = some a)
    (act : Active p types s g g.log t a.toActivation)
    (edge : Verify.ghost env a.ctx (.castPosVal d k r sym) = some y)
    (tags : Many p s g bm t a a.ctx a.frameWorld)
    (vals : Values p s g bm a.inst a.ctx t.regs t.curView t.effView) :
    Success p types env s g bm z c mmio ext limit := by
  obtain ⟨⟨l,h⟩,pr,hv⟩ := option_bind_some edge
  obtain ⟨eq,ch⟩ := cast_pair act pr
  obtain ⟨v,val,hv⟩ := option_bind_some hv
  obtain ⟨_,cast,bind⟩ := option_bind_some hv
  obtain ⟨z,get,_⟩ := act.regsSat _ _ val
  have move : ∀ ft, Conc.ghost p.wordWidth ft s {t with expr := next} (.castPosVal d k r sym) =
      some (s,resume t next (t.regs.insert d z)
        (t.deps.set d (t.deps.get r) (t.deps.get_le r)),.ghost) := by
    intro ft
    rw [Conc.ghost,cast_move get]; rfl
  obtain ⟨rs,ds,other,ok⟩ := cast_pos (next := next) act edge
  obtain ⟨ft,_,_⟩ := act.agreement
  have regs := congrArg (fun q => q.2.1.regs) (Option.some.inj ((move ft).symm.trans (other ft)))
  change t.regs.insert d z = rs at regs
  obtain ⟨_,_,out⟩ := option_bind_some bind
  cases out
  refine step_local ver idx inv choice get0 expr old look edge other ok tags ?_
  rw [← regs]
  have deps (j) : (t.deps.set d (t.deps.get r) (t.deps.get_le r)).get j = ds.get j :=
    congrArg (fun q => q.2.1.deps.get j) (Option.some.inj ((move ft).symm.trans (other ft)))
  refine values_bind bind vals (fun j ne => congrArg (View.join t.curView)
    ((deps j).symm.trans (dep_ne _ ne _ _))) ?_
  rw [← deps,RegDep.get_set]
  exact cast_val eq cast (vals _ _ _ val get)



section Carry

variable {s' : ConcState} {g' : ConcGhost} {keep : WorldPerm → Prop}
    {tid frame : Nat} {cur : View} {pid : Nat} {pe : PoolEntry} {e : PackEntry}
    {R S : View → PackEntry → Prop}

private structure Carry (p : Prog) (s s' : ConcState) (g g' : ConcGhost)
    (keep : WorldPerm → Prop) : Prop where
  tr : Transfer p s.heap s'.heap g.pools g'.pools g.atoms g'.atoms g.log keep
  log : g'.log = g.log
  valid : ∃ types env, verifyProg p = .ok () ∧ index p = some env ∧ ConcGhost.Valid p types s' env g'
  static : g.pools.find? 0 = none

/-- A retained world satisfies the step's transfer condition and occurs in the
new global product. The second fact supplies coverage for outstanding tickets. -/
private def SafeW (g' : ConcGhost) (keep : WorldPerm → Prop) (w : WorldPerm) :=
  keep w ∧ Prov.Factor w g'.globalWorld

namespace Carry

variable (f : Carry p s s' g g' keep)
include f

private theorem unit : SafeW g' keep .empty := ⟨f.tr.unit,_,PCM.op_unit_left _⟩

private theorem part (pair : PCM.op w₁ w₂ = some w) (ok : SafeW g' keep w) :
    SafeW g' keep w₁ ∧ SafeW g' keep w₂ :=
  ⟨⟨(f.tr.part pair ok.1).1,Prov.Factor.trans ⟨_,pair⟩ ok.2⟩,
    ⟨(f.tr.part pair ok.1).2,Prov.Factor.trans ⟨_,(PCM.op_comm ..).trans pair⟩ ok.2⟩⟩

private theorem pools : Prov.Factor (Prov.poolsW g') g'.globalWorld := by
  obtain ⟨_,_,_,_,valid⟩ := f.valid
  unfold Prov.poolsW
  rw [valid.separated.pools]
  exact ⟨_,(PCM.op_comm ..).trans valid.separated.total⟩

private theorem frozen (live : PoolLive g'.pools pid) (fr : FrozenWorld g.pools pid w)
    (wv : WorldVisible s.heap w cur) :
    FrozenWorld g'.pools pid w ∧ WorldVisible s'.heap w cur ∧ SafeW g' keep w := by
  obtain ⟨new,seen,safe⟩ := f.tr.frozen live fr wv
  obtain ⟨_,_,_,_,valid⟩ := f.valid
  have total : g'.pools.totalWorld = some (Prov.poolsW g') := by
    unfold Prov.poolsW
    rw [valid.separated.pools]; rfl
  exact ⟨new,seen,safe,(Prov.FrozenWorld.toFactor new total).trans f.pools⟩

private theorem owner (live : PoolLive g'.pools pid) (hit : g.pools.find? pid = some pe)
    (up : pe.alive = true) :
    ∃ pe', g'.pools.find? pid = some pe' ∧ pe'.alive = true ∧ pe'.mode = pe.mode ∧
      ∀ k, pe.rwBytes.lookup k = .share .one → pe'.rwBytes.lookup k = .share .one := by
  rcases live with rfl | ⟨pe',find,on⟩
  · rw [f.static] at hit; cases hit
  obtain ⟨_,get,_,mode,_,bytes,_⟩ := f.tr.pool find on (.inr ⟨_,hit,up⟩)
  cases Option.some.inj (hit.symm.trans get)
  exact ⟨_,find,on,mode,bytes⟩

private theorem inner (live : PoolLive g'.pools pid) (h : PoolInner g.pools pid w)
    (wv : WorldVisible s.heap w cur) :
    PoolInner g'.pools pid w ∧ WorldVisible s'.heap w cur ∧ SafeW g' keep w := by
  rcases h with ⟨st,rfl⟩ | ⟨pe,hit,on,ok⟩
  · exact ⟨.inl ⟨st,rfl⟩,WorldVisible.empty _ _,f.unit⟩
  obtain ⟨_,get,up,mode,_⟩ := f.owner live hit on
  suffices pair : (match pe.mode with
      | .rw => w = .empty
      | .ro _ => FrozenWorld g'.pools pid w) ∧ WorldVisible s'.heap w cur ∧ SafeW g' keep w from
    ⟨.inr ⟨_,get,up,by rw [mode]; exact pair.1⟩,pair.2⟩
  cases eq : pe.mode <;> rw [eq] at ok
  · cases ok; exact ⟨rfl,WorldVisible.empty _ _,f.unit⟩
  exact f.frozen live ok wv

private theorem byteIn (live : PoolLive g'.pools pid) {l k}
    (h : PoolByteIn s.heap.raw g.pools pid l k) : PoolByteIn s'.heap.raw g'.pools pid l k := by
  rw [f.tr.raw]
  rcases h with st | ⟨pe,hit,on,rd⟩
  · exact .inl st
  obtain ⟨_,get,up,mode,bytes⟩ := f.owner live hit on
  refine .inr ⟨_,get,up,?_⟩
  rw [mode]
  cases eq : pe.mode <;> rw [eq] at rd
  · exact bytes _ rd
  rcases rd with st | ⟨_,_,dom,look,alive,read⟩
  · exact .inl st
  obtain ⟨_,_,find,a,b⟩ := f.tr.covered live dom look alive read
  exact .inr ⟨_,_,f.tr.dom _ _ dom,find,a,b⟩

private theorem outer {pr ty c l u q r sync}
    (safe : Prov.Factor w g'.globalWorld)
    (den : denoteFlatCap p.wordWidth i tid frame (.reclaim pr ty c l u (.read q)) = some w)
    (id : i.poolId pr = some pid) (hit : g'.pools.find? pid = some pe) (mode : pe.mode = .ro sync)
    (br : i.byteRange c l u = some r) :
    ∀ k, r.lo ≤ k → k < r.hi → (pe.roOuter.lookup (.slot r.loc k)).isReadable = true := by
  obtain ⟨_,_,_,_,valid⟩ := f.valid
  have tk := (valid.heap _ (packLogExt_refl _) valid.history).loans.tickets _ _ hit
  rw [PoolEntry.Tickets,mode] at tk
  intro k lo hi
  have nz := SoundnessPureGhost.Factor.lookup (show SoundnessPureGhost.Factor w g'.globalWorld from safe)
    (paid_byte den id br lo hi)
  rw [tk.2] at nz
  obtain ⟨_,_,_,ok⟩ := tk.1 _ nz
  exact ok

private theorem sat {pd arm} (h : ConcEntrySat p s.heap.raw g.pools g.log e pd arm) :
    ConcEntrySat p s'.heap.raw g'.pools g'.log e pd arm := by
  rw [f.log]; exact f.tr.sat h

private theorem own {j} (get : listGet g.log j = some e)
    (old : OwnedEntry p s.heap g.pools g.atoms g.log cur e) :
    OwnedEntry p s'.heap g'.pools g'.atoms g'.log cur e := by
  rw [f.log]; exact f.tr.owned get old

local macro "carryTags%" recursor:ident f:ident lift:ident h:ident
    p:ident s:ident g:ident m:ident S:ident k:ident tid:ident frame:ident cur:ident : term =>
  `($recursor
    (motive_1 := fun i c w _ => SafeW $g $k w → TagCapWith $p $s $g $m $S $tid $frame $cur i c w)
    (motive_2 := fun i cs w _ => SafeW $g $k w → TagCapListWith $p $s $g $m $S $tid $frame $cur i cs w)
    (motive_3 := fun ex w r u x _ => SafeW $g $k x → TagRangeWith $p $s $g $m $S $tid $frame $cur ex w r u x)
    (motive_4 := fun w _ r u es x _ => $k x → ∀ pe' : PoolEntry,
      (∀ a ∈ es, a ∈ pe'.roOwned ∧ Prov.Factor a.world ($g).globalWorld) →
      TagRoOwnedRange $p $s $g $m $S $tid $frame $cur w pe' r u es x)
    (motive_5 := fun ex w l o ps fs x _ => SafeW $g $k x →
      TagFieldsWith $p $s $g $m $S $tid $frame $cur ex w l o ps fs x)
    (motive_6 := fun ex w l o u x _ => SafeW $g $k x →
      TagElemWith $p $s $g $m $S $tid $frame $cur ex w l o u x)
    (fun den sat link br b pl safe =>
      .tag den (($f).tr.raw.symm ▸ sat) (($f).tr.flat safe.1 den sat link) br
        (by rw [($f).tr.raw]; exact b) (by rw [($f).tr.raw]; exact pl))
    (fun den sat link ok safe =>
      .other den (($f).tr.raw.symm ▸ sat) (($f).tr.flat safe.1 den sat link) ok)
    (fun sp cp rd _ ih _ =>
      .memCopy (($f).tr.raw.symm ▸ sp) cp rd
        ((ih ($f).unit).mapCover (by rw [($f).tr.raw]; exact fun _ _ b => b)))
    (fun sp lin _ op ih safe =>
      .memOwn (($f).tr.raw.symm ▸ sp) lin
        ((ih (($f).part op safe).2).mapCover (by rw [($f).tr.raw]; exact fun _ _ b => b)) op)
    (fun den key get mode sp cp _ rv disj ih safe => by
      obtain ⟨_,find,ro,seen,apart⟩ := ($f).tr.copy safe.1 den key get mode sp rv disj
      obtain ⟨_,_,ver,idx,_⟩ := ($f).valid
      exact .reclaimCopy den key find ro (($f).tr.raw.symm ▸ sp) cp
        ((ih ($f).unit).rebindCover idx (schema_ok idx ver)
          (fun k a b _ => ($f).outer safe.2 den key find ro sp.1 k a b)) seen apart)
    (fun den key get mode sp lin rr rv wv ih safe => by
      obtain ⟨pe,find,ro,seen,world,good,sub⟩ := ($f).tr.own safe.1 den key get mode sp rr.toRoOwnedRange rv wv
      obtain ⟨_,_,ver,idx,valid⟩ := ($f).valid
      have out := ih good pe (fun _ m => ⟨sub _ m,(roOwnedFactor valid find (sub _ m)).trans ($f).pools⟩)
      exact .reclaimOwn den key find ro (($f).tr.raw.symm ▸ sp) lin
        (out.rebindCover idx (schema_ok idx ver)
          (fun k a b _ => ($f).outer safe.2 den key find ro sp.1 k a b)) seen world)
    (fun r sat lin _ own a ih safe => by
      have ⟨_,_,get,_⟩ := r
      exact .pack (by rw [($f).log]; exact r) (($f).sat sat) lin (ih safe) (($f).own get own) ($lift _ _ get a))
    (fun _ => .nil) (fun _ _ op hd tl safe =>
      .cons (hd (($f).part op safe).1) (tl (($f).part op safe).2) op)
    (fun _ => .nil) (fun sz pos _ _ op hd tl safe =>
      .cons sz pos (hd (($f).part op safe).1) (tl (($f).part op safe).2) op)
    (fun _ _ _ => .nil) (fun sz pos _ eq iv _ _ op hd tl safe pe sub =>
      .cons sz pos (sub _ (.head _)).1 eq iv (hd ⟨(($f).tr.part op safe).1,(sub _ (.head _)).2⟩)
        (tl (($f).tr.part op safe).2 pe (fun _ m => sub _ (.tail _ m))) op)
    (fun _ => .nil) (fun res _ _ op hd tl safe =>
      .cons res (hd (($f).part op safe).1) (tl (($f).part op safe).2) op)
    (fun b pl _ => .bits b (($f).tr.raw.symm ▸ pl))
    (fun b get sat dom eq disc len enc rd tags _ own a _ ih safe =>
      .pack b (by rw [($f).log]; exact get) (($f).sat sat) dom eq disc len
        (by rw [($f).tr.raw]; exact enc) (by rw [($f).tr.raw]; exact rd)
        tags safe.2 (($f).own get own) ($lift _ _ get a) (ih safe))
    (fun cl len b pod d arm pl _ ih safe =>
      .data cl len b (by rw [($f).tr.raw]; exact pod) (by rw [($f).tr.raw]; exact d)
        arm (by rw [($f).tr.raw]; exact pl) (ih safe))
    $h)

private theorem capList {cs} (lift : Transport.Lift g R S)
    (h : TagCapListWith p s g bm R tid frame cur i cs w) :
    SafeW g' keep w → TagCapListWith p s' g' bm S tid frame cur i cs w :=
  carryTags% TagCapListWith.rec f lift h p s' g' bm S keep tid frame cur

private theorem range {ex cov r u} (lift : Transport.Lift g R S)
    (h : TagRangeWith p s g bm R tid frame cur ex cov r u w) :
    SafeW g' keep w → TagRangeWith p s' g' bm S tid frame cur ex cov r u w :=
  carryTags% TagRangeWith.rec f lift h p s' g' bm S keep tid frame cur

private theorem ownedRange {cov r u es pe'} (lift : Transport.Lift g R S)
    (h : TagRoOwnedRange p s g bm R tid frame cur cov pe r u es w)
    (ok : keep w) (find : g'.pools.find? pid = some pe') (sub : ∀ a ∈ es, a ∈ pe'.roOwned) :
    TagRoOwnedRange p s' g' bm S tid frame cur cov pe' r u es w := by
  obtain ⟨_,_,_,_,valid⟩ := f.valid
  exact (carryTags% TagRoOwnedRange.rec f lift h p s' g' bm S keep tid frame cur)
    ok pe' (fun _ m => ⟨sub _ m,(roOwnedFactor valid find (sub _ m)).trans f.pools⟩)

private theorem view (live : PoolLive g'.pools pid) (prior : PoolLive g.pools pid) :
    poolView g'.pools pid cur = poolView g.pools pid cur := by
  rcases live with rfl | ⟨_,hit,on⟩
  · rfl
  obtain ⟨_,get,_,mode,wr,_⟩ := f.tr.pool hit on prior
  unfold poolView
  rw [hit,get]
  dsimp only
  rw [mode,wr]

private theorem seen {r u} (live : PoolLive g'.pools pid)
    (tags : TagRangeWith p s g bm R 0 0 cur false (PoolByteIn s.heap.raw g.pools pid) r u w)
    (vis : RangeVisible s.heap r cur) : RangeVisible s'.heap r cur := by
  constructor
  intro k lo hi
  rcases tags.covered k lo hi with ⟨_,_,get,st⟩ | ⟨_,hit,on,rd⟩
  · exact (f.tr.static get st vis).caught k lo hi
  rename_i pe
  cases mode : pe.mode <;> rw [mode] at rd
  · exact Nat.le_trans (f.tr.covered live (.refl _) hit on (.inl ⟨mode,rd⟩)).1
      (vis.caught k lo hi)
  rcases rd with ⟨_,get,st⟩ | ⟨_,_,dom,look,alive,read⟩
  · exact (f.tr.static get st vis).caught k lo hi
  exact Nat.le_trans (f.tr.covered live dom look alive read).1 (vis.caught k lo hi)

private theorem derived {r u} (prior : PoolLive g.pools pid)
    (old : PoolRwDerived p s.heap.raw g.pools pid r u) :
    PoolRwDerived p s'.heap.raw g'.pools pid r u := by
  rw [f.tr.raw]
  intro ne pe hit on mode lt
  obtain ⟨_,get,up,eq,_,_,sub⟩ := f.tr.pool hit on prior
  obtain ⟨sl,mem,der⟩ := old ne _ get up (eq.symm.trans mode) lt
  exact ⟨sl,sub sl mem,der⟩

private theorem val {ty v eff} (lift : Transport.Lift g R S) (back : Backwards g.pools g'.pools i)
    (h : ValProvWith p s g bm R i cur eff ty v) : ValProvWith p s' g' bm S i cur eff ty v := by
  cases ty with
  | ptr _ owner _ _ =>
    cases owner <;> cases v <;> try exact True.intro
    intro pid lo hi u key live a b eq
    obtain ⟨same,_,fac,wv,rv,der,t⟩ := h pid lo hi u key (back _ _ key live) a b eq
    obtain ⟨inner,world,safe⟩ := f.inner live fac wv
    rw [f.view live (back _ _ key live)]
    exact ⟨same,_,inner,world,f.seen live t rv,f.derived (back _ _ key live) der,
      (f.range lift t safe).mapCover (fun _ _ h => f.byteIn live h)⟩
  | closure =>
    cases v <;> try exact True.intro
    intro pid key live
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,spec,res,fac,wv,rv,der,t⟩ := h pid key (back _ _ key live)
    obtain ⟨inner,world,safe⟩ := f.inner live fac wv
    rw [f.view live (back _ _ key live)]
    exact ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,spec,res,inner,world,f.seen live t rv,f.derived (back _ _ key live) der,
      (f.range lift t safe).mapCover (fun _ _ h => f.byteIn live h)⟩
  | packTag _ _ _ owner | packSlot _ _ _ _ _ owner =>
    cases owner <;> cases v <;> try exact True.intro
    all_goals
      first
      | intro j en id get
        rw [f.log] at get
        exact lift _ _ get (h j en id get)
      | intro pid j en key live id get
        rw [f.log] at get
        obtain ⟨_,_,decl,arm,fac,wv,a,tags⟩ := h pid j en key (back _ _ key live) id get
        obtain ⟨fr,world,safe⟩ := f.frozen live fac wv
        exact ⟨_,_,decl,arm,fr,world,lift _ _ get a,f.capList lift tags safe⟩
  | _ => exact True.intro

private theorem payload {ts vs} (lift : Transport.Lift g R S) (back : Backwards g.pools g'.pools i)
    (h : PayloadProvWith p s g bm R i cur ts vs) : PayloadProvWith p s' g' bm S i cur ts vs := by
  induction h with
  | nil => exact .nil
  | pad _ ih => exact .pad ih
  | cons hd _ ih => exact .cons (f.val lift back hd) ih

private theorem live : Transport.Lift g (EntryValProv p s g bm) (EntryValProv p s' g' bm) := by
  intro v j e get a
  refine ⟨fun w en => (∃ n, listGet g.log n = some en) ∧ EntryValProv p s g bm w en, ?_,⟨j,get⟩,a⟩
  intro w en ⟨⟨n,look⟩,prov⟩
  obtain ⟨_,_,decl,arm,tags⟩ := prov.unfold
  exact ⟨_,_,decl,arm,f.payload (fun _ _ get b => ⟨⟨_,get⟩,b⟩) (f.tr.entry n en look) tags⟩

private theorem values {rs eff} (back : Backwards g.pools g'.pools i)
    (vs : Values p s g bm i x rs cur eff) : Values p s' g' bm i x rs cur eff :=
  fun _ _ _ a b => f.val f.live back (vs _ _ _ a b)

private theorem saved {fs} {gs : List FrameGhost} {v : View} (le : cur.le v)
    (back : ∀ a ∈ gs, Backwards g.pools g'.pools a.inst)
    (safe : ∀ a ∈ gs, SafeW g' keep a.frameWorld)
    (tags : ListMatches (fun (fr : ConcFrame) (a : FrameGhost) =>
      ActivationProv p s g bm tid fr.frameId cur
        (fun j => cur.join (fr.savedDeps.get j)) fr.regs a.toActivation) fs gs) :
    ListMatches (fun (fr : ConcFrame) (a : FrameGhost) =>
      ActivationProv p s' g' bm tid fr.frameId v
        (fun j => v.join (fr.savedDeps.get j)) fr.regs a.toActivation) fs gs := by
  induction fs generalizing gs with
  | nil => cases gs <;> exact tags
  | cons fr fs ih =>
    cases gs with
    | nil => cases tags
    | cons a stack =>
      obtain ⟨⟨caps,vs⟩,tl⟩ := tags
      exact ⟨⟨(f.capList f.live caps (safe _ (.head _))).mono_view le (fun _ _ _ h a => a.mono_view h),
        fun _ _ _ hv hit => ValProv.mono_view (f.val f.live (back _ (.head _)) (vs _ _ _ hv hit))
          le (View.join_mono_left le _)⟩,
        ih (fun _ m => back _ (.tail _ m)) (fun _ m => safe _ (.tail _ m)) tl⟩

private theorem retVals {ts vs} (back : Backwards g.pools g'.pools i)
    (vis : ListMatches (fun t x => ConcValSat p s.heap.raw g.pools g.log i t x ∧
      ValVisible p s.heap g.pools g.atoms g.log i cur cur t x) ts vs)
    (tags : ListMatches (ValProv p s g bm i cur cur) ts vs) :
    ListMatches (fun t x => ConcValSat p s'.heap.raw g'.pools g'.log i t x ∧
      ValVisible p s'.heap g'.pools g'.atoms g'.log i cur cur t x) ts vs ∧
    ListMatches (ValProv p s' g' bm i cur cur) ts vs := by
  induction ts generalizing vs with
  | nil => cases vs <;> exact ⟨vis,tags⟩
  | cons t ts ih =>
    cases vs with
    | nil => cases tags
    | cons v vs =>
      obtain ⟨⟨sat,h⟩,tl⟩ := vis
      obtain ⟨hd,tail⟩ := tags
      obtain ⟨ts',vs'⟩ := ih tl tail
      exact ⟨⟨⟨by rw [f.log,f.tr.raw]; exact sat.mono_pools f.tr.dom,
        by rw [f.log]; exact f.tr.visible back h⟩,ts'⟩,f.val f.live back hd,vs'⟩

private theorem thread {tid a} (hit : g'.threads.find? tid = some a) :
    Prov.Factor a.threadWorld g'.globalWorld := by
  obtain ⟨_,_,_,_,valid⟩ := f.valid
  obtain ⟨_,_,_,_,op⟩ := ConcStateWf.thread_disjoint_world valid hit
  exact ⟨_,op⟩

end Carry

open Placement


private theorem discardLive {ty : AtomicTy Nat} {rs live xs ds}
    (tags : AtomTags p.wordWidth s.heap.raw ty rs live xs ds) : AtomTags p.wordWidth s.heap.raw ty rs False xs ds := by
  cases ty <;> try exact tags
  obtain ⟨_,slot,labels,_⟩ := tags
  exact ⟨_,slot,labels,fun h => h.elim⟩

/-- Classify the new atomic table and history using the pre-step heap and log.
The rebuild proof transports the entries and proves liveness under the new authority. -/
private structure Image (p : Prog) (s : ConcState) (g : ConcGhost) (bm : ByteMap)
    (z : MsgMap) (atoms : AtomicTable) (msgs : List MemMsg) : Prop where
  real : RealizesMsgs p.wordWidth s.heap.raw z msgs
  latest : LatestTags msgs (Book bm z)
  messages : ∀ k a, atoms.find? k = some a → ∀ (j : Nat) (msg : MemMsg), msgs[j]? = some msg →
    msg.matchesObject a.loc a.phase.off a.phase.width k = true →
    ∃ ds, z[j]? = some ds ∧
      AtomTags p.wordWidth s.heap.raw a.ty (ObjectReps a) False msg.bytes ds ∧
      ∀ pid ps, a.ty = .ptr pid ps → ∃ idx e pd arm, listGet g.log idx = some e ∧
        ConcEntrySat p s.heap.raw g.pools g.log e pd arm ∧ e.pid = pid ∧
        DomPoolsAt g.pools msg.relView ps e.pools ∧
        s.heap.raw.slotBytes p.wordWidth (ObjectReps a) e.slotVals = some msg.bytes ∧
        ds = Provenance.slotData p.wordWidth (ObjectReps a) e.slotVals ∧
        OwnedEntry p s.heap g.pools g.atoms g.log msg.relView e ∧ EntryValProv p s g bm msg.relView e

private theorem image_keep {atoms : AtomicTable} (inv : ProvInv p types env s g bm z)
    (sub : ∀ k a, atoms.find? k = some a → g.atoms.find? k = some a) :
    Image p s g bm z atoms s.heap.msgs :=
  ⟨inv.realMsgs,inv.latest,
    fun _ _ h j m get test => by
      obtain ⟨_,lab,tag,ptr⟩ := inv.messages _ _ (sub _ _ h) j m get test
      exact ⟨_,lab,discardLive tag,ptr⟩⟩

/-- The latest matching message attains the maximum timestamp at every byte
of its object. Demotion can therefore use its labels as heap labels. -/
private theorem latestRange {msg : MemMsg} {ds : List ByteVal} {h : ViewHeap} {j : Nat} (latest : LatestTags h.msgs (Prov.Book bm z))
    (real : RealizesMsgs p.wordWidth h.raw z h.msgs) (get : h.msgs[j]? = some msg) (labels : z[j]? = some ds)
    (mx : msg.ts = h.maxTsRange msg.loc msg.off msg.bytes.length) :
    (Prov.Book bm z).range msg.loc msg.off ds := by
  intro n d atD
  have lt := (List.getElem?_eq_some_iff.mp atD).1
  rw [Provenance.length (real.get labels get)] at lt
  have lo := Nat.le_add_right msg.off n
  have hi := Nat.add_lt_add_left lt msg.off
  have cov := MemMsg.covers_iff.mpr (show msg.loc = msg.loc ∧ _ from ⟨rfl,lo,hi⟩)
  have eq := Nat.le_antisymm (historyView_get_ge_of_mem (List.mem_of_getElem? get) cov)
    (Nat.le_trans (max_byte h.maxView lo hi) (Nat.le_of_eq mx.symm))
  obtain ⟨xs,x,hit,idx,byte⟩ := latest _ _ get _ cov eq
  change z[j]? = some xs at hit
  cases labels.symm.trans hit
  rw [Nat.add_sub_cancel_left,atD] at idx
  cases idx; exact byte

private theorem rebuild {z' : MsgMap} (f : Carry p s s' g g' keep)
    (inv : ProvInv p types env s g bm z) (im : Image p s g bm z' g'.atoms s'.heap.msgs)
    (active : ∀ tid a r, g'.threads.find? tid = some a → s'.threads.find? tid = some r →
      r.completed = none → RunningProvWithRet p s' g' bm tid r a)
    (done : ∀ tid a r vs, g'.threads.find? tid = some a → s'.threads.find? tid = some r →
      r.completed = some vs → r.joined = false → CompletedProv p s' g' bm tid r a vs) :
    ProvInv p types env s' g' bm z' := by
  obtain ⟨_,_,ver,idx,valid⟩ := f.valid
  refine ⟨by rw [f.tr.raw]; exact inv.realHeap,by rw [f.tr.raw]; exact im.real,
    ?_,?_,im.latest,?_,done,?_,?_⟩
  · rw [f.tr.raw]
    exact ⟨inv.static.checked,inv.static.installed⟩
  · intro st l u mem loc res
    rw [f.tr.raw] at loc
    have kept := f.range f.live (inv.staticElems st l u mem loc res) f.unit
    exact kept.mapCover (fun _ _ h => f.byteIn (.inl rfl) h)
  · intro j a r gh th h
    obtain ⟨⟨⟨x,y⟩,q⟩,ret⟩ := active j a r gh th h
    exact ⟨x,y,q,ret⟩
  · intro k obj hit
    obtain ⟨msg,mem,test,mx,read⟩ := (valid.heap _ (packLogExt_refl _) valid.history).atomic.latest _ _ hit
    obtain ⟨j,get⟩ := List.getElem?_of_mem mem
    obtain ⟨ds,lab,tag,ptr⟩ := im.messages _ _ hit j msg get test
    obtain ⟨_,loc,off,len,_⟩ := matching test
    have real : RealizesMsgs p.wordWidth s'.heap.raw z' s'.heap.msgs := by rw [f.tr.raw]; exact im.real
    have labels := latestRange (h := s'.heap) im.latest real get lab (by rw [loc,off,len]; exact mx)
    rw [loc,off] at labels
    refine ⟨_,ds,read,labels,by rw [f.tr.raw]; exact tag,?_⟩
    intro pid ps ty
    obtain ⟨_,_,_,_,en,sat,id,dom,enc,eq,_,h⟩ := ptr _ _ ty
    exact ⟨_,_,_,_,by rw [f.log]; exact en,f.sat sat,id,
      by rw [f.tr.raw]; exact enc,eq,msg,mem,test,mx,dom,f.live _ _ en h⟩
  intro k obj hit j msg get matchObj
  obtain ⟨ds,labels,tag,ptr⟩ := im.messages _ _ hit j msg get matchObj
  have ptr' : ∀ pid ps, obj.ty = .ptr pid ps → ∃ n e pd arm, listGet g'.log n = some e ∧
      ConcEntrySat p s'.heap.raw g'.pools g'.log e pd arm ∧ e.pid = pid ∧
      DomPoolsAt g'.pools msg.relView ps e.pools ∧
      s'.heap.raw.slotBytes p.wordWidth (ObjectReps obj) e.slotVals = some msg.bytes ∧
      ds = Provenance.slotData p.wordWidth (ObjectReps obj) e.slotVals ∧
      OwnedEntry p s'.heap g'.pools g'.atoms g'.log msg.relView e ∧ EntryValProv p s' g' bm msg.relView e := by
    intro pid ps ty
    obtain ⟨_,_,_,_,en,sat,id,dom,enc,eq,own,h⟩ := ptr _ _ ty
    exact ⟨_,_,_,_,by rw [f.log]; exact en,f.sat sat,
      id,dom,by rw [f.tr.raw]; exact enc,eq,f.own en own,f.live _ _ en h⟩
  refine ⟨ds,labels,?_,ptr'⟩
  cases ty : obj.ty <;> rw [ty] at tag <;> try (rw [f.tr.raw]; exact tag)
  obtain ⟨_,_,_,_,_,sat,rfl,dom,enc,eq,own,_⟩ := ptr' _ _ ty
  exact ⟨_,enc,eq,Prov.targetLive ver idx valid hit ty dom sat own⟩

variable {b' : PoolTable} {at₁ : AtomicTable} {h' : ViewHeap}

private theorem commit {c : SchedChoice} {mmio ext limit op ft rs ev}
    {ac cur : View} {ds : RegDep ac} {stores : {w : View // w.le cur}} {fw th tw pw gw rest}
    (ver : verifyProg p = .ok ()) (idx : index p = some env)
    (inv : ProvInv p types env s g bm z)
    (choice : AdmissibleChoice p s c)
    (get : s.threads.find? c.tid = some t) (expr : t.expr = .step (.ghost op) next)
    (old : ConcGhost.Valid p types s env g)
    (look : g.threads.find? c.tid = some a) (ty : types.get t.funcId = some ft)
    (edge : Verify.ghost env a.ctx op = some y)
    (flow : Flow g b' gw a.frameWorld fw) (raw : h'.raw = s.heap.raw)
    (action : GhostAction s.heap t a ev h'.msgs)
    (runOp : Conc.ghost p.wordWidth ft s {t with expr := next} op =
      some ({s with heap := h'},schedule t next rs cur ac ds stores,ev))
    (r : FrameRest g c.tid a rest)
    (tr : Transfer p s.heap h' g.pools b' g.atoms at₁ g.log keep)
    (safe : keep rest) (ready : Prepared p env s g b')
    (bytes : ∀ w v, keep w → BytesVisible s.heap w v → BytesVisible h' w v)
    (max : s.heap.maxView.le h'.maxView)
    (current : t.curView.le cur) (acquire : t.acqView.le ac)
    (edit : ThreadEdit a y i)
    (active : ActivationWf p types h' g.log b' at₁ t.tid t.frameId t.funcId rs cur
      (fun r => cur.join (ds.get r)) t.hwStack {a.toActivation with ctx := y,inst := i,frameWorld := fw})
    (views : ViewWf h' (schedule t next rs cur ac ds stores) th)
    (prod : worldProduct (fw :: a.saved.map (fun f => f.frameWorld)) = some th)
    (heap : ConcHeapSat p {s with heap := h'} g.log b' at₁ gw)
    (sep : (reviseModel g c.tid {a with ctx := y,inst := i,frameWorld := fw,threadWorld := th}
      b' at₁ tw pw gw).Separated)
    (aw : (reviseModel g c.tid {a with ctx := y,inst := i,frameWorld := fw,threadWorld := th}
      b' at₁ tw pw gw).AtomicWitness (put {s with heap := h'} c.tid (schedule t next rs cur ac ds stores)))
    (back : ∀ j d, g.threads.find? j = some d → Backwards g.pools b' d.inst)
    (actor : ∀ {s₁ g₁}, Carry p s s₁ g g₁ keep → g₁.pools = b' → g₁.atoms = at₁ →
      s₁.heap = h' → Prov.Factor fw g₁.globalWorld →
      TagCapListLive p s₁ g₁ bm t.tid t.frameId cur i (y.liveCaps.map Prod.snd) fw ∧
        Values p s₁ g₁ bm i y rs cur (fun j => cur.join (ds.get j)))
    (image : ∀ u : ConcState, u.heap = h' → ∃ ed, ed.bytes bm = bm ∧
      UnaryEdit p types s u bm ⟨c.tid,ev⟩ ed ∧ Image p s g bm (ed.messages z) at₁ h'.msgs) :
    Success p types env s g bm z c mmio ext limit := by
  obtain ⟨run,gs⟩ := commit_run (mmio := mmio) (ext := ext) (limit := limit)
    choice get expr old look ty edge flow raw action runOp r tr safe ready bytes max current acquire
    edit active views prod heap sep aw
  let u := schedule t next rs cur ac ds stores
  let a' := {a with ctx := y, inst := i, frameWorld := fw, threadWorld := th}
  let s' := put {s with heap := h'} c.tid u
  let g' := reviseModel g c.tid a' b' at₁ tw pw gw
  have f : Carry p s s' g g' keep :=
    ⟨tr,rfl,⟨_,_,ver,idx,gs.valid' choice.1⟩,(old.heap _ (packLogExt_refl _) old.history).loans.static⟩
  have other : ∀ j, j ≠ c.tid → s'.threads.find? j = s.threads.find? j ∧
      g'.threads.find? j = g.threads.find? j :=
    fun _ ne => ⟨SortedMap.find?_insert_ne _ _ ne,revise_ne (tw := tw) (gw := gw) ne⟩
  have hu : s'.threads.find? c.tid = some u := SortedMap.find?_insert_same ..
  have ha : g'.threads.find? c.tid = some a' := revise_same (tw := tw) (gw := gw) look
  obtain ⟨ed,bytes',edit',im⟩ := image s' rfl
  refine ⟨_,_,_,ed,run,gs,?_,edit'⟩
  rw [bytes']
  apply rebuild f inv im
  · intro j d v gh ht on
    by_cases eq : j = c.tid
    · subst j
      cases Option.some.inj (ha.symm.trans gh)
      cases Option.some.inj (hu.symm.trans ht)
      obtain ⟨id,done,_⟩ := selected choice get
      obtain ⟨_,stack,op⟩ := option_bind_some prod
      have total : Prov.Factor th g'.globalWorld := f.thread ha
      have out := actor f rfl rfl rfl (Prov.Factor.trans ⟨_,op⟩ total)
      obtain ⟨_,_,frames,ret⟩ := inv.threads _ _ _ look get done
      rw [← id] at frames ⊢
      refine ⟨⟨out,f.saved current (fun _ m => ((ready _ _ _ get look).active done).2.2 _ m |>.1)
        ?_ frames⟩,ret.ofStep (tg := a) old look get done edit.scope⟩
      intro bg m
      obtain ⟨_,part⟩ := r.saved bg m
      have sub : Prov.Factor bg.frameWorld th :=
        product_member (.tail _ (in_map (fun f : FrameGhost => f.frameWorld) m)) prod
      exact ⟨(tr.part part safe).1,sub.trans total⟩
    obtain ⟨st,gt⟩ := other j eq
    have hg := gt.symm.trans gh
    have hs := st.symm.trans ht
    have body := (thread_at old (packLogExt_refl _) hs hg).2.2.1.body
    unfold ThreadBodyWf at body
    rw [on] at body
    obtain ⟨_,_,_,_,_,_,pr⟩ := body
    obtain ⟨_,part⟩ := r.others j d eq hg
    have ok : SafeW g' keep d.threadWorld := ⟨(tr.part part safe).1,f.thread gh⟩
    obtain ⟨_,stack,op⟩ := option_bind_some pr
    obtain ⟨hd,vs,frames,ret⟩ := inv.threads _ _ _ hg hs on
    refine ⟨⟨⟨f.capList f.live hd (f.part op ok).1,f.values (back _ _ hg) vs⟩,
      f.saved (View.refl _) (fun _ m => ((ready _ _ _ hs hg).active on).2.2 _ m |>.1) ?_ frames⟩,ret⟩
    intro bg m
    obtain ⟨_,sub⟩ := product_member (in_map (fun f : FrameGhost => f.frameWorld) m) stack
    exact (f.part sub (f.part op ok).2).1
  intro j d v vs gh ht done waiting
  by_cases eq : j = c.tid
  · subst j
    cases Option.some.inj (hu.symm.trans ht)
    cases (selected choice get).2.1.symm.trans done
  obtain ⟨st,gt⟩ := other j eq
  have hg := gt.symm.trans gh
  obtain ⟨_,part⟩ := r.others j d eq hg
  obtain ⟨⟨scope,vis,_,_,handles⟩,caps,vals⟩ :=
    inv.completed _ _ _ _ hg (st.symm.trans ht) done waiting
  obtain ⟨vis',vals'⟩ := f.retVals (back _ _ hg) vis vals
  have caps' := f.capList f.live caps ⟨(tr.part part safe).1,f.thread gh⟩
  exact ⟨⟨scope,vis',caps'.toCapListVis,list_link caps'.toCapListVis,handles⟩,caps',vals'⟩

end Carry

section Nonlocal
open Placement
variable {b b' : PoolTable} {gw pw : WorldPerm} {r : Nat} {mode : PoolMode}

private theorem authority_step {c : SchedChoice} {mmio ext limit op i fw tw rest}
    (ver : verifyProg p = .ok ()) (idx : index p = some env)
    (inv : ProvInv p types env s g bm z)
    (choice : AdmissibleChoice p s c)
    (get : s.threads.find? c.tid = some t) (expr : t.expr = .step (.ghost op) next)
    (old : ConcGhost.Valid p types s env g)
    (look : g.threads.find? c.tid = some a)
    (edge : Verify.ghost env a.ctx op = some y)
    (runOp : ∀ ft, Conc.ghost p.wordWidth ft s {t with expr := next} op = some (s,{t with expr := next},.ghost))
    (r : FrameRest g c.tid a rest)
    (change : Authority g.pools b') (total : b'.totalWorld = some g.poolWorld)
    (ready : Prepared p env s g b')
    (entry : ∀ k e, listGet g.log k = some e → Backwards g.pools b' e.armInst)
    (back : ∀ k a, g.atoms.find? k = some a → ∀ id ps, a.ty = .ptr id ps →
      ∀ q ∈ ps, PoolLive b' q → PoolLive g.pools q)
    (opT : PCM.op fw rest = some tw) (opG : PCM.op tw g.poolWorld = some gw)
    (flow : Flow g b' gw a.frameWorld fw)
    (same : SameSlots a.frameWorld fw) (auth : Authorised b' gw)
    (dead : ∀ k, gw.lookup (.poolDead k) ≠ .empty →
      ∃ pe, b'.find? k = some pe ∧ pe.alive = false)
    (static : gw.lookup (.poolCap 0) = g.globalWorld.lookup (.poolCap 0))
    (other : ∀ k, (∀ pid, k ≠ .poolCap pid) → (∀ pid, k ≠ .poolDead pid) →
      gw.lookup k = g.globalWorld.lookup k)
    (edit : ThreadEdit a y i)
    (active : Transfer p s.heap s.heap g.pools b' g.atoms g.atoms g.log (Authorised b') →
      Backwards g.pools b' a.inst → Authorised b' fw →
      (∃ ft, types.get t.funcId = some ft ∧ ft.Agrees y) →
      ActivationWf p types s.heap g.log b' g.atoms t.tid t.frameId t.funcId t.regs
        t.curView t.effView t.hwStack {a.toActivation with ctx := y,inst := i,frameWorld := fw})
    (priorInst : ∀ j d, g.threads.find? j = some d → Backwards g.pools b' d.inst)
    (actor : ∀ {s₁ g₁}, Carry p s s₁ g g₁ (Authorised b') → g₁.pools = b' → g₁.atoms = g.atoms →
      s₁.heap = s.heap → Authorised b' fw → Prov.Factor fw g₁.globalWorld →
      TagCapListLive p s₁ g₁ bm t.tid t.frameId t.curView i (y.liveCaps.map Prod.snd) fw ∧
        Values p s₁ g₁ bm i y t.regs t.curView t.effView) :
    Success p types env s g bm z c mmio ext limit := by
  obtain ⟨_,done,_⟩ := selected choice get
  have twf := (thread_at old (packLogExt_refl g.log) get look).2.2.1
  have body := twf.body
  unfold ThreadBodyWf at body
  rw [done] at body
  obtain ⟨_,_,⟨ft,find,trace,_⟩,_,_,_,prior⟩ := body
  rw [expr] at trace
  obtain ⟨_,edge',agree,_⟩ := trace.step_inv
  cases Option.some.inj (edge'.symm.trans edge)
  have before := old.heap _ (packLogExt_refl _) old.history
  have tr := change.transfer before.loans old.separated.pools (auth.part (SoundnessPureGhost.Factor.right opG)) entry
  have heap := authority_heap change tr before auth dead static other back
  have safe := auth.part ⟨_,opG⟩
  obtain ⟨th,prod,changeTh⟩ := r.change fw tw opT
  have slots : SameSlots a.threadWorld th := by
    obtain ⟨_,saved,fr⟩ := option_bind_some prior
    rw [worldProduct,saved] at prod
    exact same.frame fr prod
  have views := twf.views
  let a' := {a with ctx := y,inst := i,frameWorld := fw,threadWorld := th}
  let u := schedule t next t.regs t.curView t.acqView t.deps ⟨t.storeView,t.storeBound⟩
  refine commit (stores := ⟨t.storeView,t.storeBound⟩) (h' := s.heap) (rs := t.regs) (cur := t.curView) (ac := t.acqView)
    (ds := t.deps) (ev := .ghost) (tw := tw) (pw := g.poolWorld) (gw := gw)
    ver idx inv choice get expr old look find edge flow rfl .ghost (runOp ft) r tr (safe.part (SoundnessPureGhost.Factor.right opT))
    ready (fun _ _ _ => id) (View.refl _) (View.refl _) (View.refl _) edit
    (active tr ((ready _ _ _ get look).active done).1 (safe.part ⟨_,opT⟩) ⟨_,find,agree⟩)
    ⟨views.release,views.current,views.acquire,?_⟩ prod heap ⟨changeTh a' rfl,total,opG⟩ ?_
    priorInst (fun f pools atoms heap => actor f pools atoms heap (safe.part ⟨_,opT⟩))
    (fun _ eq => ⟨.keep,rfl,.keep (by rw [eq]) (by rw [eq]),
      image_keep inv (fun _ _ h => h)⟩)
  · intro l k seen
    rw [slots] at seen
    exact views.readable l k seen
  intro k obj msg found mem sameObj
  rcases old.atomicWitness _ _ _ found mem sameObj with ⟨j,v,bg,d,hv,hg,slot,ts,rel⟩ |
      ⟨pid,pe,e,d,key,member,slot,ts,rel⟩
  · left
    by_cases eq : j = c.tid
    · subst j
      rw [get] at hv; cases hv
      rw [look] at hg; cases hg
      exact ⟨_,u,a',d,SortedMap.find?_insert_same ..,revise_same (tw := tw) (gw := gw) look,
        (slots _ _).trans slot,ts,rel⟩
    exact ⟨j,v,bg,d,(SortedMap.find?_insert_ne _ _ eq).trans hv,
      (revise_ne (tw := tw) (gw := gw) eq).trans hg,slot,ts,rel⟩
  obtain ⟨_,hit,_⟩ := change.old _ _ key
  exact .inr ⟨_,_,e,d,hit,member,slot,ts,rel⟩


private theorem destroy_pool {c : SchedChoice} {mmio ext limit k j rest}
    (ver : verifyProg p = .ok ()) (idx : index p = some env)
    (inv : ProvInv p types env s g bm z)
    (choice : AdmissibleChoice p s c)
    (get : s.threads.find? c.tid = some t) (expr : t.expr = .step (.ghost (.poolDestroy k j)) next)
    (old : ConcGhost.Valid p types s env g)
    (look : g.threads.find? c.tid = some a)
    (edge : Verify.ghost env a.ctx (.poolDestroy k j) = some y)
    (act : Active p types s g g.log t a.toActivation) (r : FrameRest g c.tid a rest)
    (tags : Many p s g bm t a a.ctx a.frameWorld)
    (vals : Values p s g bm a.inst a.ctx t.regs t.curView t.effView) :
    Success p types env s g bm z c mmio ext limit := by
  obtain ⟨⟨cap,x⟩,take,tail⟩ := option_bind_some edge
  cases cap <;> try cases tail
  rename_i pr q mode
  cases q <;> try cases tail
  obtain ⟨_,test,bind⟩ := option_bind_some tail
  cases of_decide_eq_true (passed test)
  obtain ⟨_,tailW,hd,tl,op⟩ := extract_cap (a := a) (s := s) (g := g) (t := t) take tags
  cases hd with
  | other den flat linked _ =>
    obtain ⟨pid,key,live,atMode,wr⟩ := linked
    obtain ⟨nz,dyn⟩ := dynamic_id (h := s.heap) flat key
    obtain ⟨pe,hit,on⟩ := live.resolve_left nz
    have oldTable := (old.heap _ (packLogExt_refl _) old.history).loans
    have prior : g.globalWorld.lookup (.poolDead pid) = .empty := by
      by_cases eq : g.globalWorld.lookup (.poolDead pid) = .empty
      · exact eq
      obtain ⟨_,get,dead⟩ := oldTable.destroyed _ eq
      cases Option.some.inj (hit.symm.trans get)
      cases on.symm.trans dead
    rw [denoteFlatCap,key] at den
    change some (WorldPerm.poolCapPerm pid (.share .one)) = _ at den
    cases den
    obtain ⟨t₀,pre,oldT⟩ := PCM.op_assoc_right op r.frame
    obtain ⟨g₀,whole,oldG⟩ := PCM.op_assoc_right oldT old.separated.total
    have deadZero : g₀.lookup (.poolDead pid) = .empty :=
      (key_other oldG (by intro h; cases h)).symm.trans prior
    obtain ⟨gw,newG⟩ := add_key (v := .imm) deadZero
    obtain ⟨tw,newT,opG⟩ := PCM.op_assoc_left whole newG
    obtain ⟨fw,newF,opT⟩ := PCM.op_assoc_left pre newT
    have stable {z} (ne : z ≠ Key.poolCap pid) (ne' : z ≠ Key.poolDead pid) :
        gw.lookup z = g.globalWorld.lookup z :=
      (key_other newG ne').trans (key_other oldG ne).symm
    obtain ⟨change,total⟩ := kill_change oldTable.static pid
    have killed : (kill g.pools pid).find? pid = some {pe with alive := false} := by
      rw [kill_at hit,ite_eq_left rfl]
    have wx := Ctx.take_wf act.context take
    have ed := (EditOk.take take True.intro).trans (EditOk.bind wx bind True.intro)
    have lk : CapLinked p.wordWidth s.heap (kill g.pools pid) g.atoms a.inst t.curView (.poolDead pr) := by
      refine ⟨pid,_,key,killed,rfl,?_⟩
      intro rw
      rcases atMode with st | ⟨_,get,m⟩
      · exact False.elim (nz st.1)
      cases Option.some.inj (hit.symm.trans get)
      exact wr (m.symm.trans rw) pe hit
    refine authority_step (b' := kill g.pools pid) ver idx inv choice get expr old look edge (fun _ => rfl)
      r change (total.trans old.separated.pools) (prepared old (fun _ => kill_live))
      (fun _ _ _ _ _ _ => kill_live) (fun _ _ _ _ _ _ _ _ => kill_live) opT opG
      (kill_flow (a := a) hit on op newF oldG newG) ?_ ?_ ?_
      (stable (fun eq => nz (Key.poolCap.inj eq).symm) (by intro h; cases h))
      (fun _ x y => stable (x _) (y _)) ed.thread ?_ (fun _ _ _ _ _ _ => kill_live) ?_
    · intro l o
      exact (key_other newF (by intro h; cases h)).trans (key_other op (by intro h; cases h)).symm
    · intro k used
      by_cases eq : k = pid
      · subst k
        exact False.elim (used ((key_other newG (by intro h; cases h)).trans
          (WorldPerm.poolCap_one_exclusive _ oldG)))
      rw [stable (fun h => eq (Key.poolCap.inj h)) (by intro h; cases h)] at used
      rcases oldTable.authority k used with st | ⟨_,get,on⟩
      · exact .inl st
      exact .inr ⟨_,kill_at get pid,(ite_eq_right eq).trans on⟩
    · intro k used
      by_cases eq : k = pid
      · subst k; exact ⟨_,killed,rfl⟩
      rw [stable (by intro h; cases h) (fun h => eq (Key.poolDead.inj h))] at used
      obtain ⟨_,get,dead⟩ := oldTable.destroyed k used
      exact ⟨_,kill_at get pid,(ite_eq_right eq).trans dead⟩
    · intro tr back safe agree
      have token : CapVis p s.heap (kill g.pools pid) g.atoms g.log
          (OwnedEntry p s.heap (kill g.pools pid) g.atoms g.log) t.tid t.frameId t.curView a.inst
            (.poolDead pr) (WorldPerm.poolDeadPerm pid .imm) :=
        .flat (by rw [denoteFlatCap,key]; rfl) dyn lk True.intro
      have caps := tr.caps tr.owned tl.toCapListVis (safe.part (SoundnessPureGhost.Factor.right newF))
      have prod := SoundnessPureGhost.insert_cap (s := s) (g := {g with pools := kill g.pools pid}) (t := t) (a := a)
        wx bind token caps newF
      refine ⟨act.func,agree,ed.wf act.context,?_,?_,act.realizes,?_,prod,context_link prod,ed.stack act.stack⟩
      · unfold Ctx.val
        rw [ed.vs,ed.names]; exact act.valsClosed
      · rw [ed.names]
        intro k u cap
        rcases from_bind wx bind cap with rfl | prior
        · exact ((Bool.and_eq_true _ _).mp (act.capsClosed _ _ (Ctx.take_inv take).1)).1
        exact act.capsClosed _ _ (from_take take prior)
      unfold Ctx.val
      rw [ed.vs]
      intro k u val
      obtain ⟨_,reg,sat,vis⟩ := act.regsSat _ _ val
      exact ⟨_,reg,tr.carry.val back sat vis⟩
    intro s₁ g₁ f pools _ heap safe total
    have caps := f.capList f.live tl ⟨safe.part (SoundnessPureGhost.Factor.right newF),
      Prov.Factor.trans (SoundnessPureGhost.Factor.right newF) total⟩
    refine ⟨insert_cap wx bind (.other (by rw [denoteFlatCap,key]; rfl)
      (by rw [heap]; exact dyn) (by rw [heap,pools]; exact lk) True.intro) caps newF,?_⟩
    unfold Values Ctx.val
    rw [ed.vs]
    exact f.values (fun _ _ _ => by rw [pools]; exact kill_live) vals


private theorem create_pool {c : SchedChoice} {mmio ext limit j rest}
    (ver : verifyProg p = .ok ()) (idx : index p = some env)
    (inv : ProvInv p types env s g bm z)
    (choice : AdmissibleChoice p s c)
    (get : s.threads.find? c.tid = some t) (expr : t.expr = .step (.ghost (.poolNew r j mode)) next)
    (old : ConcGhost.Valid p types s env g)
    (look : g.threads.find? c.tid = some a)
    (edge : Verify.ghost env a.ctx (.poolNew r j mode) = some y)
    (act : Active p types s g g.log t a.toActivation) (fr : FrameRest g c.tid a rest)
    (tags : Many p s g bm t a a.ctx a.frameWorld)
    (vals : Values p s g bm a.inst a.ctx t.regs t.curView t.effView) :
    Success p types env s g bm z c mmio ext limit := by
  obtain ⟨x,make,bind⟩ := option_bind_some edge
  obtain ⟨fresh,eq⟩ := pool_fresh make
  subst x
  have wx := Ctx.fresh_wf act.context make
  have ed := EditOk.bind wx bind True.intro
  obtain ⟨pid,nz,far,ready,priorInst,entry,back⟩ := choose_pool old mode
  have table := (old.heap _ (packLogExt_refl _) old.history).loans
  obtain ⟨miss,change,total⟩ := born_change table.static nz far mode
  have free : g.globalWorld.lookup (.poolCap pid) = .empty := by
    by_cases zero : g.globalWorld.lookup (.poolCap pid) = .empty
    · exact zero
    obtain ⟨_,bad,_⟩ := (table.authority pid zero).resolve_left nz
    rw [miss] at bad; cases bad
  obtain ⟨gw,newG⟩ := add_key (v := .share .one) free
  obtain ⟨tw,newT,opG⟩ := PCM.op_assoc_left old.separated.total newG
  obtain ⟨fw,newF,opT⟩ := PCM.op_assoc_left fr.frame newT
  let m := a.inst.noms.pool.insert r pid
  let i := adopt a.inst m
  let pools := born g.pools mode pid
  have hit : pools.find? pid = some {mode} := SortedMap.find?_insert_same ..
  have edit : ThreadEdit a y i :=
    ⟨(ScopeStep.fresh make (InstStable.set_fresh a.inst pid fresh).keeps).trans (.same ed.vs ed.names),
      ed.joins,ed.loop,fun _ _ _ _ h => ⟨ed.old _ _ h id,rfl⟩⟩
  have ext : Extends a.ctx.names a.inst m := by
    constructor
    · intro k n mem find
      have ne : k ≠ r := by
        intro eq; subst k; rw [NomScope.freshNom,mem] at fresh; cases fresh
      exact (SortedMap.find?_insert_ne _ _ ne).trans find
    intro k n find
    by_cases eq : k = r
    · subst k; exact ⟨_,SortedMap.find?_insert_same ..⟩
    exact ⟨_,(SortedMap.find?_insert_ne _ _ eq).trans find⟩
  have nom : i.evalNom .pool r = some pid := SortedMap.find?_insert_same ..
  have dyn : i.evalPoolRef (.var r) ≠ some .static ∧ i.poolId (.var r) = some pid := by
    rw [Inst.poolId,Inst.evalPoolRef,nom]
    cases pid with
    | zero => exact False.elim (nz rfl)
    | succ n => exact ⟨(by intro h; cases h),rfl⟩
  have tok : Resource p s {g with pools} g.log t {a with inst := i}
      (.poolCap (.var r) (.share .one) mode) (.poolCapPerm pid (.share .one)) := by
    refine .flat ?_ (fun h => False.elim (dyn.1 h)) ⟨_,dyn.2,.inr ⟨_,hit,rfl⟩,
      .inr ⟨_,hit,rfl⟩,?_⟩ True.intro
    · change denoteFlatCap p.wordWidth i _ _ _ = _
      rw [denoteFlatCap,dyn.2]; rfl
    intro _ _ get
    cases Option.some.inj (hit.symm.trans get)
    exact fun _ => Nat.zero_le _
  refine authority_step ver idx inv choice get expr old look edge (fun _ => rfl) fr change
    (total.trans old.separated.pools) ready entry back opT opG (born_flow (a := a) miss newF newG)
    (fun _ _ => key_other newF (by intro h; cases h)) ?_ ?_
    (key_other newG (fun h => nz (Key.poolCap.inj h).symm))
    (fun _ ne _ => key_other newG (ne _)) edit ?_ priorInst ?_
  · intro k used
    by_cases eq : k = pid
    · subst k; exact .inr ⟨_,hit,rfl⟩
    rw [key_other newG (fun h => eq (Key.poolCap.inj h))] at used
    rcases table.authority k used with st | ⟨_,get,on⟩
    · exact .inl st
    exact .inr ⟨_,(SortedMap.find?_insert_ne _ _ eq).trans get,on⟩
  · intro k used
    rw [key_other newG (by intro h; cases h)] at used
    obtain ⟨_,get,dead⟩ := table.destroyed k used
    have ne : k ≠ pid := by
      intro eq; subst k; rw [miss] at get; cases get
    exact ⟨_,(SortedMap.find?_insert_ne _ _ ne).trans get,dead⟩
  · intro tr key safe agree
    have prev := ext.active (g := {g with pools}) (s := s) (t := t)
      (tr.carry.act act key (safe.part (SoundnessPureGhost.Factor.right newF)))
    have caps := SoundnessPureGhost.insert_cap wx bind tok prev.resources newF
    refine ⟨act.func,agree,ed.wf wx,?_,?_,prev.realizes,?_,caps,context_link caps,ed.stack prev.stack⟩
    · intro k v h
      unfold Ctx.val at h
      rw [ed.vs] at h
      rw [ed.names]
      exact pool_val_closed (act.valsClosed _ _ h)
    · intro k cap h
      rw [ed.names]
      rcases from_bind wx bind h with rfl | prior
      · exact (Bool.and_eq_true _ _).mpr ⟨NomScope.memNom_add_same _ _ _,rfl⟩
      exact pool_cap_closed (act.capsClosed _ _ prior)
    unfold Ctx.val
    rw [ed.vs]
    exact prev.regsSat
  intro s₁ g₁ f bp ba heap safe total
  have caps := f.capList f.live tags ⟨safe.part (SoundnessPureGhost.Factor.right newF),
    Prov.Factor.trans (SoundnessPureGhost.Factor.right newF) total⟩
  have more := extend_many ext (fun _ _ mem => act.capsClosed _ _ (Ctx.mem_liveCaps.mp mem)) caps
  have vs := f.values (show Backwards g.pools g₁.pools a.inst by rw [bp]; exact priorInst _ _ look) vals
  refine ⟨insert_cap (t := t) (a := {a with inst := i}) wx bind ?_ more newF,?_⟩
  · cases tok with
    | flat den sat linked =>
      exact .other den (by rw [heap]; exact sat) (by rw [bp,ba,heap]; exact linked) True.intro
  unfold Values Ctx.val
  rw [ed.vs]
  exact extend_values ext act vs


private theorem loan_step {c : SchedChoice} {mmio ext limit op ft rs sl}
    {ds : RegDep t.acqView} {fw tw rest keep}
    (ver : verifyProg p = .ok ()) (idx : index p = some env)
    (inv : ProvInv p types env s g bm z)
    (choice : AdmissibleChoice p s c)
    (get : s.threads.find? c.tid = some t) (expr : t.expr = .step (.ghost op) next)
    (old : ConcGhost.Valid p types s env g)
    (look : g.threads.find? c.tid = some a) (ty : types.get t.funcId = some ft)
    (edge : Verify.ghost env a.ctx op = some y)
    (runOp : Conc.ghost p.wordWidth ft s {t with expr := next} op =
      some ({s with heap := {s.heap with sliceInit := sl}},schedule t next rs t.curView t.acqView ds ⟨t.storeView,t.storeBound⟩,.ghost))
    (bound : ∀ k v, SortedMap.find? sl k = some v → v.le s.heap.maxView)
    (r : FrameRest g c.tid a rest)
    (sh : Shift g.pools b') (flow : Flow g b' gw a.frameWorld fw)
    (tr : Transfer p s.heap s.heap g.pools b' g.atoms g.atoms g.log keep) (safe : keep rest)
    (opT : PCM.op fw rest = some tw) (opG : PCM.op tw pw = some gw) (total : b'.totalWorld = some pw)
    (heap : ConcHeapSat p s g.log b' g.atoms gw)
    (edit : ThreadEdit a y a.inst)
    (active : ActivationWf p types s.heap g.log b' g.atoms t.tid t.frameId t.funcId rs
      t.curView (fun j => t.curView.join (ds.get j)) t.hwStack {a.toActivation with ctx := y,frameWorld := fw})
    (ex : Exchange s.heap g.pools b' a.frameWorld fw t.curView)
    (actor : ∀ {s₁ g₁}, Carry p s s₁ g g₁ keep → g₁.pools = b' → g₁.atoms = g.atoms →
      s₁.heap = {s.heap with sliceInit := sl} → Prov.Factor fw g₁.globalWorld →
      TagCapListLive p s₁ g₁ bm t.tid t.frameId t.curView a.inst (y.liveCaps.map Prod.snd) fw ∧
        Values p s₁ g₁ bm a.inst y rs t.curView (fun j => t.curView.join (ds.get j))) :
    Success p types env s g bm z c mmio ext limit := by
  obtain ⟨_,done,_⟩ := selected choice get
  have thread := (thread_at old (packLogExt_refl g.log) get look).2.2.1
  have body := thread.body
  unfold ThreadBodyWf at body
  rw [done] at body
  obtain ⟨_,_,_,_,_,_,prior⟩ := body
  obtain ⟨th,prod,changeTh⟩ := r.change fw tw opT
  have views := thread.views
  have after : Exchange s.heap g.pools b' a.threadWorld th t.curView := by
    obtain ⟨_,saved,fr⟩ := option_bind_some prior
    rw [worldProduct,saved] at prod
    exact ex.extend fr prod views.readable.toWorldVisible
  let a' := {a with ctx := y,frameWorld := fw,threadWorld := th}
  let u := schedule t next rs t.curView t.acqView ds ⟨t.storeView,t.storeBound⟩
  have copy := record_only (p := p) (h := s.heap) (b := b') (atoms := g.atoms) (log := g.log) sl
  refine commit (stores := ⟨t.storeView,t.storeBound⟩) (h' := {s.heap with sliceInit := sl}) (rs := rs) (cur := t.curView) (ac := t.acqView)
    (ds := ds) (ev := .ghost) (tw := tw) (pw := pw) (gw := gw)
    ver idx inv choice get expr old look ty edge flow rfl .ghost runOp r (record_transfer sl tr) safe
    (prepared old (fun _ => sh.prior)) (fun _ _ _ => id)
    (View.refl _) (View.refl _) (View.refl _) edit
    (copy.carry.act active (fun _ _ _ => id) True.intro)
    ⟨views.release,views.current,views.acquire,seen_bytes (h := s.heap) after.seen heap.consistent⟩ prod
    (record_heap heap bound) ⟨changeTh a' rfl,total,opG⟩ ?_
    (fun _ _ _ _ _ _ => sh.prior) actor
    (fun _ eq => ⟨.keep,rfl,.keep (by rw [eq]) (by rw [eq]),
      image_keep inv (fun _ _ h => h)⟩)
  intro k obj msg found mem sameObj
  rcases old.atomicWitness _ _ _ found mem sameObj with ⟨j,v,bg,d,hv,hg,slot,ts,rel⟩ |
      ⟨pid,pe,e,d,key,member,slot,ts,rel⟩
  · by_cases eq : j = c.tid
    · subst j
      rw [get] at hv; cases hv
      rw [look] at hg; cases hg
      rcases after.out _ _ _ slot with ⟨_,hit⟩ | ⟨_,_,_,_,hit,m,atE,le⟩
      · exact .inl ⟨_,u,a',_,SortedMap.find?_insert_same ..,revise_same (tw := tw) (gw := gw) look,
          hit,ts,rel⟩
      exact .inr ⟨_,_,_,_,hit,m,atE,View.trans ts le,View.trans rel le⟩
    exact .inl ⟨j,v,bg,d,(SortedMap.find?_insert_ne _ _ eq).trans hv,
      (revise_ne (tw := tw) (gw := gw) eq).trans hg,slot,ts,rel⟩
  rcases after.back _ _ _ key member with ⟨_,hit,m⟩ | ⟨sub,le⟩
  · exact .inr ⟨_,_,_,_,hit,m,slot,ts,rel⟩
  obtain ⟨_,hit⟩ := atomic_part sub slot
  exact .inl ⟨_,u,a',_,SortedMap.find?_insert_same ..,revise_same (tw := tw) (gw := gw) look,
    hit,View.trans ts le,View.trans rel le⟩

variable {pid tid frame : Nat} {pe : PoolEntry} {v : View} {cov : Loc → Nat → Prop}

private theorem range_reader {r u ex} (idx : index p = some env) (pk : packsOK env = true)
    (vis : TagRangeLive p s g bm tid frame v ex cov r u w) (j f) :
    TagRangeLive p s g bm j f v ex cov r u w := by
  apply TagRangeWith.rec (tid := tid) (frameId := frame)
    (motive_1 := fun i c x _ => c.packable = true → TagCapLive p s g bm j f v i c x)
    (motive_2 := fun i cs x _ => (∀ c ∈ cs, CapTy.packable c = true) →
      TagCapListLive p s g bm j f v i cs x)
    (motive_3 := fun ex cov r u x _ => TagRangeLive p s g bm j f v ex cov r u x)
    (motive_4 := fun cov pe r u es x _ =>
      TagRoOwnedRange p s g bm (EntryValProv p s g bm) j f v cov pe r u es x)
    (motive_5 := fun ex cov l o ps fs x _ =>
      TagFieldsWith p s g bm (EntryValProv p s g bm) j f v ex cov l o ps fs x)
    (motive_6 := fun ex cov l o u x _ => TagElemLive p s g bm j f v ex cov l o u x)
    (fun d sat cl br b pl ok => .tag ((denoteFlatCap_packable_indep ok).trans d) sat cl br b pl)
    (fun d sat cl nr ok => .other ((denoteFlatCap_packable_indep ok).trans d) sat cl nr)
    (fun sp copy rw _ ers _ => .memCopy sp copy rw ers)
    (fun sp lin _ op ers _ => .memOwn sp lin ers op)
    (fun den id get mode sp copy _ seen disj elems ok =>
      .reclaimCopy ((denoteFlatCap_packable_indep ok).trans den) id get mode sp copy elems seen disj)
    (fun den id get mode sp lin _ seen world rr ok =>
      .reclaimOwn ((denoteFlatCap_packable_indep ok).trans den) id get mode sp lin rr seen world)
    (fun ref sat lin _ own a caps _ => .pack ref sat lin (caps (hidden_ok (h := s.heap) idx pk sat)) own a)
    (fun _ => .nil)
    (fun _ _ op hd tl ok => .cons (hd (ok _ (.head _))) (tl (fun _ m => ok _ (.tail _ m))) op)
    .nil (fun sz pos _ _ op e rs => .cons sz pos e rs op) .nil
    (fun sz pos mem er iv _ _ op e rs => .cons sz pos mem er iv e rs op)
    .nil (fun res _ _ op e fs => .cons res e fs op) .bits
    (fun b get sat dom exactEq disc count sb rb tags fac own a _ caps =>
      .pack b get sat dom exactEq disc count sb rb tags fac own a (caps (hidden_ok (h := s.heap) idx pk sat)))
    (fun d ar b pl disc arm discPl _ fs => .data d ar b pl disc arm discPl fs)
    vis

private theorem freeze_range {r u}
    (vis : TagRangeLive p s g bm tid frame v true cov r u w) :
    ∃ es : List RoOwnedElem, (∀ e ∈ es, e.range.lo < e.range.hi ∧ e.initView = v) ∧
      ∀ pe : PoolEntry, (∀ e ∈ es, e ∈ pe.roOwned) →
        TagRoOwnedRange p s g bm (EntryValProv p s g bm) tid frame v cov pe r u es w := by
  apply TagRangeWith.rec
    (motive_1 := fun _ _ _ _ => True) (motive_2 := fun _ _ _ _ => True)
    (motive_3 := fun ex cov r u w _ => ex = true →
      ∃ es : List RoOwnedElem, (∀ e ∈ es, e.range.lo < e.range.hi ∧ e.initView = v) ∧
        ∀ pe : PoolEntry, (∀ e ∈ es, e ∈ pe.roOwned) →
          TagRoOwnedRange p s g bm (EntryValProv p s g bm) tid frame v cov pe r u es w)
    (motive_4 := fun _ _ _ _ _ _ _ => True) (motive_5 := fun _ _ _ _ _ _ _ _ => True)
    (motive_6 := fun _ _ _ _ _ _ _ => True)
    _ _ _ _ _ _ _ _ _ (fun _ => ⟨[],(fun _ m => nomatch m),fun _ _ => .nil⟩) _
    _ _ _ _ _ _ _ vis rfl
  all_goals try (intros; exact True.intro)
  intro ex cov l off hi u sz x y z size pos elem _ op _ ih eq
  subst ex
  obtain ⟨es,ok,rr⟩ := ih rfl
  refine ⟨⟨⟨l,off,off+sz⟩,x,v⟩ :: es,?_,?_⟩
  · intro e m
    cases m with
    | head => exact ⟨Nat.lt_add_of_pos_right pos,rfl⟩
    | tail _ mem => exact ok e mem
  intro pe sub
  exact .cons size pos (sub _ (.head _)) rfl (View.refl _) elem
    (rr pe (fun _ m => sub _ (.tail _ m))) op

private def Delivered {rest tail x y cap}
    (bm : Placement.ByteMap) (out : Delivery p s g b t a rest tail x y cap) :=
  ∀ {s₁ g₁}, Carry p s s₁ g g₁ (fun w => SoundnessPureGhost.Factor w out.base) →
    g₁.pools = b → g₁.atoms = g.atoms → s₁.heap = s.heap → Prov.Factor y g₁.globalWorld →
      One p s₁ g₁ bm t a cap y

private theorem delivered_flat {rest tail x y cap}
    (out : Delivery p s g b t a rest tail x y cap)
    (ok : match cap with
        | .mem _ _ _ _ (.read _) | .reclaim _ _ _ _ _ (.read _)
        | .tagTok _ _ _ _ _ _ _ (.read _) | .packCap .. => False
        | _ => True) : Delivered bm out := by
  intro s₁ g₁ _ pools atoms heap _
  have src := out.out
  cases src with
  | flat den sat linked =>
    exact .other den (by rw [heap]; exact sat) (by rw [heap,pools,atoms]; exact linked) (by
      cases cap <;> first | exact ok | (cases ‹MemPerm› <;> exact ok))
  | _ => cases ok


private theorem deliver_cap {c : SchedChoice} {mmio ext limit op rest tail src dst k j xw yw}
    (ver : verifyProg p = .ok ()) (idx : index p = some env)
    (inv : ProvInv p types env s g bm z)
    (choice : AdmissibleChoice p s c)
    (get : s.threads.find? c.tid = some t) (expr : t.expr = .step (.ghost op) next)
    (old : ConcGhost.Valid p types s env g)
    (look : g.threads.find? c.tid = some a) (edge : Verify.ghost env a.ctx op = some y)
    (act : Active p types s g g.log t a.toActivation) (fr : FrameRest g c.tid a rest)
    (runOp : ∀ ft, Conc.ghost p.wordWidth ft s {t with expr := next} op = some (s,{t with expr := next},.ghost))
    (take : a.ctx.take k = some (src,x)) (bind : x.bindC j dst = some y)
    (inOk : ordinary src) (outOk : ordinary dst)
    (closed : dst.closedIn a.ctx.names = true)
    (head : PCM.op xw tail = some a.frameWorld) (tl : Many p s g bm t a x tail)
    (out : Delivery p s g b t a rest tail xw yw dst)
    (hd : Delivered bm out) (vals : Values p s g bm a.inst a.ctx t.regs t.curView t.effView) :
    Success p types env s g bm z c mmio ext limit := by
  obtain ⟨_,done,_⟩ := selected choice get
  have seen := (frame_seen old get look done).1
  have body := (thread_at old (packLogExt_refl _) get look).2.2.1.body
  unfold ThreadBodyWf at body
  rw [done] at body
  obtain ⟨_,_,⟨ft,find,trace,_⟩,_⟩ := body
  rw [expr] at trace
  obtain ⟨_,edge',agree,_⟩ := trace.step_inv
  cases Option.some.inj (edge'.symm.trans edge)
  have wx := Ctx.take_wf act.context take
  have ed := (EditOk.take take inOk).trans (EditOk.bind wx bind outOk)
  have caps := SoundnessPureGhost.insert_cap (s := s) (g := {g with pools := b}) (t := t) (a := a)
    wx bind out.out (out.tr.caps out.tr.owned tl.toCapListVis out.kept) out.head
  refine loan_step (rs := t.regs) (sl := s.heap.sliceInit) (ds := t.deps)
    ver idx inv choice get expr old look find edge (runOp ft) out.heap.sliceInitBound fr out.shift out.flow out.tr
    out.safe out.thread out.globalOp out.total out.heap ed.thread
    ⟨act.func,⟨_,find,agree⟩,ed.wf act.context,?_,?_,act.realizes,?_,caps,context_link caps,ed.stack act.stack⟩
    (out.ex.extend head out.head seen) ?_
  · unfold Ctx.val
    rw [ed.vs,ed.names]; exact act.valsClosed
  · rw [ed.names]
    intro i u cap
    rcases from_bind wx bind cap with rfl | prior
    · exact closed
    exact act.capsClosed _ _ (from_take take prior)
  · unfold Ctx.val
    rw [ed.vs]
    intro i u val
    obtain ⟨_,reg,sat,vis⟩ := act.regsSat _ _ val
    exact ⟨_,reg,out.tr.carry.val (fun _ _ _ => out.shift.prior) sat vis⟩
  intro s₁ g₁ f pools atoms heap total
  have pair : Prov.Factor _ _ := Prov.Factor.trans (SoundnessPureGhost.Factor.right out.head) total
  refine ⟨insert_cap wx bind (hd f pools atoms heap (Prov.Factor.trans ⟨_,out.head⟩ total))
    (f.capList f.live tl ⟨out.kept,pair⟩) out.head,?_⟩
  unfold Values Ctx.val
  rw [ed.vs]
  exact f.values (by rw [pools]; exact fun _ _ _ => out.shift.prior) vals


private theorem lend_uninit {c : SchedChoice} {mmio ext limit pc k j rest}
    (ver : verifyProg p = .ok ()) (idx : index p = some env)
    (inv : ProvInv p types env s g bm z)
    (choice : AdmissibleChoice p s c)
    (get : s.threads.find? c.tid = some t) (expr : t.expr = .step (.ghost (.reclaimUninit pc k j)) next)
    (old : ConcGhost.Valid p types s env g)
    (look : g.threads.find? c.tid = some a)
    (edge : Verify.ghost env a.ctx (.reclaimUninit pc k j) = some y)
    (act : Active p types s g g.log t a.toActivation) (fr : FrameRest g c.tid a rest)
    (tags : Many p s g bm t a a.ctx a.frameWorld)
    (vals : Values p s g bm a.inst a.ctx t.regs t.curView t.effView) :
    Success p types env s g bm z c mmio ext limit := by
  obtain ⟨cap,auth,tail⟩ := option_bind_some edge
  cases cap <;> try cases tail
  rename_i pr perm mode
  cases perm <;> cases mode <;> try cases tail
  obtain ⟨⟨cap,x⟩,take,tail⟩ := option_bind_some tail
  cases cap <;> try cases tail
  rename_i ty cell l u perm
  cases perm <;> try cases tail
  obtain ⟨_,test,bind⟩ := option_bind_some tail
  cases of_decide_eq_true (passed test)
  obtain ⟨pid,pe,_,key,dyn,hit,rw,on,held⟩ := pool_auth act auth
  obtain ⟨_,_,hd,tl,op⟩ := extract_cap (s := s) (g := g) (t := t) (a := a) take tags
  cases hd with
  | other den sat =>
    obtain ⟨⟨loc,lo,hi⟩,_,br,_,live,_⟩ := sat
    cases Option.some.inj ((uninit_world br).symm.trans den)
    have seen := (frame_seen old get look (selected choice get).2.1).1
    have read := (WorldVisible.factor op seen).1
    obtain ⟨_,⟨out⟩,_⟩ := deliver_rw (t := t) (m := .uninit) (slices := []) old fr hit rw on held key dyn
      br live op (.inl rfl) (byte_seen read (.inr rfl))
      ⟨.nil,(fun _ m => nomatch m),(fun _ m => nomatch m),fun _ _ _ m => nomatch m⟩
    refine deliver_cap ver idx inv choice get expr old look edge act fr (fun _ => rfl) take bind
      True.intro True.intro ?_ op tl out (delivered_flat out True.intro) vals
    have cl := act.capsClosed _ _ (Ctx.take_inv take).1
    have pc := act.capsClosed _ _ auth
    simp only [CapTy.closedIn,Bool.and_eq_true] at pc cl ⊢
    exact ⟨⟨⟨pc.1,cl.1.1⟩,cl.1.2⟩,cl.2⟩


private theorem redeem_step {c : SchedChoice} {mmio ext limit d k j rest}
    (ver : verifyProg p = .ok ()) (idx : index p = some env)
    (inv : ProvInv p types env s g bm z)
    (choice : AdmissibleChoice p s c)
    (get : s.threads.find? c.tid = some t) (expr : t.expr = .step (.ghost (.redeem d k j)) next)
    (old : ConcGhost.Valid p types s env g)
    (look : g.threads.find? c.tid = some a)
    (edge : Verify.ghost env a.ctx (.redeem d k j) = some y)
    (act : Active p types s g g.log t a.toActivation) (fr : FrameRest g c.tid a rest)
    (tags : Many p s g bm t a a.ctx a.frameWorld)
    (vals : Values p s g bm a.inst a.ctx t.regs t.curView t.effView) :
    Success p types env s g bm z c mmio ext limit := by
  obtain ⟨⟨cap,x⟩,take,tail⟩ := option_bind_some edge
  cases cap <;> try cases tail
  rename_i pr ty cell l z m
  obtain ⟨_,test,bind⟩ := option_bind_some tail
  have dead := of_decide_eq_true (passed test)
  obtain ⟨pid,pe,key,hit,off,wr⟩ := act.linked _ _ (from_take take dead)
  have auth := dead_auth act (from_take take dead) key
  have cl := act.capsClosed _ _ (Ctx.take_inv take).1
  have closed : CapTy.closedIn a.ctx.names (.mem ty cell l z m) = true := by
    simp only [CapTy.closedIn,Bool.and_eq_true] at cl ⊢
    exact ⟨⟨cl.1.1.2,cl.1.2⟩,cl.2⟩
  obtain ⟨w,tail,hd,tl,op⟩ := extract_cap (s := s) (g := g) (t := t) (a := a) take tags
  suffices ∃ b y, ∃ out : Delivery p s g b t a rest tail w y (.mem ty cell l z m), Delivered bm out by
    obtain ⟨_,_,out,tag⟩ := this
    exact deliver_cap ver idx inv choice get expr old look edge act fr (fun _ => rfl) take bind
      True.intro True.intro closed op tl out tag vals
  have heap := old.heap _ (packLogExt_refl _) old.history
  cases hd with
  | other den sat linked allowed =>
    cases m with
    | read => cases allowed
    | uninit =>
      obtain ⟨_,r,br,live⟩ := sat
      obtain ⟨_,_,_,_,key',found,_,br',lk⟩ := linked
      cases Option.some.inj (key.symm.trans key')
      cases Option.some.inj (hit.symm.trans found)
      cases Option.some.inj (br.symm.trans br')
      cases mode : pe.mode <;> rw [mode] at lk
      case ro => cases lk
      obtain ⟨rfl,seen⟩ := lk
      have ⟨_,_,_,le,_⟩ := live
      cases Option.some.inj ((issue (q := .uninit) key br le (fun _ => rfl)).symm.trans den)
      have bound := View.join_le (wr mode) (View.refl _)
      obtain ⟨_,_,⟨out⟩⟩ := refund_step old fr hit off auth op (fun _ bill => rw_return heap hit mode off br live
        ⟨fun _ a b => Nat.le_trans (seen _ a b) (bound _)⟩ bill)
      exact ⟨_,_,out,delivered_flat out True.intro⟩
  | reclaimCopy den key' found mode sp cp elems seen apart =>
    cases Option.some.inj (key.symm.trans key')
    cases Option.some.inj (hit.symm.trans found)
    obtain ⟨p,rfl,read⟩ := read_ticket key sp.1 den
    obtain ⟨_,_,out,mem,_⟩ := refund_result
      (P := fun y => PCM.op _ (WorldPerm.empty) = some y)
      old fr hit off auth op (fun _ bill =>
        ro_result (es := []) heap old.separated hit mode off seen (WorldVisible.empty _ _) (fun _ => rfl)
          ⟨rfl,.nil,(fun _ m => nomatch m),(fun _ m => nomatch m),fun _ h _ => apart _ h⟩ bill
          (fun _ _ _ mem _ tr => by
            cases Option.some.inj ((PCM.op_unit_right _).symm.trans mem)
            exact .copy sp cp read (tr.range tr.owned elems.toElemRangeVisible tr.unit)))
    cases Option.some.inj ((PCM.op_unit_right _).symm.trans mem)
    refine ⟨_,_,out,?_⟩
    intro s₁ g₁ f _ _ heap _
    exact .memCopy (by rw [heap]; exact sp) cp read
      ((f.range f.live elems f.unit).rebindCover idx (schema_ok idx ver) (fun _ l h _ => paid read l h))
  | reclaimOwn den key' found mode sp lin range seen wv =>
    cases Option.some.inj (key.symm.trans key')
    cases Option.some.inj (hit.symm.trans found)
    have rr := range.toRoOwnedRange
    cases Option.some.inj ((issue (q := .share .one) key sp.1 rr.order (fun _ => rfl)).symm.trans den)
    obtain ⟨_,_,out,mem,base⟩ := refund_result
      (P := fun y => PCM.op _ _ = some y)
      old fr hit off auth op (fun _ bill =>
        ro_result heap old.separated hit mode off seen wv
          (range_clear idx (packs_ok idx ver) rr.toElemRangeVisible) (peel_own (loan_prior heap.loans hit)
          mode rr) bill (fun _ _ _ mem part tr =>
            .own sp lin (tr.range tr.owned rr.toElemRangeVisible part) mem))
    refine ⟨_,_,out,?_⟩
    intro s₁ g₁ f _ _ heap total
    have inner := SoundnessPureGhost.Factor.right mem
    have held := inner.trans (SoundnessPureGhost.Factor.trans ⟨_,out.head⟩
        (SoundnessPureGhost.Factor.trans ⟨_,out.thread⟩ ⟨_,out.globalOp⟩))
    rw [← base] at held
    exact .memOwn (by rw [heap]; exact sp) lin
      ((f.range f.live range.toRange ⟨held,Prov.Factor.trans inner total⟩).rebindCover idx (schema_ok idx ver)
        (fun _ l h _ => paid (i := a.inst) full_world l h)) mem

/-- The issued ticket and the returned pointer refer to the same deposit.
The pointer keeps the inner world as a factor of the owner's pool. -/
private def Sent (p : Prog) (s : ConcState) (g : ConcGhost) (bm : Placement.ByteMap)
    (t : ThreadState) (a : ThreadGhost) (rest tail x : WorldPerm) (pid : Nat)
    (r : ByteRange) (u : ElemTy Nat) (cap : C) :=
  ∃ b y, ∃ out : Delivery p s g b t a rest tail x y cap,
    PoolPtrBacked p s.heap b g.atoms g.log pid r u t.curView ∧ Delivered bm out ∧
    ∃ inner, SoundnessPureGhost.Factor inner out.base ∧ PoolInner b pid inner ∧
      WorldVisible s.heap inner t.curView ∧ RangeVisible s.heap r (poolView b pid t.curView) ∧
      TagRangeLive p s g bm 0 0 (poolView b pid t.curView) false (PoolByteIn s.heap.raw b pid) r u inner

private theorem sent {rest tail x y cap r u inner}
    (idx : index p = some env) (ver : verifyProg p = .ok ())
    (out : Delivery p s g b t a rest tail x y cap)
    (back : PoolPtrBacked p s.heap b g.atoms g.log pid r u t.curView)
    (elems : TagRangeLive p s g bm t.tid t.frameId t.curView false cov r u inner)
    (kept : SoundnessPureGhost.Factor inner out.base)
    (find : b.find? pid = some pe) (up : pe.alive = true)
    (fac : PoolInner b pid inner) (wv : WorldVisible s.heap inner t.curView) (hd : Delivered bm out) :
    Sent p s g bm t a rest tail x pid r u cap := by
  have info := back.dynamic _ find up
  have bounds : t.curView.le (poolView b pid t.curView) ∧
      RangeVisible s.heap r (poolView b pid t.curView) := by
    unfold poolView
    split
    · rename_i eq
      exact ⟨View.refl _,(back.static (Nat.beq_eq.mp eq)).2.2⟩
    rw [find]
    dsimp only
    cases mode : pe.mode <;> rw [mode] at info
    · exact ⟨View.right _ _,info.2.2.2⟩
    exact ⟨View.refl _,info.2.2⟩
  refine ⟨_,_,out,back,hd,_,kept,fac,wv,bounds.2,?_⟩
  apply TagRangeWith.mono_view _ bounds.1 (fun _ _ _ h a => a.mono_view h)
  apply (range_reader idx (packs_ok idx ver) elems 0 0).rebindCover idx (schema_ok idx ver)
  intro k lo hi _
  refine .inr ⟨_,find,up,?_⟩
  cases mode : pe.mode <;> rw [mode] at info
  · exact info.1 k lo hi
  exact info.2.1 k lo hi

private theorem ro_send {rest tail pr c l z n ty sync q}
    (ver : verifyProg p = .ok ()) (idx : index p = some env) (pk : packsOK env = true)
    (old : ConcGhost.Valid p types s env g) (fr : FrameRest g tid a rest)
    (get : g.pools.find? pid = some pe) (mode : pe.mode = .ro sync) (up : pe.alive = true)
    (auth : a.frameWorld.lookup (.poolCap pid) ≠ .empty)
    (key : a.inst.poolId pr = some pid) (dyn : a.inst.evalPoolRef pr = some (.var n))
    (src : One p s g bm t a (.mem ty c l z (.read q)) w)
    (head : PCM.op w tail = some a.frameWorld)
    (frameVis : WorldVisible s.heap a.frameWorld t.curView) (max : t.curView.le s.heap.maxView) :
    ∃ r u, Span p s.heap.raw a.inst ty c l z r u ∧
      Sent p s g bm t a rest tail w pid r u (.reclaim pr ty c l z (.read q)) := by
  cases src with
  | other _ bad => cases bad
  | memCopy sp copy read elems =>
    obtain ⟨m,rd,eval,rfl⟩ := read_rep read
    obtain ⟨_,out,_,⟨e,find,ro,on,_,apart⟩,frozen,back⟩ :=
      ro_result_deposit (es := []) idx pk old fr get mode up auth key dyn sp elems.toElemRangeVisible
        (fun _ => rfl) head frameVis max rd eval ⟨rfl,.nil,fun _ m => nomatch m⟩ (PCM.op_unit_right _)
        (fun _ _ tr hit ro _ apart _ seen _ den =>
          .reclaimCopy den key hit ro sp copy (tr.range tr.owned elems.toElemRangeVisible tr.unit) seen (apart rfl))
    refine ⟨_,_,sp,sent idx ver out back elems ⟨_,PCM.op_unit_left _⟩ find on
      (.inr ⟨_,find,on,by rw [ro]; exact frozen⟩) (WorldVisible.empty _ _) ?_⟩
    intro s₁ g₁ f pools _ heap total
    have lookup := (congrArg (fun b : PoolTable => b.find? _) pools).trans find
    have den := issue (p := p) (tid := t.tid) (frame := t.frameId) (ty := ty) (m := .read q) key sp.1 elems.ordered eval
    have seen := byte_seen (WorldVisible.factor head frameVis).1 (.inl rd)
    refine .reclaimCopy den key lookup ro (by rw [heap]; exact sp) copy ?_ (by rw [heap]; exact seen) (apart rfl)
    apply (f.range f.live elems f.unit).rebindCover idx (schema_ok idx ver)
    intro k lo hi _
    exact f.outer total den key lookup ro sp.1 k lo hi
  | memOwn sp lin elems combine =>
    obtain ⟨es,ok,rr⟩ := freeze_range elems
    have range := (rr {mode := .ro sync,roOwned := es} (fun _ => id)).toRoOwnedRange
    have cold : Cold _ (.share .one) t.curView es _ :=
      ⟨range.worldProduct,range.pairwise.imp (fun h => Or.inr h),fun e mem => by
        obtain ⟨_,loc,lo,hi,_⟩ := range.bounds e mem
        exact ⟨rfl,loc,lo,(ok e mem).1,hi,(ok e mem).2⟩⟩
    obtain ⟨_,out,base,⟨e,find,ro,on,sub,_⟩,frozen,back⟩ :=
      ro_result_deposit idx pk old fr get mode up auth key dyn sp elems.weaken_exact.toElemRangeVisible
        (fun cp => by cases cp.symm.trans lin) head frameVis max rfl (fun _ => rfl) cold combine
        (fun _ e tr hit ro sub _ keep seen wv den =>
          .reclaimOwn den key hit ro sp lin (freeze_transfer tr (rr e sub).toRoOwnedRange keep) seen wv)
    have hidden := (SoundnessPureGhost.Factor.right combine).trans
      (SoundnessPureGhost.Factor.trans ⟨_,head⟩ (SoundnessPureGhost.Factor.trans ⟨_,fr.frame⟩ ⟨_,old.separated.total⟩))
    rw [← base] at hidden
    refine ⟨_,_,sp,sent idx ver out back elems.weaken_exact hidden find on
      (.inr ⟨_,find,on,by rw [ro]; exact frozen⟩)
      (WorldVisible.factor combine (WorldVisible.factor head frameVis).1).2 ?_⟩
    intro s₁ g₁ f pools _ heap total
    have lookup := (congrArg (fun b : PoolTable => b.find? _) pools).trans find
    have den := issue (p := p) (tid := t.tid) (frame := t.frameId) (ty := ty) (m := .read (.share .one))
      key sp.1 elems.ordered (fun _ => rfl)
    obtain ⟨bytes,wv⟩ := WorldVisible.factor combine (WorldVisible.factor head frameVis).1
    refine .reclaimOwn (elems := es) den key lookup ro (by rw [heap]; exact sp) lin ?_
      (by rw [heap]; exact byte_seen bytes (.inl rfl)) (by rw [heap]; exact wv)
    apply (f.ownedRange f.live (rr e sub) hidden lookup sub).rebindCover idx (schema_ok idx ver)
    intro k lo hi _
    exact f.outer total den key lookup ro sp.1 k lo hi

private theorem finish_deposit {c : SchedChoice} {mmio ext limit rest tail xw pc ptr dst k j cap}
    {pr ty cell l stopPos m r u n ctx}
    (ver : verifyProg p = .ok ()) (idx : index p = some env)
    (inv : ProvInv p types env s g bm z)
    (choice : AdmissibleChoice p s c)
    (get : s.threads.find? c.tid = some t)
    (expr : t.expr = .step (.ghost (.deposit dst pc ptr k j)) next)
    (old : ConcGhost.Valid p types s env g)
    (look : g.threads.find? c.tid = some a)
    (edge : Verify.ghost env a.ctx (.deposit dst pc ptr k j) = some y)
    (act : Active p types s g g.log t a.toActivation) (fr : FrameRest g c.tid a rest)
    (key : a.inst.poolId pr = some pid) (dyn : a.inst.evalPoolRef pr = some (.var n))
    (pool : a.ctx.names.closedPoolRef pr = true)
    (take : a.ctx.take k = some (.mem ty cell l stopPos m,x))
    (source : x.val ptr = some (.ptr ty (.cell cell) l stopPos))
    (bindV : x.bindV dst (.ptr ty (.pool pr) l stopPos) = some ctx)
    (bind : ctx.bindC j cap = some y) (ord : ordinary cap) (closed : cap.closedIn a.ctx.names = true)
    (sp : Span p s.heap.raw a.inst ty cell l stopPos r u)
    (head : PCM.op xw tail = some a.frameWorld) (tl : Many p s g bm t a x tail)
    (res : Sent p s g bm t a rest tail xw pid r u cap)
    (vals : Values p s g bm a.inst a.ctx t.regs t.curView t.effView) :
    Success p types env s g bm z c mmio ext limit := by
  obtain ⟨b,_,out,back,hd,inner,held,fac,wv,rv,elems⟩ := res
  obtain ⟨_,done,_⟩ := selected choice get
  obtain ⟨seen,max⟩ := frame_seen old get look done
  have body := (thread_at old (packLogExt_refl _) get look).2.2.1.body
  unfold ThreadBodyWf at body
  rw [done] at body
  obtain ⟨_,_,⟨ft,find,trace,_⟩,_⟩ := body
  rw [expr] at trace
  obtain ⟨_,edge',agree,_⟩ := trace.step_inv
  cases Option.some.inj (edge'.symm.trans edge)
  have cut := EditOk.take take True.intro
  unfold Ctx.val at source
  rw [cut.vs] at source
  obtain ⟨both,ends⟩ := (Bool.and_eq_true _ _).mp (act.valsClosed _ _ source)
  have valid : ValTy.closedIn a.ctx.names (.ptr ty (.pool pr) l stopPos) = true :=
    (Bool.and_eq_true _ _).mpr ⟨(Bool.and_eq_true _ _).mpr ⟨((Bool.and_eq_true _ _).mp both).1,pool⟩,ends⟩
  have wx := cut.wf act.context
  have wc := Ctx.bindV_wf wx bindV (by rw [cut.names]; exact valid)
  have ed := EditOk.bind wc bind ord
  obtain ⟨_,_,vEq⟩ := option_bind_some bindV
  cases vEq
  have caps := SoundnessPureGhost.insert_cap (s := s) (g := {g with pools := b}) (t := t) (a := a)
    wc bind out.out (out.tr.caps out.tr.owned tl.toCapListVis out.kept) out.head
  obtain ⟨value,reg,sat,_⟩ := act.regsSat _ _ source
  cases value <;> try contradiction
  rename_i loc off _
  obtain ⟨blk,stop,al,sz,hit,owner,left,right,geom⟩ := sat
  obtain ⟨cellId,low,high⟩ := byteRange_inv sp.1
  have cellEq : a.inst.evalNom .cell cell = some loc := by rw [← found_loc hit]; exact owner
  cases Option.some.inj (cellId.symm.trans cellEq)
  cases Option.some.inj (low.symm.trans left)
  cases Option.some.inj (high.symm.trans right)
  let ds := t.deps.set dst (t.deps.get ptr) (t.deps.get_le ptr)
  have edit : ThreadEdit a y a.inst :=
    ⟨(ScopeStep.same cut.vs cut.names).trans ((ScopeStep.bind bindV).trans (.same ed.vs ed.names)),
      ed.joins.trans cut.joins,ed.loop.trans cut.loop,
      fun _ _ _ _ h => ⟨cut.old _ _ (ed.old _ _ h id) id,rfl⟩⟩
  refine loan_step (rs := t.regs.insert dst (.ptr r.loc r.lo)) (sl := s.heap.sliceInit) (ds := ds)
    ver idx inv choice get expr old look find edge ?_ out.heap.sliceInitBound fr out.shift out.flow out.tr out.safe out.thread
    out.globalOp out.total out.heap edit
    ⟨act.func,⟨_,find,agree⟩,ed.wf wc,?_,?_,act.realizes,?_,caps,context_link caps,
      ed.stack (cut.stack act.stack)⟩ (out.ex.extend head out.head seen) ?_
  · have read : ThreadState.ptr {t with expr := next} ptr = some (r.loc,r.lo) := by
      change t.ptr _ = _
      rw [ThreadState.ptr,reg]; rfl
    rw [Conc.ghost,read,Option.bind_eq_bind,Option.bind_some]
    dsimp only
    rw [cast_move reg]
    rfl
  · intro j v val
    unfold Ctx.val at val
    rw [ed.vs] at val
    rw [ed.names]
    change ValTy.closedIn x.names v = _
    rw [cut.names]
    by_cases eq : j = dst
    · subst j; cases Option.some.inj ((Ctx.bindV_val_same bindV).symm.trans val); exact valid
    have prior := (Ctx.bindV_val_ne bindV eq).symm.trans val
    unfold Ctx.val at prior
    rw [cut.vs] at prior
    exact act.valsClosed _ _ prior
  · intro j v h
    rw [ed.names]
    change CapTy.closedIn x.names v = _
    rw [cut.names]
    rcases from_bind wc bind h with rfl | prior
    · exact closed
    exact act.capsClosed _ _ (from_take take prior)
  · intro j v val
    unfold Ctx.val at val
    rw [ed.vs] at val
    by_cases eq : j = dst
    · subst j
      cases Option.some.inj ((Ctx.bindV_val_same bindV).symm.trans val)
      refine ⟨_,SortedMap.find?_insert_same ..,⟨_,_,_,_,hit,?_,low,high,geom⟩,
        _,_,_,key,low,high,sp.2.1,fun _ => back⟩
      change (match a.inst.evalPoolRef pr with
        | some .static => blk.isStatic = true | some (.var _) => True | none => False)
      rw [dyn]; trivial
    have prior := (Ctx.bindV_val_ne bindV eq).symm.trans val
    unfold Ctx.val at prior
    rw [cut.vs] at prior
    obtain ⟨_,get,sat,vis⟩ := act.regsSat _ _ prior
    refine ⟨_,(SortedMap.find?_insert_ne _ _ eq).trans get,?_⟩
    dsimp only [ds]
    rw [dep_ne _ eq]
    exact out.tr.carry.val (fun _ _ _ => out.shift.prior) sat vis
  intro s₁ g₁ f pools atoms heap total
  have pair := Prov.Factor.trans (SoundnessPureGhost.Factor.right out.head) total
  refine ⟨insert_cap (t := t) (a := a) wc bind (hd f pools atoms heap (Prov.Factor.trans ⟨_,out.head⟩ total))
    (f.capList f.live tl ⟨out.kept,pair⟩) out.head,?_⟩
  intro j v raw val look
  unfold Ctx.val at val
  rw [ed.vs] at val
  by_cases eq : j = dst
  · subst j
    cases Option.some.inj ((Ctx.bindV_val_same bindV).symm.trans val)
    rw [SortedMap.find?_insert_same] at look
    cases look
    intro pid' lo hi u' key' _ left right res
    cases Option.some.inj (key.symm.trans key')
    cases Option.some.inj (low.symm.trans left)
    cases Option.some.inj (high.symm.trans right)
    cases Option.some.inj (sp.2.1.symm.trans res)
    have post : PoolInner g₁.pools pid inner := by rw [pools]; exact fac
    obtain ⟨_,_,_,_,valid⟩ := f.valid
    have pool : g₁.pools.totalWorld = some (Prov.poolsW g₁) := by
      unfold Prov.poolsW
      rw [valid.separated.pools]; rfl
    refine ⟨rfl,_,post,by rw [heap]; exact wv,by rw [heap,pools]; exact rv,?_,?_⟩
    · rw [heap,pools]
      intro _ pe hit on mode
      have info := back.dynamic pe hit on
      rw [mode] at info
      exact info.2.1
    rw [pools]
    exact (f.range f.live elems ⟨held,(post.toFactor pool).trans f.pools⟩).mapCover
      (by rw [heap]; exact fun _ _ h => h)
  have prior := (Ctx.bindV_val_ne bindV eq).symm.trans val
  unfold Ctx.val at prior
  rw [cut.vs] at prior
  rw [SortedMap.find?_insert_ne _ _ eq] at look
  dsimp only [ds]
  rw [dep_ne _ eq]
  exact f.val f.live (by rw [pools]; exact fun _ _ _ => out.shift.prior) (vals _ _ _ prior look)


private theorem deposit_step {c : SchedChoice} {mmio ext limit pc ptr d k j rest}
    (ver : verifyProg p = .ok ()) (idx : index p = some env)
    (inv : ProvInv p types env s g bm z)
    (choice : AdmissibleChoice p s c)
    (get : s.threads.find? c.tid = some t)
    (expr : t.expr = .step (.ghost (.deposit d pc ptr k j)) next)
    (old : ConcGhost.Valid p types s env g)
    (look : g.threads.find? c.tid = some a)
    (edge : Verify.ghost env a.ctx (.deposit d pc ptr k j) = some y)
    (act : Active p types s g g.log t a.toActivation) (fr : FrameRest g c.tid a rest)
    (tags : Many p s g bm t a a.ctx a.frameWorld)
    (vals : Values p s g bm a.inst a.ctx t.regs t.curView t.effView) :
    Success p types env s g bm z c mmio ext limit := by
  obtain ⟨cap,auth,tail⟩ := option_bind_some edge
  cases cap <;> try cases tail
  rename_i pr perm mode
  cases perm <;> try cases tail
  obtain ⟨⟨cap,x⟩,take,tail⟩ := option_bind_some tail
  cases cap <;> try cases tail
  rename_i ty cell l z m
  obtain ⟨_,test,tail⟩ := option_bind_some tail
  have source := of_decide_eq_true (passed test)
  obtain ⟨pid,pe,_,key,dyn,hit,kind,on,held⟩ := pool_auth act auth
  obtain ⟨_,_,hd,tl,op⟩ := extract_cap (s := s) (g := g) (t := t) (a := a) take tags
  obtain ⟨seen,max⟩ := frame_seen old get look (selected choice get).2.1
  have cl := act.capsClosed _ _ (Ctx.take_inv take).1
  have pc := ((Bool.and_eq_true _ _).mp (act.capsClosed _ _ auth)).1
  have pk := packs_ok idx ver
  cases mode with
  | rw =>
    obtain ⟨_,test,tail⟩ := option_bind_some tail
    obtain ⟨_,bv,bind⟩ := option_bind_some tail
    have valid := passed test
    simp only [Bool.and_eq_true] at valid
    obtain ⟨⟨⟨mEq,copy⟩,_⟩,_⟩ := valid
    cases of_decide_eq_true mEq
    rw [(index_sound idx).prog] at copy
    cases hd with
    | other _ bad => cases bad
    | memOwn _ lin => cases copy.symm.trans lin
    | memCopy sp cp read elems =>
      cases Option.some.inj (full_world.symm.trans read)
      obtain ⟨_,_,⟨out⟩,back⟩ := rw_deposit idx pk old fr hit kind on held key dyn sp cp elems.toElemRangeVisible op seen max
      obtain ⟨_,find,rel⟩ := out.shift.forth _ _ hit
      have up := rel.alive.trans on
      have res := sent idx ver out back elems ⟨_,PCM.op_unit_left _⟩ find up
        (.inr ⟨_,find,up,by rw [rel.mode,kind]⟩) (WorldVisible.empty _ _) (delivered_flat out True.intro)
      refine finish_deposit ver idx inv choice get expr old look edge act fr key dyn pc take source
        bv bind True.intro ?_ sp op tl res vals
      simp only [CapTy.closedIn,Bool.and_eq_true] at cl ⊢
      exact ⟨⟨⟨pc,rfl⟩,cl.1.2⟩,rfl⟩
  | ro sync =>
    cases m <;> try cases tail
    obtain ⟨_,_,tail⟩ := option_bind_some tail
    obtain ⟨_,bv,bind⟩ := option_bind_some tail
    obtain ⟨_,_,sp,out⟩ := ro_send ver idx pk old fr hit kind on held key dyn hd op seen max
    refine finish_deposit ver idx inv choice get expr old look edge act fr key dyn pc take source
      bv bind True.intro ?_ sp op tl out vals
    simp only [CapTy.closedIn,Bool.and_eq_true] at cl ⊢
    exact ⟨⟨⟨pc,cl.1.1⟩,cl.1.2⟩,cl.2⟩

end Nonlocal

section Atomic
open Placement
variable {r : ByteRange} {msgs : List MemMsg} {phases : AtomicPhaseMap}
  {tab : AtomicTable} {n l o tid frame : Nat} {cur v : View} {dst : Perm}
  {ty : AtomicTy PoolRef} {et : E} {atTy : AtomicTy Nat} {u : ElemTy Nat}
  {msg : MemMsg} {ds : List ByteVal} {cov : Loc → Nat → Prop}


private theorem phase_step {c : SchedChoice} {mmio ext limit op rest tail before after k j ft ev src}
    {ac : View} {ds : RegDep ac} {stores : {w : View // w.le cur}}
    (ver : verifyProg p = .ok ()) (idx : index p = some env)
    (inv : ProvInv p types env s g bm z)
    (choice : AdmissibleChoice p s c)
    (get : s.threads.find? c.tid = some t) (expr : t.expr = .step (.ghost op) next)
    (old : ConcGhost.Valid p types s env g)
    (look : g.threads.find? c.tid = some a) (edge : Verify.ghost env a.ctx op = some y)
    (act : Active p types s g g.log t a.toActivation) (fr : FrameRest g c.tid a rest)
    (find : types.get t.funcId = some ft) (agree : ft.Agrees y)
    (runOp : Conc.ghost p.wordWidth ft s {t with expr := next} op =
      some ({s with heap := repaint s.heap msgs phases},schedule t next t.regs cur ac ds stores,ev))
    (take : a.ctx.take k = some (before,x)) (bind : x.bindC j after = some y)
    (inOk : ordinary before) (outOk : ordinary after)
    (closed : after.closedIn a.ctx.names = true)
    (head : PCM.op (r.world src) tail = some a.frameWorld) (tl : Many p s g bm t a x tail)
    (exclusive : PCM.Exclusive src) (nz : src ≠ .empty) (phase : src = .share .one ∨ dst = .share .one)
    (dyn : ∀ blk, s.heap.raw.getBlock r.loc = some blk → blk.isStatic = false)
    (ch : PhaseChange p s g r msgs phases tab cur dst)
    (action : GhostAction s.heap t a ev msgs) (dstNe : dst ≠ .empty)
    (le : t.curView.le cur) (acq : t.acqView.le ac) (curAc : cur.le ac)
    (acMax : ac.le (repaint s.heap msgs phases).maxView) (deps : ∀ i, ds.get i = t.deps.get i)
    (out : ∀ spare, PhaseFrame s g r spare msgs phases tab →
      CapVis p (repaint s.heap msgs phases) g.pools tab g.log
        (OwnedEntry p (repaint s.heap msgs phases) g.pools tab g.log)
        t.tid t.frameId cur a.inst after (r.world dst))
    (visible : WorldVisible (repaint s.heap msgs phases) (r.world dst) cur)
    (vals : Values p s g bm a.inst a.ctx t.regs t.curView t.effView)
    (image : ∀ u : ConcState, u.heap = repaint s.heap msgs phases → ∃ ed, ed.bytes bm = bm ∧
      UnaryEdit p types s u bm ⟨c.tid,ev⟩ ed ∧ Image p s g bm (ed.messages z) tab msgs)
    (hd : ∀ {s₁ g₁ spare}, Carry p s s₁ g g₁ (fun w => SoundnessPureGhost.Factor w spare) →
      g₁.pools = g.pools → g₁.atoms = tab → s₁.heap = repaint s.heap msgs phases →
      PhaseFrame s g r spare msgs phases tab →
      TagCapLive p s₁ g₁ bm t.tid t.frameId cur a.inst after (r.world dst)) :
    Success p types env s g bm z c mmio ext limit := by
  obtain ⟨_,part,allT⟩ := PCM.op_assoc_right head fr.frame
  obtain ⟨spare,pre,all⟩ := PCM.op_assoc_right allT old.separated.total
  have pf : PhaseFrame s g r spare msgs phases tab :=
    ⟨SoundnessPureGhost.Factor.right pre,SoundnessPureGhost.Factor.right all,fun _ => vacant_key all exclusive,dyn,ch.time,ch.retain⟩
  have tr := pf.transfer old
  have safe := (SoundnessPureGhost.Factor.right part).trans (show SoundnessPureGhost.Factor _ spare from ⟨_,pre⟩)
  have kept := SoundnessPureGhost.Factor.trans ⟨_,part⟩ (show SoundnessPureGhost.Factor _ spare from ⟨_,pre⟩)
  obtain ⟨newG,post⟩ := free_op (x := r.world dst) (y := spare) (fun key used => by
    obtain ⟨_,lo,hi,rfl⟩ := within_range used
    rw [pf.free _ lo hi]; exact ⟨_,Perm.op_empty_right _⟩)
  obtain ⟨tw,newT,opG⟩ := PCM.op_assoc_left pre post
  obtain ⟨fw,newF,opT⟩ := PCM.op_assoc_left part newT
  have heap : ConcHeapSat p {s with heap := repaint s.heap msgs phases} g.log g.pools tab newG := by
    refine pf.heap old ch.ok ch.max ?_ (fun _ lo hi => by
      rw [exclusive_slot exclusive ⟨_,all⟩ lo hi]; exact nz) (ch.table old pf) ?_
    · intro key out
      have zero : ∀ q, (r.world q).lookup key = .empty :=
        fun _ => WorldPerm.lookup_slotRange_ne fun _ lo hi eq => out _ _ eq ⟨rfl,lo,hi⟩
      exact (same_key post (zero _)).trans (same_key all (zero _)).symm
    intro l i ph active
    obtain ⟨ob,hit,rfl,rfl,lo,hi⟩ := ch.active _ _ _ active
    rcases ch.objects _ _ hit with ⟨_,outside⟩ | new
    · have off := outside i lo hi
      rw [ch.outside _ _ off] at active
      rw [unchanged_slot all post off]
      exact (old.heap _ (packLogExt_refl _) old.history).atomicSlots _ _ _ active
    have ex : PCM.Exclusive dst := by rw [new.token]; exact Perm.exclusive_atomic_one
    rw [new.loc,exclusive_slot ex ⟨_,post⟩ (new.off ▸ lo) (new.span ▸ hi)]
    exact ⟨_,new.token⟩
  obtain ⟨_,done,_⟩ := selected choice get
  have thread := (thread_at old (packLogExt_refl _) get look).2.2.1
  have body := thread.body
  unfold ThreadBodyWf at body
  rw [done] at body
  obtain ⟨_,_,_,_,_,_,prior⟩ := body
  obtain ⟨th,prod,changeTh⟩ := fr.change fw tw opT
  obtain ⟨save,saved,beforeOp⟩ := option_bind_some prior
  have sub := fr.stackPart _ saved
  have afterOp : PCM.op fw save = some th := by
    rw [worldProduct,saved] at prod; exact prod
  obtain ⟨rem,cut,preTh⟩ := PCM.op_assoc_right head beforeOp
  obtain ⟨_,cut',postTh⟩ := PCM.op_assoc_right newF afterOp
  cases Option.some.inj (cut.symm.trans cut')
  have residual := (WorldVisible.factor preTh thread.views.readable.toWorldVisible).2
  have seen := WorldVisible.join_op postTh visible
    ((pf.seen (show SoundnessPureGhost.Factor rem spare from by
      obtain ⟨_,op⟩ := sub
      obtain ⟨_,join,_⟩ := PCM.op_assoc_left op part
      cases Option.some.inj (cut.symm.trans join)
      exact SoundnessPureGhost.Factor.trans ⟨_,by assumption⟩ ⟨_,pre⟩) residual).mono le)
  let a' := {a with ctx := y,frameWorld := fw,threadWorld := th}
  let u := schedule t next t.regs cur ac ds stores
  have wx := Ctx.take_wf act.context take
  have ed := (EditOk.take take inOk).trans (EditOk.bind wx bind outOk)
  have caps := SoundnessPureGhost.insert_cap (s := {s with heap := repaint s.heap msgs phases}) (g := {g with atoms := tab})
    (t := u) (a := a) wx bind (out _ pf)
    ((tr.caps tr.owned tl.toCapListVis kept).map_R le (fun _ own => own.mono le)) newF
  refine commit (stores := stores) (h' := repaint s.heap msgs phases) (rs := t.regs) (cur := cur) (ac := ac) (ds := ds)
    (ev := ev) (tw := tw) (pw := g.poolWorld) (gw := newG) ver idx inv choice get expr old look find
    edge (phase_flow (a := a) head newF all post exclusive phase nz dstNe) rfl action runOp
    fr tr safe (prepared old (fun _ up => up))
    (fun _ _ part vis => seen_bytes (pf.seen part vis.toWorldVisible) ch.ok)
    ch.max le acq ed.thread
    ⟨act.func,⟨_,find,agree⟩,ed.wf act.context,?_,?_,act.realizes,?_,caps,context_link caps,ed.stack act.stack⟩
    ⟨View.trans thread.views.release le,curAc,acMax,seen_bytes seen ch.ok⟩ prod heap
    ⟨changeTh a' rfl,old.separated.pools,opG⟩
    (ch.witness (c := c) (u := u) (a' := a') old get look preTh postTh rfl le) (fun _ _ _ _ _ _ up => up) ?_ image
  · unfold Ctx.val
    rw [ed.vs,ed.names]; exact act.valsClosed
  · rw [ed.names]
    intro i u cap
    rcases from_bind wx bind cap with rfl | prior
    · exact closed
    exact act.capsClosed _ _ (from_take take prior)
  · unfold Ctx.val
    rw [ed.vs]
    intro i u val
    obtain ⟨_,reg,sat,vis⟩ := act.regsSat _ _ val
    refine ⟨_,reg,sat,(tr.visible (fun _ _ _ up => up) vis).mono le ?_⟩
    rw [deps]; exact View.join_mono le (View.refl _)
  intro s₁ g₁ f pools atoms heap total
  have pair := Prov.Factor.trans (SoundnessPureGhost.Factor.right newF) total
  refine ⟨insert_cap (t := u) (a := a) wx bind (hd f pools atoms heap pf)
    ((f.capList f.live tl ⟨kept,pair⟩).mono_view le (fun _ _ _ h a => a.mono_view h)) newF,?_⟩
  unfold Values Ctx.val
  rw [ed.vs]
  intro j v z hv hit
  dsimp only
  rw [deps]
  exact ValProv.mono_view (f.val f.live (by rw [pools]; exact fun _ _ _ up => up)
    (vals _ _ _ hv hit)) le (View.join_mono_left le _)


private def repsOf : ElemTy Nat → List SlotRep
  | .pack _ _ rs => rs
  | _ => []

private def MsgPtr (p : Prog) (s : ConcState) (g : ConcGhost) (bm : Placement.ByteMap)
    (atTy : AtomicTy Nat) (u : ElemTy Nat) (msg : MemMsg) (ds : List ByteVal) :=
  let rs := repsOf u
  ∀ pid ps, atTy = .ptr pid ps → ∃ idx e pd arm, listGet g.log idx = some e ∧
    ConcEntrySat p s.heap.raw g.pools g.log e pd arm ∧ e.pid = pid ∧
    DomPoolsAt g.pools msg.relView ps e.pools ∧
    s.heap.raw.slotBytes p.wordWidth rs e.slotVals = some msg.bytes ∧
    ds = Provenance.slotData p.wordWidth rs e.slotVals ∧
    OwnedEntry p s.heap g.pools g.atoms g.log msg.relView e ∧ EntryValProv p s g bm msg.relView e

private theorem labels (form : PhaseTy p env i ty et atTy u)
    (read : s.heap.raw.readBytes l o (ty.byteWidth p.wordWidth) = some msg.bytes)
    (tag : TagElemLive p s g bm tid frame msg.relView true cov l o u w) :
    ∃ ds, (Book bm []).range l o ds ∧ RealizesBytes p.wordWidth s.heap.raw ds msg.bytes ∧
      AtomTags p.wordWidth s.heap.raw atTy (repsOf u) False msg.bytes ds ∧
      MsgPtr p s g bm atTy u msg ds := by
  have raw := Provenance.plain (ww := p.wordWidth) s.heap.raw msg.bytes
  cases form with
  | scalar =>
    cases tag with
    | bits _ pl =>
      obtain ⟨_,rd,lab⟩ := pl
      cases Option.some.inj (read.symm.trans rd)
      exact ⟨_,lab,raw,rfl,fun _ _ h => nomatch h⟩
  | pair cl size _ _ pod =>
    cases tag with
    | data look _ _ pl =>
      cases Option.some.inj (cl.symm.trans look)
      obtain ⟨_,rd,lab⟩ := pl pod
      rw [size] at rd
      cases Option.some.inj (read.symm.trans rd)
      exact ⟨_,lab,raw,rfl,fun _ _ h => nomatch h⟩
  | ptr =>
    cases tag with
    | pack _ get sat dom _ _ _ slot rd lab _ own val =>
      simp only [List.length_cons,List.length_nil,Nat.zero_add,Nat.one_mul] at rd
      cases Option.some.inj (read.symm.trans rd)
      refine ⟨_,lab,Provenance.slotBytes slot,⟨_,slot,rfl,fun h => h.elim⟩,?_⟩
      intro _ _ eq
      cases eq
      exact ⟨_,_,_,_,get,sat,rfl,dom,slot,rfl,own,val⟩

private theorem push (inv : ProvInv p types env s g bm z)
    (valid : ConcGhost.Valid p types s env g)
    (order : ViewHeap.MsgsOrdered (msg :: s.heap.msgs))
    (pid : msg.phaseId = s.heap.phases.generation+1)
    (lab : (Book bm []).range msg.loc msg.off ds) (real : RealizesBytes p.wordWidth s.heap.raw ds msg.bytes)
    (tag : AtomTags p.wordWidth s.heap.raw atTy (repsOf u) False msg.bytes ds)
    (ptr : MsgPtr p s g bm atTy u msg ds) :
    Image p s g bm (ds :: z)
      (g.atoms.insert (s.heap.phases.generation+1) ⟨msg.loc,initialPhase s.heap msg,atTy,u⟩)
      (msg :: s.heap.msgs) := by
  have hs := (valid.heap _ (packLogExt_refl _) valid.history).atomic
  refine ⟨⟨real,inv.realMsgs⟩,Placement.ByteTagWf.latestPush inv.latest order (Provenance.length real) rfl
    (fun _ _ h => h) lab (fun _ _ _ _ h => h),?_⟩
  intro k obj hit j m get test
  obtain ⟨atom,_,_,_,key⟩ := matching test
  cases j with
  | zero =>
    cases get
    cases key.symm.trans pid
    rw [SortedMap.find?_insert_same] at hit
    cases hit
    exact ⟨ds,rfl,tag,ptr⟩
  | succ j =>
    change s.heap.msgs[j]? = some m at get
    have le := hs.generation _ (List.mem_of_getElem? get) atom
    rw [key] at le
    rw [SortedMap.find?_insert_ne _ _ (Nat.ne_of_lt (Nat.lt_succ_of_le le))] at hit
    obtain ⟨_,lab,tags,ptr⟩ := inv.messages _ _ hit j m get test
    exact ⟨_,lab,discardLive tags,ptr⟩

private theorem decode {obj : AtomicObjectEntry}
    (form : PhaseTy p env i ty et atTy u) (idx : index p = some env)
    (sc : schemaOK env = true)
    (read : s.heap.raw.readBytes l o (ty.byteWidth p.wordWidth) = some msg.bytes)
    (shape : AtomicObjectElemOk p atTy obj.elem)
    (enc : AtomicEncoding p s.heap g.log g.pools g.atoms msg atTy obj.elem) (seen : msg.relView.le v)
    (bytes : ∀ k, o ≤ k → k < o+(ty.byteWidth p.wordWidth) → cov l k)
    (lab : (Book bm []).range l o ds)
    (tag : AtomTags p.wordWidth s.heap.raw atTy (ObjectReps obj) (TargetHeld p s g obj) msg.bytes ds)
    (ptr : MsgPtr p s g bm atTy obj.elem msg ds) :
    TagElemLive p s g bm tid frame v false cov l o u .empty := by
  cases form with
  | scalar =>
    change ds = msg.bytes.map .raw at tag
    exact .bits bytes ⟨_,read,tag ▸ lab⟩
  | @pair t cl get sz _ ar pod =>
    have size : (ElemTy.data (P := Nat) t []).byteSize? p.wordWidth p.schema = some 16 := by
      rw [ElemTy.byteSize?,get,Option.map_some,sz]
    have valid : validElem env (.data (P := PoolRef) t []) = true := by
      rw [validElem,index_layouts idx,get,Option.any_some,ar]; rfl
    change ds = msg.bytes.map .raw at tag
    exact initialized_plain idx sc (plain_of_pod (p := p) pod).1 (resolve := i.poolId)
      rfl valid size (by decide) (mark bytes ⟨_,read,tag ▸ lab⟩)
  | @ptr k ps qs pd row rep target get cp ar bound reps one kind ids param =>
    obtain ⟨_,en,_,_,_,objEq,_,sat₀,id₀,_,disc,_,_,_,_⟩ := enc
    obtain ⟨_,_,_,_,_,_,_,_,rp,rowEq,_,eq⟩ := shape env idx
    cases Option.some.inj (reps.symm.trans rp)
    cases one.symm.trans rowEq
    cases eq.symm.trans objEq
    rw [eq] at ptr
    obtain ⟨_,e,_,a,hit,sat,id,dom,slot,labels,own,val⟩ := ptr _ _ rfl
    cases id
    have same := sat₀.decl
    rw [id₀] at same
    cases Option.some.inj (same.symm.trans ((index_packs idx _).symm.trans get))
    cases Option.some.inj (sat.decl.symm.trans ((index_packs idx _).symm.trans get))
    have noHidden := all_at (show pd.arms.all (fun a => a.hiddenCaps.isEmpty) = true from cp)
      _ (List.mem_of_getElem? ((listGet_eq _ _).symm.trans sat.arm))
    have nil : a.hiddenCaps = [] := by cases eq : a.hiddenCaps <;> rw [eq] at noHidden <;> first | rfl | cases noHidden
    have count : [rep].length = pd.slotCount := by
      have n := sat.count
      cases eq : e.slotVals with
      | nil => rw [eq] at slot; cases slot
      | cons x xs =>
        rw [eq] at slot n
        obtain ⟨_,_,tail⟩ := option_bind_some slot
        obtain ⟨_,done,_⟩ := option_bind_some tail
        cases xs <;> cases done; exact n.symm.symm
    rw [← sat.cartesian cp]
    have len : [rep].length * p.wordWidth.byteWidth = p.wordWidth.byteWidth := Nat.one_mul _
    refine .pack (by rw [len]; exact bytes) hit sat (dom.mono_view seen) (fun _ _ => dom.eq) disc count slot (by rw [len]; exact read)
      (labels ▸ lab) ?_ (own.mono seen) (val.mono_view seen) ?_
    · rw [sat.cartesian cp]; exact ⟨_,PCM.op_unit_left _⟩
    rw [PackEntry.caps,nil,sat.cartesian cp]; exact .nil

private theorem demote_step {c : SchedChoice} {mmio ext limit ptr one k target j rest ft}
    (ver : verifyProg p = .ok ()) (idx : index p = some env)
    (inv : ProvInv p types env s g bm z)
    (choice : AdmissibleChoice p s c)
    (get : s.threads.find? c.tid = some t)
    (expr : t.expr = .step (.ghost (.demoteAtomic ptr one k target j)) next)
    (old : ConcGhost.Valid p types s env g)
    (look : g.threads.find? c.tid = some a)
    (edge : Verify.phase env a.ctx false ptr one k target j = some y)
    (act : Active p types s g g.log t a.toActivation) (fr : FrameRest g c.tid a rest)
    (find : types.get t.funcId = some ft) (agree : ft.Agrees y)
    (tags : Many p s g bm t a a.ctx a.frameWorld)
    (vals : Values p s g bm a.inst a.ctx t.regs t.curView t.effView) :
    Success p types env s g bm z c mmio ext limit := by
  obtain ⟨ty,et,atTy,u,cell,lo,hi,x,_,_,l,o,form,reg,br,take,bind,_,_,_⟩ :=
    phase_args idx act edge
  obtain ⟨w,_,cap,tl,head⟩ := extract_cap (a := a) (t := t) take tags
  obtain ⟨res,_,_,pos,size,align,copy,_⟩ := form.facts idx
  change One p s g bm t a (.atomic ty cell lo hi .one) w at cap
  cases cap with
  | other den sat lk _ =>
    obtain ⟨d,_,rfl,eval⟩ := phase_den br den
    cases eval
    obtain ⟨key,ob,_,hit,range,loc,off,width,link⟩ := lk
    cases Option.some.inj (br.symm.trans range)
    obtain ⟨_,_,br',live,aligned,_⟩ := sat
    cases Option.some.inj (br.symm.trans br')
    have hs := old.heap _ (packLogExt_refl _) old.history
    obtain ⟨_,_,shape,obj⟩ := hs.atomic.objects _ _ hit
    obtain ⟨m,mem,test,time,read⟩ := hs.atomic.latest _ _ hit
    obtain ⟨_,_,enc⟩ := hs.atomic.messages _ _ hit m mem test
    obtain ⟨_,dyn,threads,pools⟩ := phase_source old fr head Perm.exclusive_atomic_one
      (fun h => nomatch h) (fun h => nomatch h) (Nat.lt_add_of_pos_right pos)
    obtain ⟨rel,visible⟩ := full_seen old get fr (by rw [loc,off]; exact threads)
      (by rw [loc,off]; exact pools) hit mem test time
    have views := (thread_at old (packLogExt_refl _) get look).2.2.1.views
    have ch := demotion hs hit (View.trans views.current views.acquire)
    obtain ⟨n,atM⟩ := List.getElem?_of_mem mem
    obtain ⟨ds,lab,tag,ptrTag⟩ := inv.messages _ _ hit n m atM test
    obtain ⟨_,ml,mo,len,_⟩ := matching test
    have labels := latestRange (h := s.heap) inv.latest inv.realMsgs atM lab
      (by rw [ml,mo,len]; exact time)
    rw [ml,mo,loc,off] at labels
    change MsgPtr p s g bm ob.ty ob.elem m ds at ptrTag
    rw [form.unique link] at tag ptrTag
    rw [loc,off,width] at read visible obj ch
    rw [form.unique link] at enc shape
    have elem := form.decode (tid := t.tid) (frame := t.frameId) idx (schema_ok idx ver)
      read shape enc rel
    have span : Span p s.heap.raw a.inst et cell lo hi ⟨l,o,o+(ty.byteWidth p.wordWidth)⟩ u :=
      ⟨br,res,live,_,_,align,aligned,size,pos,by rw [Nat.add_sub_cancel_left,Nat.mod_self]⟩
    have tagged := decode (tid := t.tid) (frame := t.frameId) (obj := ob)
      (cov := ByteIn s.heap.raw ((ByteRange.mk l o (o+(ty.byteWidth p.wordWidth))).world (.share .one)))
      form idx (schema_ok idx ver) read shape enc rel
      (fun _ x y => paid (i := a.inst) full_world x y) labels tag ptrTag
    refine phase_step (stores := ⟨t.storeView,t.storeBound⟩) (op := .demoteAtomic ptr one k target j)
      (ev := .demoteAtomic l o (ty.byteWidth p.wordWidth)) (ds := t.deps)
      ver idx inv choice get expr old look edge act fr find agree ?_ take bind True.intro True.intro ?_
      head tl Perm.exclusive_atomic_one (fun h => nomatch h) (.inr rfl) dyn ch .demote (fun h => nomatch h)
      (View.refl _) (View.refl _) views.current views.acquire (fun _ => rfl) ?_ (range_seen (m := .share .one) ⟨visible.caught⟩)
      vals ?_ ?_
    · obtain ⟨ft',get',agree'⟩ := act.agreement
      cases Option.some.inj (find.symm.trans get')
      have tyAt : ft.capTy k = some (.atomic ty cell lo hi .one) := agree'.caps _ _ (Ctx.take_inv take).1
      have ptrAt : ThreadState.ptr {t with expr := next} ptr = some (l,o) := by
        change t.ptr _ = _
        rw [ThreadState.ptr,reg]; rfl
      rw [Conc.ghost,tyAt,Option.bind_eq_bind,Option.bind_some]
      dsimp only
      rw [ptrAt,Option.bind_eq_bind,Option.bind_some]
      dsimp only
      rw [ViewHeap.demoteAtomic,obj]; rfl
    · exact (form.closed).trans (act.capsClosed _ _ (Ctx.take_inv take).1)
    · intro spare pf
      have tr := pf.transfer old
      exact .copy span copy full_world (tr.range tr.owned
        (.cons size pos elem .nil (PCM.op_unit_right _)) tr.unit)
    · intro u heap
      refine ⟨.keep,rfl,.keep (by rw [heap]; rfl) (by rw [heap]; rfl),image_keep inv ?_⟩
      intro j a hit
      by_cases eq : j = key
      · subst j; rw [SortedMap.find?_erase_same] at hit; cases hit
      exact (SortedMap.find?_erase_ne _ eq).symm.trans hit
    intro s₁ g₁ spare f _ _ _ _
    have range : TagRangeLive p s g bm t.tid t.frameId t.curView false
        (ByteIn s.heap.raw ((ByteRange.mk l o (o+(ty.byteWidth p.wordWidth))).world (.share .one)))
        ⟨l,o,o+(ty.byteWidth p.wordWidth)⟩ u .empty := .cons size pos tagged .nil (PCM.op_unit_right _)
    exact .memCopy (by rw [f.tr.raw]; exact span) copy full_world
      ((f.range f.live range f.unit).mapCover (by rw [f.tr.raw]; exact fun _ _ h => h))


private theorem promote_step {c : SchedChoice} {mmio ext limit ptr one k target j rest ft}
    (ver : verifyProg p = .ok ()) (idx : index p = some env)
    (inv : ProvInv p types env s g bm z)
    (choice : AdmissibleChoice p s c)
    (get : s.threads.find? c.tid = some t)
    (expr : t.expr = .step (.ghost (.promoteAtomic ptr one k target j)) next)
    (old : ConcGhost.Valid p types s env g)
    (look : g.threads.find? c.tid = some a)
    (edge : Verify.phase env a.ctx true ptr one k target j = some y)
    (act : Active p types s g g.log t a.toActivation) (fr : FrameRest g c.tid a rest)
    (find : types.get t.funcId = some ft) (agree : ft.Agrees y)
    (tags : Many p s g bm t a a.ctx a.frameWorld)
    (vals : Values p s g bm a.inst a.ctx t.regs t.curView t.effView) :
    Success p types env s g bm z c mmio ext limit := by
  obtain ⟨ty,et,atTy,u,cell,lo,hi,x,_,_,l,o,form,reg,br,take,bind,_,_,_⟩ :=
    phase_args idx act edge
  obtain ⟨w,_,cap,tl,head⟩ := extract_cap (a := a) (t := t) take tags
  obtain ⟨res,link,width,pos,size,align,copy,shape⟩ := form.facts idx
  change One p s g bm t a (.mem et cell lo hi (.read (.share .one))) w at cap
  cases cap with
  | other _ sat _ _ => cases sat
  | memOwn _ no _ _ => cases copy.symm.trans no
  | memCopy span _ rd elems =>
    cases Option.some.inj (br.symm.trans span.1)
    cases Option.some.inj (res.symm.trans span.2.1)
    cases Option.some.inj (full_world.symm.trans rd)
    obtain ⟨_,_,live,_,_,al,aligned,_⟩ := span
    cases Option.some.inj (align.symm.trans al)
    have live' := live
    have aligned' := aligned
    obtain ⟨blk,hit,alive,_,bound⟩ := live
    obtain ⟨_,hit',_,mod⟩ := aligned
    cases Option.some.inj (hit.symm.trans hit')
    have lt : o < o+(ty.byteWidth p.wordWidth) := Nat.lt_add_of_pos_right pos
    obtain ⟨slots,dyn,_,_⟩ := phase_source old fr head Perm.exclusive_share_one
      (fun h => nomatch h) (fun h => nomatch h) lt
    have hs := old.heap _ (packLogExt_refl _) old.history
    have free : ∀ i, o ≤ i → i < o+(ty.byteWidth p.wordWidth) → s.heap.phases.active.find? (l,i) = none := by
      intro i lo hi
      cases eq : s.heap.phases.active.find? (l,i) with
      | none => rfl
      | some ph =>
        obtain ⟨_,bad⟩ := hs.atomicSlots _ _ _ eq
        cases (slots i lo hi).symm.trans bad
    have views := (thread_at old (packLogExt_refl _) get look).2.2.1.views
    have le := View.refl t.curView
    have seen := byte_seen (WorldVisible.factor head (frame_seen old get look
      (selected choice get).2.1).1).1 (.inl rfl)
    obtain ⟨bs,read,encoded⟩ := form.encode idx (schema_ok idx ver) hs.heap.geometry
      ((singleton_vis (elems.mono_view le (fun _ _ _ h a => a.mono_view h)) size pos).toElemVisible)
    obtain ⟨m,run,ml,mo,mb,len,rel,atomic,pid,time⟩ := promoted_message (tid := t.tid) pos
      hit (alive lt) (dyn _ hit) read (((seen.mono le).read hs.consistent (Nat.le_refl _) (Nat.le_refl _)).trans read) free
    let d := m.stamp
    let cur := t.curView.join d
    let ac := t.acqView.join d
    have current : cur.le ac := View.join_mono views.current (View.refl _)
    have acMax : ac.le (s.heap.maxView.join m.stamp) :=
      View.join_le (View.trans views.acquire (View.left _ _))
        (View.right _ _)
    have ch := promotion (cur := cur) hs (ViewHeap.promoteAtomic_consistent hs.consistent run)
      (View.trans current acMax) (View.right _ _)
      (by rw [rel]; exact View.left _ _) atomic pid time
      (by rw [ml,mo,len,mb]; exact read) (len.trans width) shape (encoded m mb rel)
      (by rw [ml,mo,len]; exact free)
    have readMsg : s.heap.raw.readBytes m.loc m.off m.bytes.length = some m.bytes := by
      rw [ml,mo,len,mb]; exact read
    have tagged := singleton_vis (elems.mono_view (show t.curView.le m.relView by rw [rel]; exact le)
      (fun _ _ _ h a => a.mono_view h)) size pos
    obtain ⟨ds,lab,real,tag,ptrTag⟩ := labels (msg := m) form (by rw [mb]; exact read) tagged
    have lab' : (Book bm []).range m.loc m.off ds := by rw [ml,mo]; exact lab
    have image := push inv old ch.ok.ordered pid lab' real tag ptrTag
    rw [ml,mo,len] at ch
    rw [ml] at image
    have action : GhostAction s.heap t a
        (.promoteAtomic l o (ty.byteWidth p.wordWidth) (s.heap.phases.generation+1) m.ts) (m :: s.heap.msgs) := by
      have body := (thread_at old (packLogExt_refl _) get look).2.2.1.body
      unfold ThreadBodyWf at body
      rw [(selected choice get).2.1] at body
      obtain ⟨_,_,op⟩ := option_bind_some body.2.2.2.2.2.2
      have part := SoundnessPureGhost.Factor.trans ⟨_,head⟩ (show SoundnessPureGhost.Factor a.frameWorld a.threadWorld from ⟨_,op⟩)
      have event := GhostAction.promote (h := s.heap) (t := t) (a := a) m readMsg
        (by rw [len]; exact pos) (by rw [ml]; exact block_below hs.heap.geometry hit)
        (by rw [ml,mo,len]; exact seen)
        (by rw [ml,mo,len]; exact fun _ => exclusive_slot Perm.exclusive_share_one part)
      rw [ml,mo,len,pid] at event
      exact event
    refine phase_step (stores := ⟨t.storeView.join m.stamp,
        View.lub (View.trans t.storeBound (View.left _ _)) (View.right _ _)⟩)
      (op := .promoteAtomic ptr one k target j)
      (ev := .promoteAtomic l o (ty.byteWidth p.wordWidth) (s.heap.phases.generation+1) m.ts)
      (ds := t.deps.grow (View.left _ d))
      ver idx inv choice get expr old look edge act fr find agree ?_ take bind True.intro True.intro ?_
      head tl Perm.exclusive_share_one (fun h => nomatch h) (.inl rfl) dyn ch action (fun h => nomatch h)
      (View.left _ _) (View.left _ _) current acMax (fun _ => RegDep.get_grow ..) ?_ ?_ vals ?_ ?_
    · have tyAt : ft.capTy j = some (.atomic ty cell lo hi .one) :=
        agree.caps _ _ (Ctx.bindC_cap_same bind (Ctx.take_wf act.context take).floor)
      have ptrAt : ThreadState.ptr {t with expr := next} ptr = some (l,o) := by
        change t.ptr _ = _
        rw [ThreadState.ptr,reg]; rfl
      have addr : Conc.address s.heap.raw {t with expr := next} ptr = some (blk.baseAddr + o) := by
        rw [Conc.address,ptrAt,Option.bind_eq_bind,Option.bind_some]
        dsimp only
        rw [hit,Option.bind_eq_bind,Option.bind_some,guard,ite_eq_left (Nat.le_trans (Nat.le_of_lt lt) bound)]
        rfl
      rw [Conc.ghost,tyAt,Option.bind_eq_bind,Option.bind_some]
      dsimp only
      rw [ptrAt,Option.bind_eq_bind,Option.bind_some]
      dsimp only
      rw [addr,Option.bind_eq_bind,Option.bind_some,guard,ite_eq_left (show ((blk.baseAddr + o) % (ty.byteWidth p.wordWidth) == 0) = true
        from Nat.beq_eq.mpr mod)]
      dsimp only [pure,bind,Option.bind]
      rw [dite_eq_left pos]
      change (s.heap.promoteAtomic t.tid l o (ty.byteWidth p.wordWidth) t.curView pos >>= _) = _
      rw [run]; rfl
    · exact (form.closed).symm.trans (act.capsClosed _ _ (Ctx.take_inv take).1)
    · intro _ _
      refine .flat (cap := .atomic ty cell lo hi .one) ?_ ⟨_,_,br,live',aligned',read⟩
        ⟨_,_,_,SortedMap.find?_insert_same ..,br,rfl,mo,len,link⟩ True.intro
      rw [denoteFlatCap,br,Option.bind_eq_bind,Option.bind_some]
      dsimp only
      rw [guard,ite_eq_left (show (o + (ty.byteWidth p.wordWidth) == o + (ty.byteWidth p.wordWidth)) = true from Nat.beq_eq.mpr rfl)]; rfl
    · intro k j rd
      by_cases zero : (ByteRange.world ⟨l,o,o+(ty.byteWidth p.wordWidth)⟩ (.atomic .one (o,(ty.byteWidth p.wordWidth)))).lookup
          (.slot k j) = .empty
      · rw [zero] at rd; rcases rd with h|h <;> cases h
      obtain ⟨_,lo,hi,eq⟩ := within_range zero
      cases eq
      rw [occupied lo hi] at rd
      rcases rd with h|h <;> cases h
    · intro u heap
      refine ⟨.publish m.loc m.off ds,rfl,?_,image⟩
      refine .promote (msg := m) ?_ (by rw [heap]; rfl) (by rw [heap]; rfl)
        readMsg lab' (Provenance.length real)
      rw [ml,mo,len,pid]
    intro s₁ g₁ spare f pools atoms heap _
    refine .other (cap := .atomic ty cell lo hi .one) ?_
      (by rw [f.tr.raw]; exact ⟨_,_,br,live',aligned',read⟩)
      (by rw [heap,pools,atoms]; exact ⟨_,_,_,SortedMap.find?_insert_same ..,br,rfl,mo,len,link⟩) True.intro
    rw [denoteFlatCap,br,Option.bind_eq_bind,Option.bind_some]
    dsimp only
    rw [guard,ite_eq_left (show (o + (ty.byteWidth p.wordWidth) == o + (ty.byteWidth p.wordWidth)) = true from Nat.beq_eq.mpr rfl)]; rfl

end Atomic

end SoundnessPureGhost.Tagged

/-- A checked ghost step preserves coupled provenance and records its effect on the tag maps. -/
theorem step_ghost_prov {p : Prog} {types : ProgTypes} {s : ConcState} {env : Verify.Env}
    {g : ConcGhost} {m : Placement.ByteMap} {z : Placement.MsgMap} {c : SchedChoice}
    {t : ThreadState} {op : GhostOp} {next : Expr}
    {mmio : MmioOracle} {ext : ExternOracle} {limit : Nat}
    (ver : verifyProg p = .ok ()) (col : collectProgTypes p = some types)
    (idx : Verify.index p = some env) (valid : ConcGhost.Valid p types s env g)
    (inv : Prov.ProvInv p types env s g m z)
    (choice : AdmissibleChoice p s c)
    (get : s.threads.find? c.tid = some t) (expr : t.expr = .step (.ghost op) next) :
    ∃ s' ev g' ed, stepConc p types mmio ext limit s c = .ok s' ev ∧
      GhostStep p types s env g c s' g' ev ∧
      Prov.ProvInv p types env s' g' (ed.bytes m) (ed.messages z) ∧
      Prov.UnaryEdit p types s s' m ev ed := by
  change Tagged.Success p types env s g m z c mmio ext limit
  have wf : ConcStateWf p types s :=
    ⟨ver,col,(by rw [choice.1]; intro h; cases h),fun _ => ⟨env,g,idx,valid⟩⟩
  obtain ⟨_,done,_⟩ := selected choice get
  obtain ⟨a,look⟩ := find_ghost valid get
  have body := (thread_at valid (packLogExt_refl g.log) get look).2.2.1.body
  unfold ThreadBodyWf at body
  rw [done] at body
  obtain ⟨_,act,⟨ft,find,trace,_⟩,_,_,_,prod⟩ := body
  rw [expr] at trace
  obtain ⟨y,edge,agree,_⟩ := trace.step_inv
  change Verify.ghost env a.ctx op = some y at edge
  change Active p types s g g.log t a.toActivation at act
  have factor := factor_world valid look prod
  obtain ⟨tags,vals,_⟩ := inv.threads _ _ _ look get done
  rw [← (selected choice get).1] at tags
  have unchanged : Local p types s g t a y t.regs t.deps →
      (y.vs = a.ctx.vs ∧ Tagged.Many p s g m t a y a.frameWorld) →
      (∀ ft, Conc.ghost p.wordWidth ft s {t with expr := next} op = some (s,{t with expr := next},.ghost)) →
      Tagged.Success p types env s g m z c mmio ext limit := by
    rintro ok ⟨eq,same⟩ move
    refine Tagged.step_local ver idx inv choice get expr valid look edge move ok same ?_
    unfold Tagged.Values Ctx.val
    rw [eq]
    exact vals
  have update : (∀ ft, Conc.ghost p.wordWidth ft s {t with expr := next} op =
      some (s,{t with expr := next},.ghost)) → Tagged.Update p types s g m t a y →
      Tagged.Success p types env s g m z c mmio ext limit :=
    fun move ok => Tagged.step_frame ver idx inv choice get expr valid look edge move ok
  cases op with
  | promoteAtomic =>
    obtain ⟨_,r⟩ := frame_rest valid.separated look prod
    exact Tagged.promote_step ver idx inv choice get expr valid look edge act r find agree tags vals
  | demoteAtomic =>
    obtain ⟨_,r⟩ := frame_rest valid.separated look prod
    exact Tagged.demote_step ver idx inv choice get expr valid look edge act r find agree tags vals
  | redeem =>
    obtain ⟨_,r⟩ := frame_rest valid.separated look prod
    exact Tagged.redeem_step ver idx inv choice get expr valid look edge act r tags vals
  | deposit =>
    obtain ⟨_,r⟩ := frame_rest valid.separated look prod
    exact Tagged.deposit_step ver idx inv choice get expr valid look edge act r tags vals
  | reclaimUninit =>
    obtain ⟨_,r⟩ := frame_rest valid.separated look prod
    exact Tagged.lend_uninit ver idx inv choice get expr valid look edge act r tags vals
  | poolNew =>
    obtain ⟨_,r⟩ := frame_rest valid.separated look prod
    exact Tagged.create_pool ver idx inv choice get expr valid look edge act r tags vals
  | poolDestroy =>
    obtain ⟨_,r⟩ := frame_rest valid.separated look prod
    exact Tagged.destroy_pool ver idx inv choice get expr valid look edge act r tags vals
  | splitFields i o fs ds =>
    exact unchanged (split_checked (src := i) (one := o) (fs := fs) (ds := ds) (tags := none) idx
        (schema_ok idx wf.verified) act edge)
      (Tagged.split_checked (src := i) (one := o) (fs := fs) (ds := ds) (tags := none) idx
        (schema_ok idx wf.verified) act edge tags) (fun _ => rfl)
  | splitUninitVariant k n i o tag fs ds =>
    exact unchanged (split_checked (src := i) (one := o) (fs := fs) (ds := ds) (tags := some (k,n,tag)) idx
        (schema_ok idx wf.verified) act edge)
      (Tagged.split_checked (src := i) (one := o) (fs := fs) (ds := ds) (tags := some (k,n,tag)) idx
        (schema_ok idx wf.verified) act edge tags) (fun _ => rfl)
  | joinFields k c m fs ds o d ps =>
    exact update (fun _ => rfl) (Tagged.join_checked (k := k) (c := c) (perm := m) (ps := ps) (one := o)
      (fs := fs) (ds := ds) (dst := d) (tags := none) idx (schema_ok idx wf.verified) act edge tags vals)
  | joinVariant k n c m tag fs ds o d ps =>
    exact update (fun _ => rfl) (Tagged.join_checked (k := k) (c := c) (perm := m) (ps := ps) (one := o)
      (fs := fs) (ds := ds) (dst := d) (tags := some (n,tag)) idx (schema_ok idx wf.verified) act edge tags vals)
  | castMem ty d r ar lr i j =>
    obtain ⟨_,gz,ok⟩ := Tagged.cast_checked (ty := ty) (d := d) (ptr := r) (k := i) (j := j)
      (proofs := some (ar,lr)) idx (schema_ok idx wf.verified) act (fun h => nomatch h) edge tags vals
    refine Tagged.step_frame ver idx inv choice get expr valid look edge ?_ ok
    intro ft
    rw [Conc.ghost,cast_move gz]; rfl
  | uncastMem d r caps =>
    cases caps with
    | none =>
      obtain ⟨_,_,move,ok,same,vs⟩ := Tagged.pool_uncast (next := next) idx (schema_ok idx wf.verified) act edge tags vals
      exact Tagged.step_local ver idx inv choice get expr valid look edge move ok same vs
    | some pair =>
      obtain ⟨i,j⟩ := pair
      obtain ⟨_,gz,ok⟩ := Tagged.cast_checked (ty := byte) (d := d) (ptr := r) (k := i) (j := j)
        (proofs := none) idx (schema_ok idx wf.verified) act (fun _ => rfl) edge tags vals
      refine Tagged.step_frame ver idx inv choice get expr valid look edge ?_ ok
      intro ft
      rw [Conc.ghost,cast_move gz]; rfl
  | dropImm => exact update (fun _ => rfl) (Tagged.drop_imm act edge tags vals)
  | dropBrand => exact update (fun _ => rfl) (Tagged.drop_brand act edge tags vals)
  | brandNew => exact update (fun _ => rfl) (Tagged.new_brand act factor edge tags vals)
  | staticCap => exact update (fun _ => rfl) (Tagged.static_cap valid act factor edge tags vals)
  | dropMem => exact update (fun _ => rfl) (Tagged.drop_mem idx act edge tags vals)
  | dropTag => exact update (fun _ => rfl) (Tagged.drop_tag act edge tags vals)
  | padUninit => exact update (fun _ => rfl) (Tagged.pad_uninit act edge tags vals)
  | uninitPad => exact update (fun _ => rfl) (Tagged.uninit_pad act edge tags vals)
  | castPosVal => exact Tagged.step_cast_pos ver idx inv choice get expr valid look act edge tags vals
  | castPosCap =>
    exact unchanged (cast_cap act edge)
      (Tagged.cast_cap act edge tags) (fun _ => rfl)
  | alignWeaken => exact Tagged.step_weaken ver idx inv choice get expr valid look act edge tags vals
  | alignStep => exact Tagged.step_align_step ver idx inv choice get expr valid look act edge tags vals
  | emptyMem =>
    exact unchanged (empty_mem act edge)
      (Tagged.empty_mem act edge tags) (fun _ => rfl)
  | dupImm =>
    exact unchanged (dup_imm act edge)
      (Tagged.dup_imm act edge tags) (fun _ => rfl)
  | splitCap =>
    exact unchanged (split_cap idx act edge)
      (Tagged.split_cap idx (schema_ok idx ver) act edge tags) (fun _ => rfl)
  | joinCap =>
    exact unchanged (join_cap act edge)
      (Tagged.join_cap idx (schema_ok idx ver) act edge tags) (fun _ => rfl)
  | memSplit =>
    exact unchanged (divide_sound (flag := false) wf idx act edge)
      (Tagged.divide_sound (flag := false) wf idx act edge tags) (fun _ => rfl)
  | joinMem =>
    exact unchanged (append_sound (flag := false) valid idx act edge)
      (Tagged.append_sound (flag := false) valid idx act edge tags) (fun _ => rfl)
  | reclaimSplit =>
    exact unchanged (divide_sound (flag := true) wf idx act edge)
      (Tagged.divide_sound (flag := true) wf idx act edge tags) (fun _ => rfl)
  | joinReclaim =>
    exact unchanged (append_sound (flag := true) valid idx act edge)
      (Tagged.append_sound (flag := true) valid idx act edge tags) (fun _ => rfl)

end LambekSpec
