import LambekX86Proof.ValMachPopType
import LambekX86Proof.ValMachOpenTypes
import LambekX86Proof.ValMachPackTypes
import LambekX86Proof.ValMachCutTypes
import LambekX86Proof.ValMachBinary
import LambekX86Proof.ValMachMeasure
import LambekX86Proof.ValMachBind
import LambekX86Proof.ValMachGhostType

/-! SSA freshness at branch entries. Verification reserves all arm binders
before checking a child, and unwinding edits preserves the array size. -/
namespace LambekX86Proof.ValMach
open LambekSpec LambekBackend

open LambekSpec.Verify
variable {env : Env} {f : Func} {x y : Ctx} {e : Expr} {es : List Expr} {arms : List Arm}

theorem unwindSize (x : Ctx) (sc prev) : (x.unwind sc prev).vs.size = x.vs.size := by
  have same (a : Ctx.Arrays) (xs : List Edit) :
      (xs.foldl Ctx.restore a).1.size = a.1.size := by
    induction xs generalizing a with
    | nil => rfl
    | cons i xs ih =>
      rw [List.foldl_cons,ih]
      cases i <;> simp [Ctx.restore]
  exact same x.arrays x.undo

theorem activateSize {arm} (ok : activate x arm = some y) : y.vs.size = x.vs.size := by
  have take {a b : Ctx} {xs : List Nat}
      (fold : xs.foldlM (fun u i => do return (← u.take i).2) a = some b) :
      b.vs = a.vs := by
    induction xs generalizing a with
    | nil => cases fold; rfl
    | cons i xs ih =>
      rw [List.foldlM_cons] at fold
      obtain ⟨_,act,fold⟩ := option_bind_some fold
      obtain ⟨⟨_,t⟩,get,act⟩ := option_bind_some act
      cases act
      exact (ih fold).trans (Ctx.take_preserves_vs get)
  have size (a : Array (Option V)) (ps : ValPorts) :
      (ps.foldl installPort a).size = a.size := by
    induction ps generalizing a with
    | nil => rfl
    | cons i ps ih => rw [List.foldl_cons,ih,installPort,Array.size_setIfInBounds]
  obtain ⟨_,_,fold,vs,_⟩ := activate_inv ok
  rw [vs,size,take fold]

theorem reserveSize (ok : arms.foldlM reserve x = some y) : x.vs.size ≤ y.vs.size := by
  induction arms generalizing x with
  | nil => cases ok; exact Nat.le_refl _
  | cons a arms ih =>
    rw [List.foldlM_cons] at ok
    obtain ⟨_,act,ok⟩ := option_bind_some ok
    exact Nat.le_trans (reserve_inv act).1.vs (ih ok)

theorem reserveLoop (ok : arms.foldlM reserve x = some y) : targets y = targets x := by
  induction arms generalizing x with
  | nil => cases ok; rfl
  | cons a arms ih =>
    rw [List.foldlM_cons] at ok
    obtain ⟨_,act,ok⟩ := option_bind_some ok
    have eq := congrArg (fun sc : Scope => (sc.loop,sc.joins)) (reserve_inv act).2.1
    exact (ih ok).trans eq

theorem foldLoop {α : Type} (ls : List α) (op : Ctx → α → Ctx)
    (stable : ∀ t i, targets (op t i) = targets t) (x : Ctx) :
    targets (ls.foldl op x) = targets x := by
  induction ls generalizing x with
  | nil => rfl
  | cons i ls ih => rw [List.foldl_cons,ih,stable]

theorem activateLoop {arm} (ok : activate x arm = some y) : targets y = targets x := by
  have move {xs : List Nat} {s t : Ctx}
      (run : xs.foldlM (fun u i => do return (← u.take i).2) s = some t) : targets t = targets s := by
    induction xs generalizing s with
    | nil => cases run; rfl
    | cons i xs ih =>
      rw [List.foldlM_cons] at run
      obtain ⟨_,act,rest⟩ := option_bind_some run
      obtain ⟨⟨_,_⟩,take,act⟩ := option_bind_some act
      obtain ⟨_,_,take⟩ := option_bind_some take
      cases take
      cases act
      have eq := ih rest
      exact eq
  obtain ⟨_,_,ok⟩ := option_bind_some ok
  obtain ⟨_,moves,ok⟩ := option_bind_some ok
  cases ok
  rw [foldLoop _ _ (by intro t i; cases i; rfl),foldLoop _ _ (by intro t i; cases i; rfl)]
  have eq := move moves
  exact eq

open TypeReplay (CheckedArms CheckedExpr)

theorem branchTrace {q a u} (nar : narrow env x es.length q = some (u,arms))
    (res : arms.foldlM reserve u = some a) {ft}
    (trace : CheckedExpr env f ft x (.branch q es)) : CheckedArms env f ft a es arms := by
  obtain ⟨_,_,_,ok,_,fold,_,body⟩ := trace.branch_inv
  rw [nar] at ok
  cases ok
  rw [res] at fold
  cases fold
  exact body

def Grows (env : Env) (f : Func) (e : Expr) :=
  ∀ {x y}, verifyExpr env f x e = some y → x.vs.size ≤ y.vs.size

theorem armsSize (ok : verifyArms env f x es arms = some y)
    (all : ∀ a ∈ es, Grows env f a) :
    x.vs.size ≤ y.vs.size ∧ ∀ i e, listGet es i = some e →
      e ∈ es ∧ ∃ (a b : Ctx), x.vs.size ≤ a.vs.size ∧ b.vs.size ≤ y.vs.size ∧ verifyExpr env f a e = some b ∧
        targets a = targets x ∧ (∀ ft, CheckedArms env f ft x es arms → CheckedExpr env f ft a e) := by
  induction es generalizing arms x with
  | nil =>
    cases arms <;> cases ok
    exact ⟨Nat.le_refl _,by intro i e h; cases h⟩
  | cons a es ih =>
    cases arms with
    | nil => contradiction
    | cons arm arms =>
      rw [verifyArms] at ok
      obtain ⟨v,start,ok⟩ := option_bind_some ok
      obtain ⟨b,body,ok⟩ := option_bind_some ok
      have size := all a (.head _) body
      rw [activateSize start] at size
      obtain ⟨le,tail⟩ := ih ok (fun e mem => all e (.tail _ mem))
      rw [unwindSize] at le tail
      refine ⟨Nat.le_trans size le,?_⟩
      intro i e get
      cases i with
      | zero =>
        cases get
        exact ⟨.head _,_,_,by rw [activateSize start]; exact Nat.le_refl _,le,body,activateLoop start,by
          intro ft trace
          cases trace with
          | cons _ activate checked _ _ =>
            rw [start] at activate
            cases activate
            exact checked⟩
      | succ i =>
        obtain ⟨mem,_,_,bound,upper,good,loop,valid⟩ := tail i e get
        exact ⟨.tail _ mem,_,_,Nat.le_trans size bound,upper,good,loop,by
          intro ft trace
          cases trace with
          | cons _ activate checked verified more =>
            rw [start] at activate
            cases activate
            rw [body] at verified
            cases verified
            exact valid ft more⟩

theorem switchCheck {j n} (ok : verifyExpr env f x (.branch (.brSwitch j n) es) = some y) :
    ∃ a arms, x.vs.size ≤ a.vs.size ∧ verifyArms env f a es arms = some y ∧ targets a = targets x ∧
      ∀ ft, CheckedExpr env f ft x (.branch (.brSwitch j n) es) → CheckedArms env f ft a es arms := by
  rw [verifyExpr] at ok
  obtain ⟨⟨_,arms⟩,nar,ok⟩ := option_bind_some ok
  have original := nar
  rw [narrow] at nar
  obtain ⟨_,_,nar⟩ := option_bind_some nar
  split at nar <;> try contradiction
  obtain ⟨_,_,nar⟩ := option_bind_some nar
  cases nar
  obtain ⟨_,res,ok⟩ := option_bind_some ok
  exact ⟨_,_,reserveSize res,ok,reserveLoop res,fun _ => branchTrace original res⟩

theorem refineCheck {q j d} (sh : Refine q j d)
    (ok : verifyExpr env f x (.branch q es) = some y) :
    ∃ a dst, d = x.vs.size ∧ a.vs.size = d+1 ∧ verifyArms env f a es (specs d dst) = some y ∧
      targets a = targets x ∧ ∀ ft, CheckedExpr env f ft x (.branch q es) → CheckedArms env f ft a es (specs d dst) := by
  rw [verifyExpr] at ok
  obtain ⟨⟨_,_⟩,nar,ok⟩ := option_bind_some ok
  obtain ⟨_,dst,rfl,_,rfl,_⟩ := sh.binders nar
  obtain ⟨_,res,ok⟩ := option_bind_some ok
  obtain ⟨fresh,sz⟩ := specsReserve res
  exact ⟨_,_,fresh,sz,ok,reserveLoop res,fun _ => branchTrace nar res⟩

theorem bindTargets {ps : ValPorts} {ks : CapPorts} {z : Ctx}
    (vs : ps.foldlM (fun t p => t.bindV p.1 p.2) x = some z)
    (cs : ks.foldlM (fun t p => t.bindC p.1 p.2) z = some y) :
    targets y = targets x := by
  have vloop {a b : Ctx} {ps : ValPorts}
      (fold : ps.foldlM (fun t p => t.bindV p.1 p.2) a = some b) : targets b = targets a := by
    induction ps generalizing a with
    | nil => cases fold; rfl
    | cons i ps ih =>
      rw [List.foldlM_cons] at fold
      obtain ⟨_,put,tail⟩ := option_bind_some fold
      obtain ⟨_,_,put⟩ := option_bind_some put
      cases put
      have eq := ih tail
      exact eq
  have cloop {a b : Ctx} {ps : CapPorts}
      (fold : ps.foldlM (fun t p => t.bindC p.1 p.2) a = some b) : targets b = targets a := by
    induction ps generalizing a with
    | nil => cases fold; rfl
    | cons i ps ih =>
      rw [List.foldlM_cons] at fold
      obtain ⟨_,put,tail⟩ := option_bind_some fold
      have eq := ih tail
      obtain ⟨_,_,put⟩ := option_bind_some put
      dsimp only at put
      split at put <;> (repeat obtain ⟨_,_,put⟩ := option_bind_some put) <;> cases put <;> exact eq
  exact (cloop cs).trans (vloop vs)

theorem callerPorts {k xs cs ds es σ q}
    (act : caller env x k xs cs ds es σ q = some y) :
    ∃ sig fs τ ps a b, resolve env x σ k = some (sig,fs) ∧
      List.map Prod.fst ps = ds ∧ List.map Prod.snd ps = sig.retVals.map (CallSubst.substVal τ) ∧
      Verify.Ctx.vs a = x.vs ∧ Verify.Ctx.vs b = y.vs ∧
      List.foldlM (fun t p => t.bindV p.1 p.2) a ps = some b ∧ targets y = targets x := by
  obtain ⟨⟨sig,fs⟩,get,act⟩ := option_bind_some act
  obtain ⟨z,arg,out⟩ := option_bind_some act
  iterate 2 obtain ⟨_,_,arg⟩ := option_bind_some arg
  have move := SoundnessControl.Transfer.splitEdit arg
  obtain ⟨ren,_,out⟩ := option_bind_some out
  obtain ⟨_,fresh,out⟩ := option_bind_some out
  obtain ⟨_,vals,out⟩ := option_bind_some out
  obtain ⟨_,_,caps⟩ := option_bind_some out
  obtain ⟨_,len,vs⟩ := option_bind_some vals
  obtain ⟨_,_,ks⟩ := option_bind_some caps
  have eq := Nat.beq_eq.mp (guarded len)
  have both {us : List Nat} {ts : List V} (len : us.length = ts.length) :
      (us.zip ts).map Prod.fst = us ∧ (us.zip ts).map Prod.snd = ts := by
    induction us generalizing ts with
    | nil => cases ts <;> cases len; exact ⟨rfl,rfl⟩
    | cons i us ih =>
      cases ts with
      | nil => contradiction
      | cons t ts =>
        obtain ⟨l,r⟩ := ih (Nat.succ.inj len)
        simp only [List.zip_cons_cons,List.map_cons,l,r,and_self]
  have same := (Ctx.fresh_inv fresh).2.2
  refine ⟨sig,fs,combine σ ren,_,_,_,get,(both eq).1,(both eq).2,?_,(capSize ks).symm,vs,?_⟩
  · exact (congrArg Ctx.vs same).trans move.1
  have old := congrArg targets same
  exact (bindTargets vs ks).trans (old.trans (Prod.ext move.2.2.2.1 move.2.2.1))

theorem bindLoop {ps ks q tc tp}
    (act : bindPorts env x ps ks q tc tp = some y) :
    x.vs.size ≤ y.vs.size ∧ targets y = targets x := by
  obtain ⟨_,fresh,act⟩ := option_bind_some act
  obtain ⟨_,_,act⟩ := option_bind_some act
  obtain ⟨_,vs,cs⟩ := option_bind_some act
  have init := (Ctx.fresh_inv fresh).2.2
  have len := (portBounds vs).1
  have loop := bindTargets vs cs
  rw [capSize cs]
  rw [init] at len loop
  exact ⟨len,loop⟩

end LambekX86Proof.ValMach
