import LambekX86Proof.ValMachPodTest
import LambekX86Proof.ValMachCall

/-! Enter the typed pool arm by copying the pointer and dividing the
byte count. The rejected arm introduces neither value. -/
namespace LambekX86Proof.ValMach
open LambekSpec LambekBackend
open LambekBackend.ValMach (Ctx)

variable {p : Prog} {types : RawProgTypes} {x last l : Verify.Ctx} {env : Verify.Env} {f : Func}
  {es : List Expr} {j n d dl stride : Nat} {r : RawState} {c : Ctx} {t : Verify.E}

theorem podResult {val w bits}
    (read : RawMachine.word r n = some w) (get : r.regs.find? j = some val)
    (value : mssaBits r.heap val = some bits) (pos : 0 < stride)
    (pj : j < x.vs.size) (pn : n < x.vs.size)
    (fresh : d = x.vs.size) (next : dl = x.vs.size + 1) (le : x.vs.size + 2 ≤ l.vs.size) :
    Batch x c r l ((c.add (.movReg (c.reg j) d)).divide n stride dl)
      (RawMachine.put (RawMachine.put r d val) dl (RawMachine.num (w.toNat / stride))) := by
  have ptr : Batch x c r (frontier dl) (c.add (.movReg (c.reg j) d)) (RawMachine.put r d val) := by
    apply Batch.slot (by omega) (by rw [frontier_size]; omega) value (.copy get pj)
    intro v hv al bd eq
    exact .mov (eq.trans (hv.bits al bd get value pj).symm)
  have read' : RawMachine.word (RawMachine.put r d val) n = some w := by
    rw [RawMachine.word,RawMachine.put,SortedMap.find?_insert_ne _ _ (show n ≠ d by omega)]
    exact read
  exact ptr.trans (Batch.quotient read' (by rw [frontier_size]; omega) pos
    (by rw [frontier_size]; exact Nat.le_refl _) (by omega))

theorem podInfo (img : c.p = p) (index : Verify.index p = some env)
    (width : p.wordWidth = .w64) (safe : Safe p types r)
    (words : ∃ v, WordEnv r v) (aliases : Aliases c r)
    (trace : Traced env f c x (.branch (.brPoolCastPod t j n d dl) es))
    (valid : Verify.verifyExpr env f x (.branch (.brPoolCastPod t j n d dl) es) = some last)
    (shape : ∀ e ∈ es, ScalarTree e) :
    BranchInfo p c env f x last r (.brPoolCastPod t j n d dl) es := by
  intro k out e pick nar
  rw [Verify.verifyExpr] at valid
  obtain ⟨⟨y,_⟩,test,rest⟩ := option_bind_some valid
  obtain ⟨eq,_,_,_,_,_,_,ptr,len,pod,_,rfl⟩ := podType test
  subst y
  obtain ⟨_,fold,arms⟩ := option_bind_some rest
  obtain ⟨fresh,sz⟩ := reserved fold (by simp)
  change [d,dl] = List.range' x.vs.size 2 at fresh
  simp only [List.range'_succ,List.cons.injEq] at fresh
  change _ = x.vs.size + 2 at sz
  obtain ⟨mem,l,b,le,upper,body,same,tr⟩ := (armsSize arms (fun e m => (shape e m).grows)).2 k e pick
  rw [sz] at le
  have grow : x.vs.size ≤ l.vs.size := by omega
  obtain ⟨s,a,w,z,size,align,read,addr,arm,result⟩ := podRun width nar
  have heap := safe.geometry
  rw [width] at heap
  have cond : TestInfo p c x r (.brPoolCastPod t j n d dl) (es.length-1) k := by
    rw [arm]
    exact podTest img heap size align read addr
  refine ⟨mem,l,b,upper,body,same.trans (reserveLoop fold),fun ft h => tr ft (branchTrace test fold h),?_⟩
  rcases result with ⟨rfl,rfl⟩|⟨val,rfl,get,rfl⟩
  · refine ⟨rfl,rfl,?_,cond⟩
    intro t u z b erased _ _ _ en
    cases erased
    · cases en; exact ⟨rfl,Batch.grow _ t grow⟩
    cases en
  refine ⟨rfl,rfl,?_,cond⟩
  intro ctx u v dst erased site _ _ en
  have size' : t.byteSize? .w64 ctx.p.schema = some s := by rw [site.image,img,size]
  have pos := podPositive index (safe.schema index)
    (by rw [← (Verify.index_sound index).prog]; exact pod : t.isPod p.schema = true)
    (by rw [width,size] : t.byteSize? p.wordWidth p.schema = some s)
  obtain ⟨w',hv⟩ := words
  have bits : mssaBits r.heap val = some (w' j) := by
    rcases hv _ _ get with hit|rfl
    · exact hit
    obtain ⟨ft,eq,trace⟩ := trace
    have zero := aliases.proof j get
    simp [Ctx.runtime,← eq,FuncTypes.toRaw_valTy,trace.agrees.values _ _ ptr] at zero
    cases zero
  have ok := podResult (l := l) (c := ctx) read get bits pos (valBound ptr) (valBound len)
    fresh.1 fresh.2.1 le
  cases erased <;> simp [Ctx.entry,size',guard] at en <;> obtain ⟨rfl,rfl⟩ := en <;> exact ⟨rfl,ok⟩

end LambekX86Proof.ValMach
