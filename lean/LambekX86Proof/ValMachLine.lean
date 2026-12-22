import LambekX86Proof.ValMachSplitIndex
import LambekX86Proof.ValMachOffsetStep
import LambekX86Proof.ValMachBirth

/-! Local synchronization for source definitions whose selected code
also advances the supply of private registers. -/
namespace LambekX86Proof.ValMach
open LambekSpec LambekBackend
open LambekBackend.ValMach (Ctx Cursor)

variable {a : MSSAMachine} {s : MSSAState} {c t : Ctx} {r out : RawState} {x y : Verify.Ctx}
  {low high next i n j k ptr d lo hi stride l o : Nat} {u w : UInt64}
  {env : Verify.Env} {f : Func} {e : Expr} {cur endCur : Cursor}

structure StableContext (c t : Ctx) : Prop where
  same : SameSite c t
  tag : marks t = marks c
  frames : t.frames = c.frames
  ready : t.ready = c.ready
  aliases : t.aliases = c.aliases
  routed : ∀ {x r s}, Routed x c r s → Routed x t r s

theorem StableContext.add (c : Ctx) (op : MSSAInstr)
    (no : ∀ i d, ¬Moves op i d) : StableContext c (c.add op) :=
  ⟨sameAdd ..,addTag ..,addFrames ..,(stable ..).2.2.1,(stable ..).1,fun h => h.add (.no no)⟩

theorem StableContext.trans {b} (first : StableContext c b) (last : StableContext b t) :
    StableContext c t :=
  ⟨⟨last.same.ft.trans first.same.ft,last.same.fid.trans first.same.fid,
    last.same.path.trans first.same.path,last.same.plan.trans first.same.plan,
    last.same.image.trans first.same.image⟩,last.tag.trans first.tag,last.frames.trans first.frames,
   last.ready.trans first.ready,last.aliases.trans first.aliases,fun h => last.routed (first.routed h)⟩

structure Line (x : Verify.Ctx) (c : Ctx) (r : RawState) (high : Nat)
    (y : Verify.Ctx) (t : Ctx) (out : RawState) (next : Nat) : Prop where
  same : SameSite c t
  tag : marks t = marks c
  frames : t.frames = c.frames
  cap : Captures x c r y t out
  state : {out with regs := r.regs} = r
  run : ∀ {a s low}, y.vs.size ≤ low → Local a r s c x low high → Local a out s t y low next

theorem Batch.line (b : Batch x c r y t out) : Line x c r high y t out high :=
  ⟨b.same,b.tag,b.frames,b.cap,b.state,fun lim old => b.run lim old⟩

theorem Batch.suffix {b : Ctx} {z : Verify.Ctx} {middle : RawState} {val word}
    (head : Batch x c r z b middle)
    (ctx : StableContext b t) (fresh : d = z.vs.size) (le : d < y.vs.size)
    (bits : mssaBits middle.heap val = some word)
    (run : ∀ {a s low}, y.vs.size ≤ low → Local a r s c x low high →
      Supply a s t (RawMachine.put middle d val) y low next) :
    Line x c r high y t (RawMachine.put middle d val) next := by
  have grow : z.vs.size ≤ y.vs.size := by omega
  refine ⟨⟨ctx.same.ft.trans head.same.ft,ctx.same.fid.trans head.same.fid,
    ctx.same.path.trans head.same.path,ctx.same.plan.trans head.same.plan,
    ctx.same.image.trans head.same.image⟩,ctx.tag.trans head.tag,ctx.frames.trans head.frames,
    head.cap.trans (.install ctx.same.ft fresh le rfl (.refl _) ctx.ready),head.state,?_⟩
  intro a s low lim h
  have mid := head.run (Nat.le_trans grow lim) h
  obtain ⟨_,env⟩ := mid.words
  have nz : val ≠ .zeroSlot := by intro eq; rw [eq] at bits; cases bits
  have al : Aliases b (RawMachine.put middle d val) :=
    mid.aliases.extra mid.bound (Nat.le_of_eq fresh.symm) fun eq => False.elim (nz eq)
  exact ⟨al.change ctx.aliases ctx.same.ft rfl,mid.bound.change ctx.aliases grow,
    env.put bits d,ctx.routed (mid.routed.put (Nat.le_of_eq fresh.symm) le),run lim h⟩

theorem Line.splitIndex {pre one post m}
    (run : Verify.memory env x (.splitIdxPos pre one post m k i n) = some y)
    (trace : Traced env f c y e)
    (idx : RawMachine.word r i = some u) (len : RawMachine.word r n = some w)
    (lt : u.toNat < w.toNat) :
    Line x c r high y ((c.identity i pre).split high (c.reg i) (c.reg n) post)
      (idxResult r u w pre one post) (high+1) := by
  obtain ⟨_,_,_,_,ti,seg,start,proof⟩ := idxTypes run
  have rt : c.runtime pre = true := by simp [Ctx.runtime,trace.values start]; rfl
  have zero : (c.identity i pre).runtime one = false := by
    simp [Ctx.runtime,(sameIdentity ..).ft,trace.values proof,ValTy.isZeroSlot]
  have ids := seg.names
  have size := seg.size
  simp only [List.range'_succ,List.length_cons,List.length_nil,List.cons.injEq] at ids size
  have first := Batch.copy (nz := false) (y := frontier one) ids.1
    (by rw [frontier_size]; omega) rt (valBound ti) idx
  have mid := first.trans (Batch.proof (y := frontier post)
    (by rw [frontier_size]; omega) (by rw [frontier_size]; omega) zero)
  refine mid.suffix ((StableContext.add _ _ (by rintro _ _ (eq|eq|⟨_,eq⟩) <;> cases eq)).trans
      (.add _ _ (by rintro _ _ (eq|eq|⟨_,eq⟩) <;> cases eq))) (frontier_size post).symm
    (by omega) (word := .ofNat (w.toNat-u.toNat-1)) rfl ?_
  intro a s low bound h
  exact h.supply.splitIndex h.aliases h.bound run trace bound idx len lt

theorem StableContext.offset (sel : c.offset cur ptr n stride d = (t,endCur)) :
    StableContext c t := by
  by_cases direct : DirectOffset c n stride
  · obtain ⟨_,eq,_⟩ := directOffset (p := ptr) (u := cur) (d := d) direct
    rw [eq] at sel
    cases sel
    exact .add _ _ (by rintro _ _ (eq|eq|⟨_,eq⟩) <;> cases eq)
  have no := not_or.mp direct
  have none : c.literal (c.reg n) = none := by
    cases e : c.literal (c.reg n) with
    | none => rfl
    | some k => exact False.elim (no.1 (by rw [e]; rfl))
  unfold Ctx.offset at sel
  simp only [none] at sel
  let scale := scaledIndex c (c.reg n) stride
  change (if [1,2,4,8].contains scale.2 then (c.add (.leaAddr (.sib (c.reg ptr) scale.1 scale.2 0) d),cur)
    else ((c.add (.aluImm .mul .u64 (.ofNat stride) (c.reg n) cur.tmp)).add
      (.alu .add .u64 (c.reg ptr) cur.tmp d),{cur with tmp := cur.tmp+1})) = (t,endCur) at sel
  rw [ite_eq_right no.2] at sel
  cases sel
  exact (StableContext.add _ _ (by rintro _ _ (eq|eq|⟨_,eq⟩) <;> cases eq)).trans
      (.add _ _ (by rintro _ _ (eq|eq|⟨_,eq⟩) <;> cases eq))

theorem Line.partition {b : AllocBlock}
    (names : Segment x y [lo,hi]) (src : ptr < x.vs.size) (len : n < x.vs.size)
    (raw : r.regs.find? ptr = some (.ptr l o)) (read : RawMachine.word r n = some w)
    (blk : r.heap.getBlock l = some b) (le : o+stride*w.toNat ≤ b.size)
    (sel : (c.add (.movReg (c.reg ptr) lo)).offset cur ptr n stride hi = (t,endCur)) :
    Line x c r cur.tmp y t (splitPtr r lo hi l o (stride*w.toNat)) endCur.tmp := by
  obtain ⟨old,bits⟩ := ptrAt (r := r) blk le
  have ids := names.names
  have size := names.size
  simp only [List.length_cons,List.length_nil,List.range'_succ,List.cons.injEq] at ids size
  have lt : lo < (frontier hi).vs.size := by rw [frontier_size]; omega
  have first := Batch.slot (x := x) (c := c) (i := .movReg (c.reg ptr) lo)
    (by omega) lt old (.copy raw src) (fun _ sc al bd dst => Arithmetic.mov (dst.trans (sc.bits al bd raw old src).symm))
  refine first.suffix (.offset sel) (frontier_size hi).symm (by omega) bits ?_
  intro a s low limit h
  exact h.supply.partition h.aliases h.bound names src len raw read blk le limit sel

end LambekX86Proof.ValMach
