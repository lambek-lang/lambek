import LambekX86Proof.ValMachOriginBirth
import LambekX86Proof.ValMachPushSuccess
import LambekX86Proof.ValMachRefine
import LambekX86Proof.ValMachCurrentStep

/-! Synchronize a stack push at the checked block boundary. -/
namespace LambekX86Proof.ValMach
open LambekSpec LambekBackend
open LambekBackend.ValMach (Ctx Cursor checkExpr)

variable {low high : Nat}
section
variable {c : Ctx} {p : Prog} {types : RawProgTypes} {r : RawState} {s : MSSAState}
  {a : MSSAMachine} {n align len ptr al : Nat} {rest : MSSAExpr} {e : Expr}
  {x y : Verify.Ctx} {g : RawHeap} {v : Values}

theorem Current.pushSuccess (h : Current p types a r s c x low high)
    (lim : y.vs.size ≤ low) (fresh : c.ready.get ptr = none)
    (st : Storage c.frames.size r s.toMSSACore) (log : r.ioLog = s.ioLog)
    (seg : Segment x y [len,ptr,al]) (zero : c.runtime al = false)
    (clear : c.pending = .nil ∧ c.effects = [] ∧ c.epoch = 0)
    (alloc : request r s n align = some (r.heap.nextLoc,g))
    (safe : Safe p types (stackRaw r e g (reserveAt r s.choice align) n align len ptr al)) :
    let k := reserveAt r s.choice align
    let out := stackRaw r e g k n align len ptr al
    let d := (c.pushed n align len ptr).child
    Current p types a out (stackMach s rest g r.heap.nextLoc k n align ptr c.frames.size) d y low high ∧
      Captures x c r y d out ∧ Retains c s (stackMach s rest g r.heap.nextLoc k n align ptr c.frames.size) := by
  let k := reserveAt r s.choice align
  let out := stackRaw r e g k n align len ptr al
  let m := stackMach s rest g r.heap.nextLoc k n align ptr c.frames.size
  let t := withRoot c n align ptr
  let op := MSSAInstr.movImm (.ofNat n) len
  have more := Extends.alloc alloc
  have bits := (allocationAddress alloc).1
  have made := birth (out := out) (n := .ofNat n) seg zero h.aliases h.bound h.words more bits rfl
  have current : Storage (c.pushed n align len ptr).frames.size out m.toMSSACore :=
    pushStorage st _
  obtain ⟨alEq,ft,ready,_⟩ := stable t op
  have ids := seg.names
  have size := seg.size
  simp only [List.range'_succ,List.length_cons,List.length_nil,List.cons.injEq] at ids size
  have pl : ptr < low := by omega
  have ll : len < low := by omega
  have roots : ReadyRoots t := by
    refine h.roots.insert (j := ptr) rfl (readyBind c [ptr]) ?_
    change (c.ready.put ptr ()).get ptr = some ()
    exact Verify.Table.get_put_same ..
  have origin : Known y t out m.toMSSACore := by
    have root := h.routed.known.born (out := out) (t := m.toMSSACore) (l := r.heap.nextLoc)
      (n := .ofNat n) seg (Nat.le_refl _) rfl (SortedMap.find?_insert_same ..)
      (fun i ne => SortedMap.find?_insert_ne _ _ ne)
    exact root
  have routed : Routed y t out m.toMSSACore := .reset origin clear
  refine ⟨?_,?_,?_⟩
  · apply Current.descend
    refine ⟨⟨made.aliases.change alEq ft rfl,made.bound.change alEq (Nat.le_refl _),made.words,
        routed.add (op := op) (.no (by unfold op; rintro _ _ (eq|eq|⟨_,eq⟩) <;> cases eq)),lim,h.supply.room,?_⟩,safe,h.table.trans (congrArg some ft.symm),h.run,h.mmio,h.quiet,current.lag,
        roots.extend (t := t.add op) (addFrames ..) (by rw [ready]; exact fun _ h => h),
        ((h.range.put ll).put pl).put (d := al) (by omega),h.caps⟩
    intro w₀ hw
    obtain ⟨prev,lenEq,addrEq⟩ := made.before w₀ hw
    obtain ⟨w,fill,real⟩ := h.supply.realize w₀ prev
    have length := (fill.source len ll).trans lenEq
    have address := (fill.source ptr pl).trans addrEq
    obtain ⟨_,block⟩ := real.equations
    have aligned : (w ptr).toNat % align = 0 := by
      rw [address]
      unfold request RawHeap.allocBlock at alloc
      split at alloc <;> try contradiction
      rename_i fits
      have upper : k + n < 2 ^ 64 := fits.2.2.2.2.1
      rw [uint64_toNat_ofNat_lt (show reserveAt r s.choice align < 2 ^ 64 from Nat.lt_of_le_of_lt (Nat.le_add_right k n) upper)]
      exact fits.2.2.2.1
    have tr : Tracks t w out :=
      real.tracked.root more st.levels aligned (by rw [address]; exact bits)
    have initial : Block (ValMach.model a w) w (Within m) ⟨m,0⟩ (finish m t) t := by
      have epoch : t.epoch = 0 := clear.2.2
      rw [finish,epoch]
      exact Block.empty block.facts.root rfl ⟨rfl,rfl⟩ clear.1 clear.2.1 epoch
    refine ⟨w,fill,tr.add (by intro j hd; cases hd; exact .literal),⟨m.attempts,?_⟩,?_⟩
    · rw [current.shadow log]
      exact initial.add (Arithmetic.literal length).obligation
    have ext : Extends s.heap g := st.heap.symm ▸ more
    have write : Update w s.toMSSACore m.toMSSACore [ptr] := by
      constructor
      · intro i mem
        cases List.mem_singleton.mp mem
        rw [MSSACore.word,show m.regs = s.regs.insert ptr (.ptr r.heap.nextLoc 0) from rfl,
          SortedMap.find?_insert_same,address]
        exact bits
      intro i ne old
      have diff : i ≠ ptr := fun eq => ne (List.mem_singleton.mpr eq)
      obtain ⟨val,get,eq⟩ := option_bind_some old
      rw [MSSACore.word,show m.regs = s.regs.insert ptr (.ptr r.heap.nextLoc 0) from rfl,
        SortedMap.find?_insert_ne _ _ diff,get]
      exact ext.bits eq
    intro i hit
    exact real.available.bind write i (ready ▸ hit)
  · have eq := made.captures
    refine ⟨(addChild t op).1,eq.grows,eq.regs,eq.heap,?_⟩
    intro i hit
    change (t.add op).child.ready.get i = some ()
    rw [(addChild t op).2]
    exact readyBind c [ptr] i hit

  intro i hit
  have diff : i ≠ ptr := by intro eq; subst i; rw [fresh] at hit; contradiction
  obtain ⟨_,_,real⟩ := h.model
  have val := real.available i hit
  rw [val]
  obtain ⟨_,get,bits⟩ := option_bind_some val
  have ext : Extends s.heap g := st.heap.symm ▸ more
  refine Option.bind_eq_some_iff.mpr ⟨_,?_,ext.bits bits⟩
  change (s.regs.insert ptr (.ptr r.heap.nextLoc 0)).find? i = _
  rw [SortedMap.find?_insert_ne _ _ diff,get]

end

variable {p : Prog} {types : RawProgTypes} {r root : RawState} {s : MSSAState}
  {a : MSSAMachine} {n align len ptr al cell lo hi brand i j frame mem : Nat}
  {env : Verify.Env} {x y : Verify.Ctx} {c : Ctx} {u z : Cursor} {f : Func} {e : Expr}
  {plan : CertLivePlan} {lp : Labels} {R : RawState → MSSAState → Prop}

theorem Current.push (h : Current p types a r s c x low u.tmp)
    (trail : Trail (source p types a.stackLimit) root r) (io : root.ioLog = s.ioLog)
    (loc : Located p types a.stackLimit plan r c lp)
    (width : p.wordWidth = .w64) (closed : p.hasExtern = false)
    (trace : Traced env f c x r.expr)
    (bound : y.vs.size ≤ low) (grows : Grows env f e)
    (pc : r.expr = .step (.mem (.pushStack n align cell lo hi brand len ptr al i j frame mem)) e)
    (valid : Verify.verifyExpr env f x r.expr = some y)
    (chk : checkExpr c u r.expr s.expr = some z)
    (next : ∀ {out : RawState} {t : MSSAState} {d l}, Located p types a.stackLimit plan out d lp →
      out.ioLog = t.ioLog → Current p types a out t d l low u.tmp → Retains c s t → Flow env f x c r s l d out t →
      out.expr = e → Verify.verifyExpr env f l out.expr = some y → checkExpr d u out.expr t.expr = some z →
      ∃ k, Replay (source p types a.stackLimit) a R out t k) :
    ∃ k, Replay (source p types a.stackLimit) a R root s k := by
  rw [pc,Verify.verifyExpr] at valid
  obtain ⟨l,act,body⟩ := option_bind_some valid
  have ty := act
  rw [Verify.step] at ty
  obtain ⟨seg,wit⟩ := pushTypes ty
  rw [pc] at chk
  obtain ⟨d,rest,check,fresh,checked⟩ := pushChecked chk
  obtain ⟨m,path,done,log,site,_,machine,saved,calls,tag,cap,pres,stored,reset⟩ := h.flush check
  have cur : Current p types a r m d x low u.tmp := reset m.expr
  have obs := running h.raw cur.run log h.mmio
  apply trail.zip path.star io cur.run h.raw (k := 0)
  rcases pushState (a := a) stored cur.safe width closed cur.table cur.raw pc done with
    ⟨go,step⟩|⟨no,blocked⟩|⟨g,alloc,go,step,safe⟩
  · refine .sync obs (c := m.choice) ⟨h.raw,go,h.mmio,List.prefix_refl _⟩ step
      (.done ?_ (by intro h; cases h))
    refine ⟨(by intro eq; cases eq),h.mmio,log,(by intro eq; cases eq),?_⟩
    intro o
    simp [MSSAState.outcome?,mssaRawOutcome,RawState.outcome?,h.mmio,cur.quiet,log]
  · exact .blocked obs no blocked
  have clear : d.pending = .nil ∧ d.effects = [] ∧ d.epoch = 0 := by
    obtain ⟨_,_,real⟩ := h.model
    obtain ⟨_,block⟩ := real.equations
    exact cleared (block.scan check)
  have tr : ∀ ft, TypeReplay.CheckedExpr env f ft x r.expr → TypeReplay.CheckedExpr env f ft l e := by
    intro ft tr
    rw [pc] at tr
    obtain ⟨_,get,_,child⟩ := tr.step_inv
    rw [act] at get
    cases get
    exact child
  have zero : d.runtime al = false := by
    obtain ⟨ft,eq,t⟩ := trace
    have port := (tr ft t).agrees.values _ _ wit
    simp [Ctx.runtime,site.ft,← eq,FuncTypes.toRaw_valTy,port]
    rfl
  let k := reserveAt r m.choice align
  let out := stackRaw r e g k n align len ptr al
  let target := stackMach m rest g r.heap.nextLoc k n align ptr d.frames.size
  obtain ⟨child,keep,holds⟩ := cur.pushSuccess (rest := rest) (Nat.le_trans (grows body) bound) fresh stored log seg zero clear alloc safe
  have adv : Advance (source p types a.stackLimit) r out m.choice :=
    ⟨h.raw,go,h.mmio,List.prefix_refl _⟩
  have same : SameSite d (d.pushed n align len ptr) :=
    (SameSite.trans (b := d.pushed n align len ptr)
      (t := withRoot d n align ptr) ⟨rfl,rfl,rfl,rfl,rfl⟩ (sameAdd _ _))
  have cursor := loc.step (site.trans same) adv pc rfl rfl
  have flow : Flow env f x c r s l (d.pushed n align len ptr).child out target := by
    refine ⟨cap.trans keep,rfl,rfl,machine,rfl,rfl,saved,seg.ctrl,?_,⟨rfl,calls⟩,?_⟩
    · exact (childTag _ _).trans ((addTag (withRoot d n align ptr) _).trans tag)
    rintro ⟨ft,eq,src⟩
    exact ⟨ft,eq.trans (cap.trans keep).ft.symm,tr ft src⟩
  obtain ⟨_,more⟩ := next (t := target) cursor log child (pres.trans holds cap.ready) flow rfl body checked
  exact .sync obs adv step more

end LambekX86Proof.ValMach
