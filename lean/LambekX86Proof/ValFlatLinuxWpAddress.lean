import LambekX86Proof.ValFlatStackFaultDispatch

/-! A gap alone does not imply a canonical address on a four-level host.
WriteAt holds for *every* choice, so it suffices to follow one branch up
to the first request other than a choice. This is a syntactic inversion,
independent of which choices the host admits. -/
namespace LambekX86Proof.Flat.StackFault
open X86 X86.User X86.Sem X86.Insn

namespace First
variable {α β : Type} {h : UserConfig} {r : Regs} {env : Env}

def Canon (h : UserConfig) (a : U64) := canonicalAt (if h.la57 then 57 else 48) a = true

inductive Head (h : UserConfig) (P : α → Prop) : Prog α → Prop
  | ret {a} (ok : P a) : Head h P (.ret a)
  | exit {e} : Head h P (.exit e)
  | pick {d : Choice} {k : Bool → Prog α} (b : Bool) (next : Head h P (k b)) :
      Head h P (.ask (.choice d) k)
  | addr {la acc k} (valid : Canon h la) : Head h P (.ask (.translate la acc) k)
  | any {n k} : Head h P (.ask (.any n) k)
  | msr {i k} : Head h P (.ask (.platform (.readMsr i)) k)
  | fence {f k} : Head h P (.ask (.fence f) k)

theorem Head.canon {sp : U64} {t : Prog α} {P} (hd : Head h P t) (hit : WriteAt sp t) :
    Canon h sp := by
  induction hd with
  | pick b _ ih => cases hit with | choice all => exact ih (all b)
  | addr valid => cases hit; exact valid
  | _ => cases hit

theorem Head.bind {t : Prog α} {k : α → Prog β} {P Q} (hd : Head h P t)
    (tail : ∀ a, P a → Head h Q (k a)) : Head h Q (t.bind k) := by
  induction hd with
  | ret ok => exact tail _ ok
  | pick b _ ih => exact .pick b ih
  | addr ok => exact .addr ok
  | any => exact .any
  | msr => exact .msr
  | fence => exact .fence
  | exit => exact .exit

/-- A path through choices only. -/
inductive Path : Prog α → Prog α → Prop
  | refl {t} : Path t t
  | pick {d : Choice} {k : Bool → Prog α} {t} (b : Bool) (rest : Path (k b) t) :
      Path (.ask (.choice d) k) t

theorem Path.bind {s t : Prog α} {f : α → Prog β} (p : Path s t) :
    Path (s.bind f) (t.bind f) := by
  induction p with
  | refl => exact .refl
  | pick b _ ih => exact .pick b ih

theorem Path.attempt {s t : Prog α} (p : Path s t) : Path s.attempt t.attempt := by
  induction p with
  | refl => exact .refl
  | pick b _ ih => exact .pick b ih

theorem Path.thenPath {s t u : Prog α} (p : Path s t) (q : Path t u) : Path s u := by
  induction p with
  | refl => exact q
  | pick b _ ih => exact .pick b (ih q)

theorem Path.head {s t : Prog α} {P} (p : Path s t) (ok : Head h P t) : Head h P s := by
  induction p with
  | refl => exact ok
  | pick b _ ih => exact .pick b (ih ok)

theorem Path.seq {m : Sem α} {k : α → Sem β} {a r' t}
    (p : Path (m env r) (.ret (a,r'))) (q : Path (k a env r') t) :
    Path ((m >>= k) env r) t := p.bind.thenPath q

theorem Path.skip {b d m} : Path (whenShownIf d b m env r) (.ret ((),r)) := by
  cases b
  · exact .refl
  exact .pick false .refl

private theorem linear (o : Ordinary h r) (s off n kind) :
    (∃ la, Canon h la ∧ Path (linearAddress s off n kind env r) (.ret (la,r))) ∨
      ∃ e, Path (linearAddress s off n kind env r) (.exit (.raise e)) := by
  have tags := o.system.noPointerMasking
  have switches := o.system.noKernelSwitches
  simp only [Bool.or_eq_false_iff] at tags switches
  have bare : r.ignoresTags = false := by simp [Regs.ignoresTags,tags,switches]
  let a := Segmentation.start r s off
  have eq : Segmentation.linear r s off n kind = Segmentation.checked r s a n := by
    simp [Segmentation.linear,o.mode,Segmentation.flat,bare,a]
  unfold linearAddress
  rw [bind_done (m := regs) rfl rfl,eq]
  unfold Segmentation.checked
  split
  next valid =>
    have can := (Bool.and_eq_true_iff.mp valid).1
    rw [Segmentation.canonical,Cr4.linearBits,o.system.la57] at can
    have last : ∀ b : Bool, (∃ la, Canon h la ∧ Path
        ((Sem.when b (checkLass s a n kind) >>= fun _ => pure a) env r) (.ret (la,r))) ∨
        ∃ e, Path ((Sem.when b (checkLass s a n kind) >>= fun _ => pure a) env r)
          (.exit (.raise e)) := by
      intro b
      cases b
      · exact .inl ⟨a,can,.refl⟩
      simp only [Sem.when,↓reduceIte,checkLass,Bind.bind,regs,programAccess,Prog.bind,pure,raiseIf]
      cases test : Segmentation.lassViolation r
        ⟨kind,if r.inUserMode then .user else .supervisor r.systemFlags.ac,r.addressWidth⟩ a n
      case true => exact .inr ⟨_,.refl⟩
      exact .inl ⟨a,can,.refl⟩
    rcases last (kind != .execute) with ⟨la,c,p⟩ | ⟨e,p⟩
    · exact .inl ⟨la,c,.seq .refl (.seq .skip (.seq .skip (.seq .skip p)))⟩
    exact .inr ⟨e,.seq .refl (.seq .skip (.seq .skip (.seq .skip p)))⟩
  exact .inr ⟨_,.refl⟩

private theorem pages {a : U64} (can : Canon h a) (n kind) (P : Loc → Prop) :
    Head h P (Physical.locate a n ⟨kind,.user,.b64⟩) := by
  rw [Physical.locate]
  dsimp only
  split
  · rw [Physical.locateLines]
    dsimp only
    split
    · rw [Physical.locateInPage, Physical.translate,wrap64]
      exact .addr can
    refine .pick false ?_
    change Head h P (Physical.locateInPage a n _)
    rw [Physical.locateInPage, Physical.translate,wrap64]
    exact .addr can
  refine Head.bind (P := fun _ => False) ?_ nofun
  refine Head.bind (P := fun _ => False) ?_ nofun
  rw [Prog.parAll,Prog.reorders]
  split
  · simp only [bind,pure,Prog.bind,Bool.false_eq_true,ite_false,Prog.mapM]
    rw [Physical.locateInPage, Physical.translate,wrap64]
    exact .addr can
  refine .pick false ?_
  simp only [Prog.mapM,Physical.locateInPage,Physical.translate,wrap64]
  exact .addr can

/-- Before any translation we may compose prefixes as long as each
return preserves ordinary user mode. -/
def Good (m : Sem α) : Prop :=
  ∀ (env : Env) (r : Regs) {h : UserConfig}, Ordinary h r →
    Head h (fun x => Ordinary h x.2) (m env r)

/-- The selected branch reaches an exit or a non-choice request before
returning. It can be followed by an arbitrary continuation. -/
def Stops (m : Sem α) : Prop :=
  ∀ (env : Env) (r : Regs) {h : UserConfig}, Ordinary h r →
    Head h (fun _ => False) (m env r)

variable {m : Sem α} {k : α → Sem β}

theorem Good.bind (first : Good m) (tail : ∀ a, Good (k a)) : Good (m >>= k) :=
  fun env r _ o => (first env r o).bind fun x next => tail x.1 env x.2 next

theorem Stops.bind (first : Stops m) : Stops (m >>= k) :=
  fun env r _ o => (first env r o).bind (fun _ bad => bad.elim)

theorem Good.stop (first : Stops m) : Good m := by
  intro env r h o
  rw [← Prog.bind_done (m env r)]
  exact (first env r o).bind (fun _ bad => bad.elim)

theorem Good.endBind (first : Stops m) : Good (m >>= k) := .stop first.bind

theorem Stops.locate (s off n kind) : Stops (Sem.locate s off n kind) := by
  intro env r h o
  have aligned (a) : checkAlignment a n env r = .ret ((),r) := by
    refine bind_done (m := regs) rfl ?_
    simp [checksAlignment,o.user.noAlignment,Sem.when]
    rfl
  rcases linear (env := env) o s off n kind with ⟨a,c,path⟩ | ⟨e,path⟩
  · have done : Path (attempt (linearAddress s off n kind) env r) (.ret (.inr a,r)) :=
      path.bind.attempt.bind
    have p : Path (linearAligned s off n kind env r) (.ret (a,r)) :=
      .seq done (.seq (by rw [aligned]; exact .refl) .refl)
    apply Path.head p.bind
    change Head _ _ (locatePages a n kind env r)
    rw [locatePages,bind_done (o.programAccess _) rfl]
    exact (pages c n kind (fun _ => False)).bind (fun _ bad => bad.elim)
  have done : Path (attempt (linearAddress s off n kind) env r) (.ret (.inl e,r)) :=
    path.bind.attempt.bind
  rcases linear (env := env) o s off 1 kind with ⟨a,_,path⟩ | ⟨e',path⟩
  · have stop : Path (linearAligned s off n kind env r) (.exit (.raise e)) := by
      refine .seq done (.seq path (.seq .refl ?_))
      exact .pick true .refl
    exact stop.bind.head .exit
  · have stop : Path (linearAligned s off n kind env r) (.exit (.raise e')) :=
      .seq done path.bind
    exact stop.bind.head .exit

/-! ## Operand, stack and control-flow primitives -/
variable {z : Size}

theorem Good.cond {a b : Sem α} {c : Prop} [Decidable c] (yes : Good a) (no : Good b) :
    Good (if c then a else b) := by split <;> assumption

theorem Good.whether {m : Sem Unit} {b} (ok : Good m) : Good (Sem.when b m) :=
  .cond ok fun _ _ _ o => .ret o

theorem Good.skip {d m} : Good (whenShown d m) := fun _ _ _ o => .pick false (.ret o)
theorem Good.unless {d m} : Good (unlessShown d m) := fun _ _ _ o => .pick true (.ret o)
theorem Good.showing {d} : Good (shows d) := fun _ _ _ o => .pick false (.ret o)
theorem Good.maybeShow {d b} : Good (showsIf d b) := .cond .showing fun _ _ _ o => .ret o
theorem Good.chip {q} : Good (quirk q) := by
  unfold quirk
  refine .bind (fun _ _ _ o => .ret o) fun c => ?_
  cases q.liftedBy
  · exact fun _ _ _ o => .ret o
  exact fun _ _ _ o => .pick false (.ret o)

theorem Good.read (x : Reg z) : Good (readReg x) := by cases x <;> exact fun _ _ _ o => .ret o
theorem Good.wrote (x : Reg z) (v) : Good (writeReg x v) := by
  cases x <;> exact fun _ _ _ o => .ret ⟨{o.user with},o.system,o.hidden⟩

theorem Good.changed (f : FlagChange) : Good f.write := by
  cases f with
  | exact => exact fun _ _ _ o => .ret ⟨{o.user with},o.system,o.hidden⟩
  | leaving _ flags =>
    cases flags
    · exact fun _ _ _ o => .pick true (.ret ⟨{o.user with},o.system,o.hidden⟩)
    exact fun _ _ _ _ => .pick true .any

theorem Stops.mem (a n kind) : Stops (locateMem a n kind) :=
  fun env r _ o => Stops.locate _ _ _ _ env r o

theorem Good.source (x : RegMem z) : Good x.read := by
  cases x with
  | reg x => exact .read x
  | mem => exact .endBind (.mem _ _ _)

theorem Good.dest (x : RegMem z) (v) : Good (x.write v) := by
  cases x with
  | reg x => exact .wrote x v
  | mem => exact .endBind (.mem _ _ _)

theorem Good.immediate (x : RegImm z) : Good x.read := by
  cases x with
  | reg x => exact .read x
  | imm => exact fun _ _ _ o => .ret o

theorem Good.value (x : RegMemImm z) : Good x.read := by
  cases x with
  | reg x => exact .read x
  | mem => exact .endBind (.mem _ _ _)
  | imm => exact fun _ _ _ o => .ret o

theorem Head.caught {t : Prog α} (hd : Head h (fun _ => False) t) :
    Head h (fun a => ∃ e, a = .inl e) t.attempt := by
  induction hd with
  | ret bad => exact bad.elim
  | pick b _ ih => exact .pick b ih
  | addr ok => exact .addr ok
  | any => exact .any
  | msr => exact .msr
  | fence => exact .fence
  | @exit e => cases e <;> first | exact .exit | exact .ret ⟨_,rfl⟩

theorem Stops.locking {m : Sem α} (w : Stops m) : Stops (lockingBus m) := by
  intro env r h o
  have hd : Head h (fun _ => False) ((m env r).bind fun x => .ret ((x.1,x.2),x.2)) :=
    (w env r o).bind (fun _ bad => bad.elim)
  have detached := hd.bind (k := fun x => .ret x.1) (Q := fun _ => False) (fun _ bad => bad.elim)
  have caught := detached.caught.bind (k := fun x => .ret (x,r))
    (Q := fun x => ∃ e, x = (.inl e,r)) (by rintro _ ⟨e,rfl⟩; exact .ret ⟨_,rfl⟩)
  unfold lockingBus beforeFault onFault
  refine Head.bind caught ?_
  rintro _ ⟨_,rfl⟩
  simp only [Bind.bind,regs,Prog.bind,Sem.when,pure]
  cases r.virt.inGuest
  · exact .exit
  exact .any

theorem Stops.parallel {m : Sem α} (w : Stops m) (n : Sem β) : Stops (par m n) := by
  intro env r h o
  have hd := (w env r o).bind (k := fun x => .ret x.1) (Q := fun _ => False)
    (fun _ bad => bad.elim)
  refine .pick false ?_
  exact (hd.bind (Q := fun _ => False) (fun _ bad => bad.elim)).bind (fun _ bad => bad.elim)

theorem Good.modify (x : RmwDest z) (f) : Good (x.modify f) := by
  cases x with
  | reg x => exact .bind (.read x) fun _ => .bind (.wrote _ _) fun _ _ _ _ o => .ret o
  | mem lock a =>
    cases lock
    · exact .endBind (.mem _ _ _)
    · simp only [RmwDest.modify,modifyMem,beq_self_eq_true,↓reduceIte]
      refine .endBind ?_
      unfold locateLocked
      refine fun env r _ o => ?_
      simp only [linearStart,Bind.bind,effectiveAddress,regs,pure,Prog.bind]
      generalize crossesLine _ _ = test
      cases test
      case true => exact ((Stops.mem a (z.bits / 8) .write).locking.parallel checkSplitLock
        env r o).bind (fun _ bad => bad.elim)
      exact Stops.mem _ _ _ env r o

theorem Good.firstFlags (x : RmwDest z) (f) : Good (x.flagsFirst f) := by
  cases x with
  | reg => exact fun _ _ _ o => .ret o
  | mem lock =>
    cases lock
    · exact .skip
    exact fun _ _ _ o => .ret o

theorem Good.updated (x : RmwDest z) (f g) (flags : ∀ a b, Good (g a b)) :
    Good ((Ndd.inPlace x).modifyWithFlags f g) :=
  .bind (.firstFlags _ _) fun _ => .bind (.modify _ _) fun _ => flags _ _

theorem Good.right (p : TwoOperands z) : Good p.readRight := by
  cases p
  · exact .value _
  exact .immediate _

theorem Stops.thenStop {m : Sem α} {k : α → Sem β} (first : Good m) (tail : ∀ a, Stops (k a)) :
    Stops (m >>= k) :=
  fun env r _ o => (first env r o).bind fun x next => tail x.1 env x.2 next

theorem Stops.push (n : Nat) (x : Bits n) : Stops (pushValue x) := by
  exact .bind (.thenStop (fun _ _ _ o => .ret o) fun _ => .locate _ _ _ _)

theorem Stops.pop (n) : Stops (popValue n) :=
  .thenStop (fun _ _ _ o => .ret o) fun _ => .bind (.locate _ _ _ _)

theorem Good.gprWrite (size g v) : Good (writeGpr size g v) :=
  fun _ _ _ o => .ret ⟨{o.user with},o.system,o.hidden⟩

theorem Good.flags (f : FlagChange) : Good (FlagEffect.write f .set) := .changed f

theorem Good.product {n : Nat} (a b : Bits n) : Good (lowProduct .set a b) :=
  .bind (.flags _) fun _ _ _ _ o => .ret o

theorem shadowOff (o : Ordinary h r) : r.shadowActive = false := by
  rw [Regs.shadowActive,Regs.shadowEnabled,o.enforcement]
  exact congrArg (· && !r.in8086Mode) (Bool.and_false _)

theorem Stops.call (size target shadow) : Stops (callTo size target shadow) := by
  refine .bind ?_
  intro env r h o
  unfold pushReturn
  rw [bind_done (m := regs) rfl rfl,shadowOff o,Bool.and_false,ite_eq_right (by decide)]
  exact .pick true (Stops.push _ _ env r o)

theorem Stops.jump (size target) : Stops (jumpTo size target) := by
  intro env r h o
  by_cases ok : Segmentation.canonical r (Bits.zext 64 target) = true
  · have eq : checkTarget (Bits.zext 64 target) env r = .ret ((),r) :=
      bind_done (o.linearCode ok) rfl
    rw [jumpTo,Sem.jump,bind_done eq rfl]
    exact .fence
  have fault : Segmentation.linear r .cs (Bits.zext 64 target) 1 .execute =
      .exit (.raise (Segmentation.fault .cs)) := by
    simp [Segmentation.linear,o.mode,Segmentation.flat,Segmentation.checked,
      Segmentation.canonicalRange,o.start,Segmentation.longModeBase,ok]
  simp only [jumpTo,Sem.jump,checkTarget,void,linearAddress,Bind.bind,regs,Prog.bind,fault,lift]
  exact .exit

end First
end LambekX86Proof.Flat.StackFault
