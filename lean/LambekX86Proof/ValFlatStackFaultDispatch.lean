import X86.Proofs.Monad
import LambekX86Proof.ValFlatStackFaultKernel

/-! The prefix of a scalar instruction up to its first stack write.
A real page fault exits with the saved registers intact. The success arm
is recorded as well, to compare the demo WP with Linux's UserAnswer. -/
namespace LambekX86Proof.Flat.StackFault
open X86 X86.User X86.User.Linux X86.Insn

abbrev write64 : Access := ⟨.write,.user,.b64⟩

inductive WriteAt (sp : U64) {α : Type} : Prog α → Prop
  | choice {d : Choice} {k : Bool → Prog α} (all : ∀ b, WriteAt sp (k b)) :
      WriteAt sp (.ask (.choice d) k)
  | translate {k : Translation → Prog α}
      (fault : ∀ c, k (.pageFault c) = .exit (.raise (.pageFault sp write64 c)))
      (ok : ∀ p : PAddr, p % 8 = 0 → ∃ bytes : Bytes, p ∈ bytes.loc ∧
        ∃ next, k (.ok p) = .ask (.store .plain bytes) next) :
      WriteAt sp (.ask (.translate sp write64) k)

variable {α β : Type} {sp : U64} {r : Regs} {env : Sem.Env} {cfg : UserConfig}

theorem WriteAt.bind {t : Prog α} {g : α → Prog β} (hit : WriteAt sp t) :
    WriteAt sp (t.bind g) := by
  induction hit with
  | choice _ ih => exact .choice ih
  | translate fault ok =>
    refine .translate (fun c => ?_) fun p al => ?_
    · rw [fault]; rfl
    obtain ⟨bs,mem,k,eq⟩ := ok p al
    exact ⟨bs,mem,_,congrArg (Prog.bind · g) eq⟩

private theorem slot (o : Ordinary cfg r) (aligned : sp.toNat % 8 = 0)
    (low : sp.toNat < 2^47) :
    Sem.locate .ss sp 8 .write env r =
      Sem.lift (Physical.locateInPage sp 8 write64) env r := by
  have span : Span sp 8 := ⟨by omega,by decide⟩
  refine bind_done (o.linearAligned (.flat rfl span) span) (bind_done (o.programAccess _) ?_)
  rw [Physical.locate,show min 8 (pageBytes - sp.toNat % pageBytes) = 8 by unfold pageBytes; omega,
    ite_eq_left (by rfl), Physical.locateLines,ite_eq_left (leb_iff.2 (by unfold lineBytes; omega))]

private theorem write {loc : Sem Loc} (w : U64)
    (eq : loc env r = Sem.lift (Physical.locateInPage sp 8 write64) env r) :
    WriteAt sp ((loc >>= fun l => Sem.store l w) env r) := by
  change WriteAt sp ((loc env r).bind _)
  rw [eq,Physical.locateInPage, Physical.translate, write64, wrap64]
  refine .translate (fun _ => rfl) fun p al => ?_
  let l : Loc := List.range' p 8
  have whole : Physical.tears env.cpu .ordinary (l.headD 0) l.length = .ret false := by
    have within : Physical.within 8 p 8 = true := leb_iff.mpr (by rw [al]; decide)
    simp [l,Physical.tears,Physical.tearing,List.range'_succ,within]
    rfl
  have store : Physical.store env.cpu .ordinary .plain l w =
      Prog.request (.store .plain (l.place w)) := by
    rw [Physical.store,Physical.split]
    dsimp only
    rw [whole]
    rfl
  refine ⟨l.place w,by rw [Loc.place_loc]; exact List.mem_range'.mpr ⟨0,by decide,by simp⟩,?_⟩
  change ∃ _, (Physical.store env.cpu .ordinary .plain l w).bind _ = _
  rw [store]
  exact ⟨_,rfl⟩

private theorem pushValue (o : Ordinary cfg r) (aligned : sp.toNat % 8 = 0)
    (low : sp.toNat < 2^47) (rsp : r.gpr.get .rsp = sp + 8#64) (w : U64) :
    WriteAt sp (Sem.pushValue w env r) := by
  have off : Sem.stackOffset (-8#64) env r = .ret (sp,r) := by
    refine bind_done rfl ?_
    have long : Sem.stackBits r = 64 := by simp [Sem.stackBits,o.long]
    simp [long, pure, Bits.zext, Bits.slice, rsp, BitVec.add_assoc]
  have atSlot : Sem.stackSlot 64 1 env r = Sem.lift (Physical.locateInPage sp 8 write64) env r :=
    bind_done off (slot o aligned low)
  unfold Sem.pushValue
  rw [← bind_assoc]
  exact (write w atSlot).bind

theorem push {g : Gpr} (o : Ordinary cfg r) (aligned : sp.toNat % 8 = 0)
    (low : sp.toNat < 2^47) (rsp : r.gpr.get .rsp = sp + 8#64) :
    WriteAt sp ((Instr.stack (.push .b64 (.reg (.low g)))).dispatch env r) :=
  pushValue o aligned low rsp (r.gpr.get g)

theorem store {g : Gpr} {origin : AddrOrigin} {d : U64} (o : Ordinary cfg r)
    (aligned : sp.toNat % 8 = 0) (low : sp.toNat < 2^47)
    (addr : WpEnv.scalarAddr (intRegs r.user) origin d = sp) :
    WriteAt sp ((Instr.move (.mov .b64
      (.mem ⟨.ss,origin,d,.b64⟩ (.reg (.low g))))).dispatch env r) := by
  have address : effectiveAddress ⟨.ss,origin,d,.b64⟩ env r = .ret (sp,r) := by
    subst sp
    cases origin <;> rfl
  exact write (loc := locateMem ⟨.ss,origin,d,.b64⟩ 8 .write) (r.gpr.get g)
    (bind_done address (slot o aligned low))

private theorem hitBind {m : Sem α} {k : α → Sem β}
    (hit : WriteAt sp (m env r)) : WriteAt sp ((m >>= k) env r) :=
  hit.bind

private theorem hitAfter {m : Sem α} {k : α → Sem β} {a r'}
    (done : m env r = .ret (a,r')) (hit : WriteAt sp (k a env r')) :
    WriteAt sp ((m >>= k) env r) := by
  rw [bind_done done rfl]
  exact hit

private theorem callTo {target : U64} {shadow : Bool}
    (o : Ordinary cfg r) (aligned : sp.toNat % 8 = 0)
    (low : sp.toNat < 2^47) (rsp : r.gpr.get .rsp = sp + 8#64)
    (valid : target.toNat < 2^47) :
    WriteAt sp (Insn.callTo .b64 target shadow env r) := by
  have check : Sem.checkTarget target env r = .ret ((),r) :=
    bind_done (o.linearCode (canonical_low valid)) rfl
  have early (first) : Sem.beforeFault (Sem.checkTarget target) first env r = .ret ((),r) :=
    bind_done (attempt_done (bind_done check rfl)) rfl
  have off : r.shadowActive = false := by
    rw [Regs.shadowActive,Regs.shadowEnabled,o.enforcement]
    exact congrArg (· && !r.in8086Mode) (Bool.and_false _)
  have choice {c} {k : Unit → Sem Unit} {m : Bool → Sem Unit}
      (next : ∀ b, m b env r = .ret ((),r)) (hit : WriteAt sp (k () env r)) :
      WriteAt sp (((Sem.shows c >>= m) >>= k) env r) := by
    rw [bind_assoc]
    exact .choice fun b => hitAfter (next b) hit
  refine hitBind (hitAfter rfl ?_)
  rw [off,Bool.and_false,ite_eq_right (by decide)]
  exact choice (fun _ => when_done (early _)) (pushValue o aligned low rsp _)

theorem call {d : U64} (o : Ordinary cfg r) (aligned : sp.toNat % 8 = 0)
    (low : sp.toNat < 2^47) (rsp : r.gpr.get .rsp = sp + 8#64)
    (valid : (r.rip + d).toNat < 2^47) :
    WriteAt sp ((Instr.branch (.call .b64 d)).dispatch env r) :=
  callTo (target := r.rip+d) (shadow := d != 0#64) o aligned low rsp valid

end LambekX86Proof.Flat.StackFault
