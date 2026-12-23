import LambekX86Proof.AluWP

/-! Memory and control rules for the Solo scalar encoder. As in AluWP,
`a.rip` in a computation is the post-fetch RIP. -/
namespace X86.User.WpEnv
open Insn

variable {s : WpEnv} {a : IntRegs} {x : InstrState} {r : Regs}
    {Q : IntRegs → Contents → Prop} {g src : Gpr} {la d : U64} {seg : Seg}
    {origin : AddrOrigin} {w : Size}

/-! ## Naturally aligned accesses

Generalize the demo's eight-byte stack slot argument to any access
contained in one eight-byte word. This also covers a byte at any offset. -/

def scalarAddr (a : IntRegs) (origin : AddrOrigin) (d : U64) : U64 :=
  match origin with
  | .rip => a.rip + d
  | .regs base idx => (base.map a.gpr.get).getD 0#64 +
      (idx.map fun i => a.gpr.get i.reg <<< i.scale.shift).getD 0#64 + d

theorem scalarAddr_base {base} :
    scalarAddr a (.regs (some base) none) d = a.gpr.get base + d := by
  simp [scalarAddr]

theorem scalarAddr_sib {base idx scale} :
    scalarAddr a (.regs (some base) (some ⟨idx, scale⟩)) d =
      a.gpr.get base + (a.gpr.get idx <<< scale.shift) + d := rfl

private theorem address {env} (addr : scalarAddr (intRegs r.user) origin d = la) :
    effectiveAddress ⟨seg, origin, d, .b64⟩ env r = .ret (la, r) := by
  subst la
  cases origin <;> rfl

private theorem Runs.scalarLoc {n kind bytes P} (o : Ordinary s.config r)
    (plain : Plain x.saved.user) (restarts : s.Restarts x) (flat : seg = .ds ∨ seg = .ss)
    (held : PointsTo s.space s.footprint x.mem kind la.toNat bytes)
    (size : bytes.length = n) (pos : 0 < n) (word : la.toNat % 8 + n ≤ 8)
    (low : la.toNat < 2 ^ 47)
    (k : ∀ loc, loc = s.space.loc kind la.toNat n → loc.length = n →
      (∀ cpu, Physical.tears cpu .ordinary (loc.headD 0) loc.length = .ret false) → P loc r x) :
    s.Runs (Sem.locate seg la n kind) r x P := by
  have span : Span la n := ⟨by omega, pos⟩
  have zero : Segmentation.longModeBase r seg = 0#64 := by rcases flat with rfl | rfl <;> rfl
  have ⟨p, (found : s.space.lookup kind la.toNat = some p), _⟩ := held.at (k := 0) (by omega)
  refine .bind (.done (o.linearAligned (.flat zero span) span) ?_)
  refine .bind (.done (o.programAccess _) ?_)
  rw [Physical.locate, show min n (pageBytes - la.toNat % pageBytes) = n by unfold pageBytes; omega,
    ite_eq_left (by simp), Physical.locateLines, ite_eq_left (leb_iff.2 (by unfold lineBytes; omega))]
  obtain ⟨m, mapped, rfl⟩ := Option.map_eq_some_iff.1 found
  refine .lift (.bind (.translate plain low found restarts (k _ ?_ List.length_range' fun cpu => ?_)))
  · change List.range' (m.frame * pageBytes + la.toNat % pageBytes) n = _
    have linear : ∀ start len, start + len ≤ n →
        List.range' (m.frame * pageBytes + la.toNat % pageBytes + start) len =
          s.space.loc kind (la.toNat + start) len := by
      intro start len
      induction len generalizing start with
      | zero => intro; rfl
      | succ len ih =>
        intro bound
        have page : (la.toNat + start) / pageBytes = la.toNat / pageBytes := by unfold pageBytes; omega
        have next : s.space.lookup kind (la.toNat + start) =
            some (m.frame * pageBytes + la.toNat % pageBytes + start) := by
          rw [AddressSpace.lookup, page, mapped, Option.map_some]
          exact congrArg some (by unfold pageBytes PAddr; omega)
        rw [AddressSpace.loc_succ next, List.range'_succ, Nat.add_assoc _ start 1,
          Nat.add_assoc la.toNat start 1, ih (start + 1) (by omega)]
    simpa only [Nat.add_zero] using linear 0 n (by omega)
  · have whole : Physical.within 8 (m.frame * pageBytes + la.toNat % pageBytes) n = true :=
      leb_iff.2 (by unfold pageBytes; omega)
    cases n with
    | zero => contradiction
    | succ => rw [List.length_range', List.range'_succ, List.headD_cons, Physical.tears, Physical.tearing,
        ite_eq_left (show Physical.within 8 _ _ = true from whole)]; rfl

private theorem inWord (aligned : la.toNat % w.bytes = 0) : la.toNat % 8 + w.bytes ≤ 8 := by
  cases w <;> simp [Size.bytes, Size.bits] at * <;> omega

private theorem fromBytes (v : Bits w.bits) : Bits.ofBytes w.bits v.toBytes = v := by
  rw [Encode.ofBytes_toBytes (by cases w <;> decide), Encode.zext_self]

private theorem storeWhole {loc : Loc} {cpu} (v : Bits w.bits)
    (whole : Physical.tears cpu .ordinary (loc.headD 0) loc.length = .ret false) :
    Physical.store cpu .ordinary .plain loc v = Prog.request (.store .plain (loc.place v)) := by
  rw [Physical.store, Physical.split]
  dsimp only
  rw [whole]
  cases w <;> rfl

section
variable (plain : Plain x.saved.user) (restarts : s.Restarts x)
    (flat : seg = .ds ∨ seg = .ss) (addr : scalarAddr a origin d = la)
    (low : la.toNat < 2 ^ 47)
include plain restarts flat addr low

private theorem Runs.readScalar {v : Bits w.bits} {P} (o : Ordinary s.config r)
    (now : intRegs r.user = a) (aligned : la.toNat % w.bytes = 0)
    (held : PointsTo s.space s.footprint x.mem .read la.toNat v.toBytes) (k : P v r x) :
    s.Runs (readMem w ⟨seg, origin, d, .b64⟩) r x P := by
  subst a
  refine .bind (.bind (.done (address addr) ?_))
  refine .scalarLoc o plain restarts flat held (by simp [Bits.toBytes, Size.bytes])
    (by cases w <;> decide) (inWord aligned) low fun loc here len whole => ?_
  refine .bind (.done rfl (.lift ?_))
  rw [Physical.load, Physical.split]
  dsimp only
  rw [whole]
  refine ⟨trivial, .inl ⟨here ▸ permits_loc, fun seen same => ?_⟩⟩
  have value : v = 0#w.bits ||| Bits.zext w.bits (seen.read (8 * loc.length) loc) <<< 0 := by
    have size : v.toBytes.length = w.bytes := by simp [Bits.toBytes, Size.bytes]
    rw [Contents.read, len, here, ← size, held.seen same, size]
    rw [show 8 * w.bytes = w.bits by cases w <;> rfl, fromBytes]
    simp [Bits.zext]
  rwa [value] at k

theorem Computes.loadMem (w : Size) {v : Bits w.bits} (aligned : la.toNat % w.bytes = 0)
    (held : PointsTo s.space s.footprint x.mem .read la.toNat v.toBytes)
    (k : Q (a.set g (writeback w (a.gpr.get g) v)) x.mem) :
    s.Computes (.move (.mov w (.reg (.low g) (.mem ⟨seg, origin, d, .b64⟩)))) a x Q := by
  intro r o now
  subst a
  exact .bind (.done rfl (.bind (.readScalar plain restarts flat addr low o rfl aligned held
    ⟨rfl, _, rfl, k⟩)))

theorem Computes.loadExtend (sign : Sign) (dst : Size16Up) (width : Size32Down)
    {v : Bits width.size.bits} (aligned : la.toNat % width.size.bytes = 0)
    (held : PointsTo s.space s.footprint x.mem .read la.toNat v.toBytes)
    (k : Q (a.set g (writeback dst.size (a.gpr.get g) (sign.extend dst.bits v))) x.mem) :
    s.Computes (.move (.extend sign dst g width (.mem ⟨seg, origin, d, .b64⟩))) a x Q := by
  rintro r o rfl
  exact .bind (.done rfl (.bind (.readScalar plain restarts flat addr low o rfl aligned held
    ⟨rfl, _, rfl, k⟩)))

theorem Computes.storeMem (w : Size) (b : RegImm w) {old} (aligned : la.toNat % w.bytes = 0)
    (held : PointsTo s.space s.footprint x.mem .write la.toNat old) (size : old.length = w.bytes)
    (k : Q a (s.space.store x.mem la.toNat (operand a.gpr b).toBytes)) :
    s.Computes (.move (.mov w (.mem ⟨seg, origin, d, .b64⟩ b))) a x Q := by
  rintro r o rfl
  have read : b.read s.env r = .ret (operand r.gpr b, r) := by
    cases b with
    | imm => rfl
    | reg b => cases b <;> rfl
  refine .bind (.done rfl (.bind (.done read (.bind (.bind (.done (address addr) ?_))))))
  refine .scalarLoc o plain restarts flat held size (by cases w <;> decide)
    (inWord aligned) low fun loc here len whole => ?_
  refine .bind (.done rfl (.lift ?_))
  let v := operand r.gpr b
  have zip : loc.place v = loc.zip v.toBytes := by
    apply List.ext_getElem <;> simp [Loc.place, Bits.toBytes, len, Size.bytes]
  have places := (loc.place_loc v).trans here
  have length : v.toBytes.length = w.bytes := by simp [Bits.toBytes, Size.bytes]
  change Q _ (s.space.store x.mem la.toNat v.toBytes) at k
  rw [AddressSpace.store, length, ← here, ← zip] at k
  rw [storeWhole (w := w) v (whole _)]
  have writes := held.writes
  rw [size, ← places] at writes
  have allowed : s.space.Permits .write (loc.place v).loc := places ▸ permits_loc
  exact ⟨allowed, writes, rfl, _, rfl, k⟩

end

/-! ## Frames, calls and jumps

The imported `Computes.push` and `Computes.pop` already implement the
register forms, including the write order for POP RSP. -/

theorem Computes.subRsp (n : U64)
    (k : let p := a.gpr.get .rsp
         Q { a.set .rsp (p - n) with flags := subFlags p n (p - n) a.flags } x.mem) :
    s.Computes (.arithmetic (.alu .sub .b64 (.inPlace (.reg (.low .rsp) (.imm n))) .set)) a x Q :=
  .alu .sub .b64 .rsp (.imm n) fun _ => k

theorem Computes.addRsp (n : U64)
    (k : let p := a.gpr.get .rsp
         Q { a.set .rsp (p + n) with flags := addFlags p n (p + n) a.flags } x.mem) :
    s.Computes (.arithmetic (.alu .add .b64 (.inPlace (.reg (.low .rsp) (.imm n))) .set)) a x Q :=
  .alu .add .b64 .rsp (.imm n) fun _ => k

private theorem shadowOff (o : Ordinary s.config r) : r.shadowActive = false := by
  rw [Regs.shadowActive, Regs.shadowEnabled, o.enforcement]
  exact (congrArg (· && !r.in8086Mode) (Bool.and_false _))

private theorem trackingOff {t : Tracking} {env} (o : Ordinary s.config r) :
    t.apply env r = .ret ((), r) := by
  refine bind_done rfl (when_done (bind_done rfl (when_done (bind_done rfl (when_false ?_)))))
  rw [Regs.tracking, o.enforcement]
  exact (congrArg (· && !r.in8086Mode) (Bool.and_false _))

theorem Computes.jmp (low : (a.rip + d).toNat < 2 ^ 47)
    (k : Q { a with rip := a.rip + d } x.mem) :
    s.Computes (.branch (.jmp .b64 d)) a x Q := by
  rintro r o rfl
  exact .bind (.done rfl (.bind (.done rfl (.jump (target := r.rip + d) o low ⟨rfl, _, rfl, k⟩))))

theorem Computes.jmpIndirect {t} (low : (a.gpr.get src).toNat < 2 ^ 47)
    (k : Q { a with rip := a.gpr.get src } x.mem) :
    s.Computes (.branch (.jmpIndirect t .b64 (.reg (.low src)))) a x Q := by
  rintro r o rfl
  exact .bind (.done rfl (.bind (.done rfl (.bind (.jump (target := r.gpr.get src) o low
    (.done (trackingOff (o.setRip _)) ⟨rfl, _, rfl, k⟩))))))

section
variable {sp target : U64} (plain : Plain x.saved.user) (restarts : s.Restarts x)
    (aligned : sp.toNat % 8 = 0) (low : sp.toNat < 2 ^ 47)
include plain restarts aligned low

private theorem Runs.callNear {shadow old P} (o : Ordinary s.config r)
    (rsp : r.gpr.get .rsp = sp + 8#64)
    (held : PointsTo s.space s.footprint x.mem .write sp.toNat old) (size : old.length = 8)
    (valid : target.toNat < 2 ^ 47)
    (k : P () { r with gpr := r.gpr.set .rsp sp, rip := target }
      { x with mem := s.space.store x.mem sp.toNat r.rip.toBytes }) :
    s.Runs (callTo .b64 target shadow) r x P := by
  have check : Sem.checkTarget target s.env r = .ret ((), r) :=
    bind_done (o.linearCode (canonical_low valid)) rfl
  have early (first) : Sem.beforeFault (Sem.checkTarget target) first s.env r = .ret ((), r) :=
    bind_done (attempt_done (bind_done check rfl)) rfl
  obtain rfl : r.gpr.get .rsp + -8#64 = sp := by
    rw [rsp, ← BitVec.sub_eq_add_neg, BitVec.add_sub_cancel]
  refine .bind (.bind (.done rfl ?_))
  rw [shadowOff o, Bool.and_false, ite_eq_right (by decide)]
  have choice {c B} (next : ∀ b, B b r x) : s.Runs (Sem.shows c) r x B :=
    ⟨trivial, fun _ _ => next _⟩
  refine .bind (.bind (choice fun _ => ?_))
  refine .done (when_done (early _)) ?_
  refine .bind (.bind (.done (stackOffset o) ?_))
  refine .mono (.storeSlot (v := r.rip) plain restarts aligned low o held size ?_) fun _ _ _ => .bind
  refine .done (moveStack o) ?_
  have next : Ordinary s.config { r with gpr := r.gpr.set .rsp (r.gpr.get .rsp + -8#64) } :=
    ⟨{ o.user with }, o.system, o.hidden⟩
  refine .bind (.done (bind_done rfl (when_false ?_)) (.jump next valid k))
  exact Bool.and_eq_false_iff.mpr (.inl (shadowOff next))

theorem Computes.call {old} (rsp : a.gpr.get .rsp = sp + 8#64)
    (held : PointsTo s.space s.footprint x.mem .write sp.toNat old) (size : old.length = 8)
    (valid : (a.rip + d).toNat < 2 ^ 47)
    (k : Q { a.set .rsp sp with rip := a.rip + d } (s.space.store x.mem sp.toNat a.rip.toBytes)) :
    s.Computes (.branch (.call .b64 d)) a x Q := by
  rintro r o rfl
  exact .bind (.done rfl (.bind (.done rfl (.callNear (target := r.rip + d)
    plain restarts aligned low o rsp held size valid ⟨rfl, _, rfl, k⟩))))

theorem Computes.callIndirect {t old} (rsp : a.gpr.get .rsp = sp + 8#64)
    (held : PointsTo s.space s.footprint x.mem .write sp.toNat old) (size : old.length = 8)
    (valid : (a.gpr.get src).toNat < 2 ^ 47)
    (k : Q { a.set .rsp sp with rip := a.gpr.get src } (s.space.store x.mem sp.toNat a.rip.toBytes)) :
    s.Computes (.branch (.callIndirect t .b64 (.reg (.low src)))) a x Q := by
  rintro r o rfl
  have next : Ordinary s.config { r with gpr := r.gpr.set .rsp sp, rip := r.gpr.get src } :=
    ⟨{ o.user with }, o.system, o.hidden⟩
  exact .bind (.done rfl (.bind (.done rfl (.bind (.callNear (target := r.gpr.get src)
    plain restarts aligned low o rsp held size valid (.done (trackingOff next) ⟨rfl, _, rfl, k⟩))))))

theorem Computes.ret (rsp : a.gpr.get .rsp = sp)
    (held : PointsTo s.space s.footprint x.mem .read sp.toNat target.toBytes)
    (valid : target.toNat < 2 ^ 47)
    (k : Q { a.set .rsp (sp + 8#64) with rip := target } x.mem) :
    s.Computes (.branch (.ret .b64 0#16)) a x Q := by
  rintro r o rfl
  subst sp
  refine .bind (.done rfl (.bind (.bind (.done rfl ?_))))
  rw [shadowOff o, ite_eq_right (by decide)]
  refine .bind (.done (stackOffset o) (.bind ?_))
  rw [BitVec.add_zero]
  refine .mono (.loadSlot plain restarts aligned low o held ?_) fun _ _ _ => .bind
  have next : Ordinary s.config { r with gpr := r.gpr.set .rsp (r.gpr.get .rsp + 8#64) } :=
    ⟨{ o.user with }, o.system, o.hidden⟩
  refine .bind (.done (moveStack o) (.done rfl (.bind (.jump (target := target) next valid ?_))))
  refine .done (moveStack (next.setRip target)) ?_
  simp only [Table.get_set_self, Bits.zext, BitVec.setWidth_zero, BitVec.add_zero, Table.set_set]
  exact ⟨trivial, _, rfl, k⟩

end

/-! ## Product and quotient -/

theorem Computes.imul (k : ∀ f, Q { a.set g (a.gpr.get g * a.gpr.get src) with flags := f } x.mem) :
    s.Computes (.arithmetic (.imul .b64 (.inPlace g) (.reg (.low src)) .set)) a x Q :=
  Sets.imul s a x Q k

theorem Sets.imul32 : Sets (.arithmetic (.imul .b32 (.inPlace g) (.reg (.low src)) .set)) g
    fun t => Bits.zext 64 (lowBitsOf .b32 t g * lowBitsOf .b32 t src) := by
  rintro _ _ _ _ k r _ rfl
  have product (l b : Bits 32) : Bits.slice (Sign.product .signed l b) 0 32 = l * b := by
    simp only [Bits.slice, Sign.product, Sign.extend, Bits.sext, Bits.zext, BitVec.ushiftRight_zero]
    rw [BitVec.setWidth_mul _ _ (by omega)]
    congr 1 <;> (ext i hi; simp [BitVec.getLsbD_signExtend, hi]; omega)
  refine .bind (.done rfl (.bind (.done rfl (.bind (.done rfl (.bind (.bind (.bind
    (.done rfl (.undefine fun _ => ?_))))))))))
  simp only [← product] at k
  exact ⟨rfl, _, rfl, k _⟩

theorem Computes.mulWide (sign : Sign)
    (k : let p := sign.product (a.gpr.get .rax) (a.gpr.get src)
         ∀ f, Q { (a.set .rax (p.slice 0 64)).set .rdx (p.slice 64 64) with flags := f } x.mem) :
    s.Computes (.arithmetic (.mul sign .b64 (.reg (.low src)) .set)) a x Q := by
  rintro r _ rfl
  refine .bind (.done rfl (.bind (.done rfl (.bind (.done rfl (.bind (.done rfl
    (.bind (.done rfl (.bind (.done rfl (.undefine fun _ => ⟨rfl, _, rfl, k _⟩))))))))))))

theorem Computes.cqo
    (k : Q (a.set .rdx (Bits.sshiftRight (a.gpr.get .rax) 64)) x.mem) :
    s.Computes (.move (.cwd .b64)) a x Q := by
  rintro r _ rfl
  exact ⟨rfl, _, rfl, k⟩

private theorem Computes.divideCore (sign : Sign) {n : Bits 128} {q rem : Bits 129}
    (wide : a.gpr.get .rdx ++ a.gpr.get .rax = n) (den : a.gpr.get src = d)
    (nz : d ≠ 0#64)
    (quotient : q = negateIf (sign.negative n != sign.negative d)
      (sign.magnitude 129 n / sign.magnitude 129 d))
    (remainder : rem = negateIf (sign.negative n)
      (sign.magnitude 129 n % sign.magnitude 129 d))
    (fits : sign.overflows 64 q = false)
    (k : ∀ f, Q { (a.set .rax (q.zext 64)).set .rdx (rem.zext 64) with flags := f } x.mem) :
    s.Computes (.arithmetic (.div sign .b64 (.reg (.low src)) .set)) a x Q := by
  rintro r _ rfl
  subst n d q rem
  have ok := Bool.or_eq_false_iff.2 ⟨beq_eq_false_iff_ne.mpr
    (show (r.gpr.get src).toNat ≠ 0 from fun eq => nz (BitVec.eq_of_toNat_eq eq)), fits⟩
  exact .bind (.done rfl (.bind (.done rfl (.bind (.done rfl (.bind (.done rfl
    (.bind (.done (when_false ok) (.bind (.done rfl (.bind (.done rfl
      (.undefine fun _ => ⟨rfl, _, rfl, k _⟩))))))))))))))

theorem Computes.divWide {n : Nat}
    (wide : (a.gpr.get .rdx ++ a.gpr.get .rax).toNat = n) (den : a.gpr.get src = d)
    (nz : d ≠ 0#64) (fits : n / d.toNat < 2 ^ 64)
    (k : ∀ f, Q { (a.set .rax (.ofNat 64 (n / d.toNat))).set .rdx
      (.ofNat 64 (n % d.toNat)) with flags := f } x.mem) :
    s.Computes (.arithmetic (.div .unsigned .b64 (.reg (.low src)) .set)) a x Q := by
  let num : Bits 128 := a.gpr.get .rdx ++ a.gpr.get .rax
  have val : BitVec.toNat (num.zext 129) = n :=
    (BitVec.toNat_setWidth_of_le (by decide : 128 ≤ 129)).trans wide
  have div : BitVec.toNat (d.zext 129) = d.toNat := BitVec.toNat_setWidth_of_le (by decide)
  refine .divideCore .unsigned (n := num) (q := num.zext 129 / d.zext 129)
    (rem := num.zext 129 % d.zext 129) rfl den nz rfl rfl ?_ ?_
  · apply bne_eq_false_iff_eq.mpr
    apply BitVec.eq_of_toNat_eq
    rw [Sign.extend, Bits.zext, BitVec.toNat_setWidth_of_le (by decide),
      Bits.zext, BitVec.toNat_setWidth, BitVec.toNat_udiv, val, div, Nat.mod_eq_of_lt fits]
  · have q : Bits.zext 64 (num.zext 129 / d.zext 129) = Bits.ofNat 64 (n / d.toNat) :=
      BitVec.eq_of_toNat_eq (by rw [Bits.zext, BitVec.toNat_setWidth, BitVec.toNat_udiv, val, div]; rfl)
    have m : Bits.zext 64 (num.zext 129 % d.zext 129) = Bits.ofNat 64 (n % d.toNat) :=
      BitVec.eq_of_toNat_eq (by rw [Bits.zext, BitVec.toNat_setWidth, BitVec.toNat_umod, val, div]; rfl)
    rw [q, m]
    exact k

theorem Computes.div {n : U64} (rax : a.gpr.get .rax = n) (rdx : a.gpr.get .rdx = 0#64)
    (den : a.gpr.get src = d) (nz : d ≠ 0#64)
    (k : ∀ f, Q { (a.set .rax (n / d)).set .rdx (n % d) with flags := f } x.mem) :
    s.Computes (.arithmetic (.div .unsigned .b64 (.reg (.low src)) .set)) a x Q := by
  refine .divWide (n := n.toNat) (by rw [rax, rdx]; simp) den nz
    (Nat.lt_of_le_of_lt (Nat.div_le_self ..) n.isLt) ?_
  have q : Bits.ofNat 64 (n.toNat / d.toNat) = n / d := (BitVec.ofNat_toNat 64 (n / d)).trans (BitVec.setWidth_eq _)
  have m : Bits.ofNat 64 (n.toNat % d.toNat) = n % d := (BitVec.ofNat_toNat 64 (n % d)).trans (BitVec.setWidth_eq _)
  rw [q, m]
  exact k

private theorem cqo_pair (n : U64) :
    Bits.sshiftRight n 64 ++ n = n.signExtend 128 := by
  rw [BitVec.signExtend_eq_append_of_le (by decide : 64 ≤ 128)]
  suffices BitVec.sshiftRight n 64 = if BitVec.msb n then BitVec.allOnes 64 else 0#64 by
    rw [Bits.sshiftRight, this]; rfl
  ext i hi
  rw [BitVec.getElem_sshiftRight, dite_eq_right (by omega)]
  cases BitVec.msb n
  · simp
  · exact (BitVec.getElem_allOnes i hi).symm

private theorem magnitude (n : U64) :
    Sign.signed.magnitude 129 n = (negateIf (BitVec.msb n) n).setWidth 129 := by
  apply BitVec.eq_of_toNat_eq
  simp only [Sign.magnitude, Sign.negative, Bits.msb, Bits.bit, ← BitVec.msb_eq_getLsbD_last,
    Sign.extend, Bits.sext, negateIf]
  split <;> simp only [BitVec.toNat_neg, BitVec.toNat_signExtend, BitVec.toNat_setWidth,
    BitVec.msb_eq_decide, decide_eq_true_eq] at * <;> split <;> omega

private theorem signedFits (n d : U64)
    (guard : ¬(n = BitVec.intMin 64 ∧ d = -1#64)) :
    let neg := BitVec.msb n != BitVec.msb d
    let q := negateIf (BitVec.msb n) n / negateIf (BitVec.msb d) d
    Sign.signed.overflows 64 (negateIf neg (q.setWidth 129)) = false := by
  intro neg q
  have bound : q.toNat < 2 ^ 63 ∨ (q.toNat = 2 ^ 63 ∧ neg = true) := by
    let l := negateIf (BitVec.msb n) n
    let b := negateIf (BitVec.msb d) d
    suffices l.toNat / b.toNat < 2 ^ 63 ∨ (l.toNat / b.toNat = 2 ^ 63 ∧ neg = true) from this
    have le := Nat.div_le_self l.toNat b.toNat
    by_cases small : l.toNat < 2 ^ 63
    · exact .inl (Nat.lt_of_le_of_lt le small)
    have minimum : n = BitVec.intMin 64 := by
      apply BitVec.eq_of_toNat_eq
      simp only [l, negateIf, BitVec.msb_eq_decide, decide_eq_true_eq, Bits.toNat] at small
      rw [BitVec.toNat_intMin]
      split at small <;> (try rw [BitVec.toNat_neg] at small) <;> omega
    have val : l.toNat = 2 ^ 63 := by unfold l; rw [minimum]; decide
    by_cases large : 1 < b.toNat
    · have smaller := Nat.div_lt_self (show 0 < l.toNat by omega) large
      exact .inl (by omega)
    have pos : BitVec.msb d = false := by
      have ne : d ≠ -1#64 := fun eq => guard ⟨minimum, eq⟩
      rw [ne_eq, BitVec.neg_one_eq_allOnes, ← BitVec.toNat_inj, BitVec.toNat_allOnes] at ne
      simp only [b, negateIf, BitVec.msb_eq_decide, decide_eq_true_eq, Bits.toNat] at large ⊢
      apply decide_eq_false_iff_not.mpr
      split at large <;> (try rw [BitVec.toNat_neg] at large) <;> omega
    have sign : neg = true := by unfold neg; rw [pos, minimum]; decide
    exact (Nat.lt_or_eq_of_le (show l.toNat / b.toNat ≤ 2 ^ 63 by omega)).imp_right fun h => ⟨h, sign⟩
  apply bne_eq_false_iff_eq.mpr
  apply BitVec.eq_of_toNat_eq
  simp only [Sign.extend, Bits.sext, Bits.zext, BitVec.toNat_signExtend,
    BitVec.msb_eq_decide, BitVec.toNat_setWidth, decide_eq_true_eq, negateIf]
  unfold Bits.toNat at bound
  cases e : neg <;> simp [e] at bound <;>
    simp only [ite_true, Bool.false_eq_true, ite_false, BitVec.toNat_neg, BitVec.toNat_setWidth] <;>
    split <;> omega

theorem Computes.idiv {n : U64} (rax : a.gpr.get .rax = n)
    (rdx : a.gpr.get .rdx = Bits.sshiftRight n 64) (den : a.gpr.get src = d)
    (ok : d ≠ 0#64 ∧ ¬(n = BitVec.intMin 64 ∧ d = -1#64))
    (k : ∀ f, Q { (a.set .rax (n.sdiv d)).set .rdx (n.srem d) with flags := f } x.mem) :
    s.Computes (.arithmetic (.div .signed .b64 (.reg (.low src)) .set)) a x Q := by
  let l := negateIf (BitVec.msb n) n
  let b := negateIf (BitVec.msb d) d
  have sign : Sign.signed.negative (n.signExtend 128) = BitVec.msb n := by
    rw [Sign.negative, Bits.msb, Bits.bit, ← BitVec.msb_eq_getLsbD_last, BitVec.msb_signExtend]
    rfl
  have mag : Sign.signed.magnitude 129 (n.signExtend 128) = l.setWidth 129 := by
    have ext : (n.signExtend 128).signExtend 129 = n.signExtend 129 := by
      apply BitVec.toInt_inj.mp
      repeat rw [BitVec.toInt_signExtend_of_le (by decide)]
    rw [← show Sign.signed.magnitude 129 n = l.setWidth 129 from magnitude n,
      Sign.magnitude, sign, Sign.magnitude, Sign.extend, Sign.extend, Bits.sext, ext]
    rfl
  refine .divideCore .signed (n := n.signExtend 128)
    (q := negateIf (BitVec.msb n != BitVec.msb d) ((l / b).setWidth 129))
    (rem := negateIf (BitVec.msb n) ((l % b).setWidth 129))
    (by rw [rdx, rax, cqo_pair]) den ok.1 ?_ ?_ (signedFits n d ok.2) ?_
  · rw [sign, mag, magnitude]
    apply congrArg (negateIf _)
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth_of_le (by decide), BitVec.toNat_udiv, BitVec.toNat_udiv,
      BitVec.toNat_setWidth_of_le (by decide), BitVec.toNat_setWidth_of_le (by decide)]
  · rw [sign, mag, magnitude]
    apply congrArg (negateIf _)
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth_of_le (by decide), BitVec.toNat_umod, BitVec.toNat_umod,
      BitVec.toNat_setWidth_of_le (by decide), BitVec.toNat_setWidth_of_le (by decide)]
  · have cut (v : U64) (neg : Bool) : Bits.zext 64 (negateIf neg (v.setWidth 129)) =
        negateIf neg v := by
      apply BitVec.eq_of_toNat_eq
      unfold negateIf
      split <;> simp only [Bits.zext, BitVec.toNat_setWidth, BitVec.toNat_neg] <;> omega
    rw [cut, cut]
    simp only [BitVec.sdiv_eq, BitVec.srem_eq] at k
    unfold l b
    cases hn : BitVec.msb n <;> cases hd : BitVec.msb d <;> rw [hn, hd] at k <;> exact k

/-! ## Branches and traps -/

/-- Use the flag projections from `cmp_zf`, `cmp_cf`, `cmp_slt` or `Computes.test`.
Both displacement encodings decode to a sign-extended offset. -/
theorem Computes.jccOf {c : Cond} {b : Bool} (test : c.holds a.flags = b)
    (low : (a.rip + d).toNat < 2 ^ 47)
    (taken : b = true → Q { a with rip := a.rip + d } x.mem)
    (skip : b = false → Q a x.mem) :
    s.Computes (.branch (.jcc c .b64 d)) a x Q :=
  .jcc low (fun h => taken (test.symm.trans h)) fun h => skip (test.symm.trans h)

/-- UD2 has no normal continuation. The fault uses the saved, pre-fetch RIP. -/
theorem Computes.ud2 (fault : s.onFault .invalidOpcode x) : s.Computes (.move .ud2) a x Q :=
  fun _ _ _ => fault

open Linux in
theorem ud2_sigill (A : Allocator) (i : Nat) (u : UserRegs) :
    Linux.fault A i u .invalidOpcode =
      signalFault i u Exception.invalidOpcode.vector [] SIGILL ILL_ILLOPN u.rip := rfl

end X86.User.WpEnv

/-! ## Scalar execution under a Linux program invariant -/
namespace LambekX86Proof
open X86 X86.User X86.User.Linux

variable {ω : Type} (h : UserConfig) (f : Footprint) (W : World interface ω)
    (goal : TraceSpec interface)

abbrev Post := IntRegs → View interface State → Prop

/-- A single instruction, with the same continuation interface as the demo.
The subset parameter of `Program.Steps` selects `scalarIsa`. -/
def Step (a : IntRegs) (v : View interface State) (Q : Post) : Prop :=
  ∀ σ (p : Program σ) y, (∀ b w, Q b w → p.After y b w) →
    p.Steps lambekScalarSubset h f W goal 0 y a v

/-- Finite execution trees. The postcondition may hold immediately, and
each instruction can have many results, including unspecified flags. -/
inductive Block (Q : Post) : Post
  | done {a v} (out : Q a v) : Block Q a v
  | step {a v P} (first : Step h f W goal a v P)
      (rest : ∀ b w, P b w → Block Q b w) : Block Q a v

variable {h f W goal} {a : IntRegs} {v : View interface State} {P Q : Post}
    {bs : List Byte} {i : Instr} {next : U64}

/-- Consume a fetch from `portableBytes.fetches` or `portableBytes.inCode`. -/
theorem Step.compute (fetch : Fetches lambekScalarSubset h f a v bs i next)
    (exec : ∀ onFault j saved,
      let s : WpEnv := ⟨h, v.kernel.space, f, onFault, ⟨h.cfg.cpu j, saved⟩⟩
      Plain saved.user → s.Restarts ⟨saved, v.mem, false⟩ →
      s.Computes i { a with rip := next } ⟨saved, v.mem, false⟩ fun b m =>
        Q b { v with mem := m }) :
    Step h f W goal a v Q :=
  fun _ _ _ after => .compute fetch fun _ _ _ o _ restarts r ordinary now =>
    (exec _ _ _ o.user restarts r ordinary now).mono fun _ _ _ ⟨saved, b, same, out⟩ =>
      ⟨saved, b, same, after _ _ out⟩

theorem Block.seq (first : Block h f W goal P a v)
    (rest : ∀ b w, P b w → Block h f W goal Q b w) : Block h f W goal Q a v := by
  induction first with
  | done out => exact rest _ _ out
  | step now _ ih => exact .step now ih

theorem Block.compute (fetch : Fetches lambekScalarSubset h f a v bs i next)
    (exec : ∀ onFault j saved,
      let s : WpEnv := ⟨h, v.kernel.space, f, onFault, ⟨h.cfg.cpu j, saved⟩⟩
      Plain saved.user → s.Restarts ⟨saved, v.mem, false⟩ →
      s.Computes i { a with rip := next } ⟨saved, v.mem, false⟩ fun b m =>
        Block h f W goal Q b { v with mem := m }) :
    Block h f W goal Q a v :=
  .step (.compute fetch exec) fun _ _ tail => tail

theorem Block.sets {g value} (fetch : Fetches lambekScalarSubset h f a v bs i next)
    (sets : WpEnv.Sets i g value)
    (k : ∀ flags, Block h f W goal Q { a.set g (value a.gpr) with rip := next, flags } v) :
    Block h f W goal Q a v :=
  .compute fetch fun _ _ _ _ _ => sets _ _ _ _ k

/-- A do-while loop. The body includes its back edge, so the invariant can
record the loop-head RIP, a partially filled buffer and a shrinking dividend. -/
theorem Block.repeatUntilZero (g : Gpr) (inv : Nat → Post) {n : Nat} (start : inv n a v)
    (body : ∀ m b w, inv m b w → Block h f W goal (fun c z =>
      (c.gpr.get g = 0#64 → Q c z) ∧
      (c.gpr.get g ≠ 0#64 → ∃ j, j < m ∧ inv j c z)) b w) :
    Block h f W goal Q a v := by
  induction n using Nat.strongRecOn generalizing a v with
  | ind n ih =>
    refine (body n a v start).seq fun c z out => ?_
    by_cases zero : c.gpr.get g = 0#64
    · exact .done (out.1 zero)
    obtain ⟨j, smaller, again⟩ := out.2 zero
    exact ih j smaller again

end LambekX86Proof
