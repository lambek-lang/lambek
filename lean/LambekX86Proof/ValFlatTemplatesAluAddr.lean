import LambekX86Proof.ValFlatTemplatesAluMove

namespace LambekX86Proof.Flat.Alu
open LambekBackend hiding Flags
open LambekSpec hiding Instr
open _root_.X86 _root_.X86.User _root_.X86.User.Linux RuntimeWP
open LambekBackend.X86 (Atom)

variable {d x y : X86Reg} {c : Context} {i j : Nat} {t : FileRegs} {v : V} {Q : Post}
    {f : Flags} {h : RawHeap} {img : ImageOffsets}

theorem imm_bits (n : Int) : (mssaImm n).toBitVec = BitVec.ofInt 64 n := by
  apply BitVec.eq_of_toNat_eq
  change ((n % (18446744073709551616 : Int)).toNat % 2^64) = _
  rw [BitVec.toNat_ofInt]
  omega

theorem Effect.lea (t : FileRegs) (d x : X86Reg) (n : Int) :
    Effect (native [.x (.leaDisp d x n)]) t
      (t.set (reg d) (t.get (reg x) + (mssaImm n).toBitVec)) := by
  rw [imm_bits]
  apply Effect.plain (a := [.mem .lea .u64 d x n]) _ rfl
  apply Effect.atom rfl
  intro _ _
  exact Run.one (fun _ => rfl) fun k => .leaBase (k _ trivial)

theorem Effect.sib (t : FileRegs) (d b x : X86Reg) {s : Nat}
    (scaleOK : [1,2,4,8].contains s = true) (n : Int) :
    Effect (native [.x (.leaSib d b x s n)]) t (t.set (reg d)
      (t.get (reg b) + t.get (reg x) * BitVec.ofNat 64 s + (mssaImm n).toBitVec)) := by
  rw [imm_bits]
  simp at scaleOK
  rcases scaleOK with rfl|rfl|rfl|rfl
  all_goals
    apply Effect.plain _ rfl
    change Effect (atoms [_]) _ _
    apply Effect.atom rfl
    intro _ _
    apply Run.one (fun _ => rfl)
    intro env state ip K k
    apply WpEnv.Computes.leaSib
    rw [BitVec.shiftLeft_eq_mul_twoPow]
    exact k _ trivial

theorem Effect.sib1 (t : FileRegs) (d b x : X86Reg) :
    Effect (native [.x (.leaSib d b x 1 0)]) t (t.set (reg d) (t.get (reg b) + t.get (reg x))) := by
  have a := Effect.sib t d b x (s := 1) (by decide) 0
  change Effect _ t (t.set _ (_ + _ * 1#64 + 0#64)) at a
  simpa only [BitVec.mul_one,BitVec.add_zero] using a

/-- An immediate displacement outside signed disp32 is materialized in R11. -/
theorem Effect.baseDisp {ctx : NativeLower.Ctx} {k : Nat} {n : Int}
    {xs : NativeLower.Code} (arch : ctx.arch = .x86_64)
    (base : ctx.reg k = .ok (.x86Gpr x)) (free : x ≠ .r11)
    (lower : NativeLower.addr ctx (.baseDisp k n) (.x86Gpr d) = .ok xs) (t : FileRegs) :
    ∃ u : FileRegs, Effect (native xs) t (u.set (reg d) (t.get (reg x) + (mssaImm n).toBitVec)) ∧
      ∀ g, g ≠ .r11 → u.get g = t.get g := by
  simp only [NativeLower.addr,base,arch,bind,Except.bind,move_ok] at lower
  split at lower
  · subst n; cases Except.ok.inj lower
    rw [show (mssaImm 0).toBitVec = 0#64 by rfl,BitVec.add_zero]
    exact ⟨_,Effect.move t d x,fun _ _ => rfl⟩
  split at lower
  · cases Except.ok.inj lower
    exact ⟨_,Effect.lea t d x n,fun _ _ => rfl⟩
  cases Except.ok.inj lower
  have a := Effect.literal t .r11 (NativeLower.disp .x86_64 n)
  have b := a.append (Effect.sib1 _ d x .r11)
  rw [read_other free, Table.get_set_self] at b
  exact ⟨_,b,fun g ne => by rw [Table.get_set',ite_eq_right (show g ≠ reg .r11 from ne)]⟩

theorem Effect.indexed {ctx : NativeLower.Ctx} {b k s : Nat} {n : Int}
    {xs : NativeLower.Code} (arch : ctx.arch = .x86_64)
    (base : ctx.reg b = .ok (.x86Gpr x)) (idx : ctx.reg k = .ok (.x86Gpr y))
    (scaleOK : [1,2,4,8].contains s = true)
    (lower : NativeLower.addr ctx (.sib b k s n) (.x86Gpr d) = .ok xs) (t : FileRegs) :
    ∃ u : FileRegs, Effect (native xs) t (u.set (reg d)
        (t.get (reg x) + t.get (reg y) * BitVec.ofNat 64 s + (mssaImm n).toBitVec)) ∧
      ∀ g, g ≠ .r10 → g ≠ .r11 → u.get g = t.get g := by
  have ne : (s == 16) = false := by simp at scaleOK; simp; omega
  simp only [NativeLower.addr,base,idx,arch,bind,Except.bind,ne,Bool.false_eq_true,↓reduceIte] at lower
  split at lower
  · cases Except.ok.inj lower
    exact ⟨_,Effect.sib t d x y scaleOK n,fun _ _ _ => rfl⟩
  cases Except.ok.inj lower
  have a := ((Effect.sib t .r10 x y scaleOK 0).append
    (Effect.literal _ .r11 (NativeLower.disp .x86_64 n))).append (Effect.sib1 _ d .r10 .r11)
  rw [read_other (by decide : X86Reg.r10 ≠ .r11), Table.get_set_self,Table.get_set_self,
    show (mssaImm 0).toBitVec = 0#64 by rfl,BitVec.add_zero] at a
  refine ⟨_,a,fun g n10 n11 => ?_⟩
  change ((t.set .r10 _).set .r11 _).get g = _
  rw [Table.get_set',ite_eq_right n11,Table.get_set',ite_eq_right n10]

theorem Effect.stackAddr (t : FileRegs) (d : X86Reg) (offset : Nat) (n : Int) :
    Effect (native [.x (.leaDisp d .rsp (NativeLower.disp .x86_64 (Int.ofNat offset + n)))])
      t (t.set (reg d) (BitVec.ofNat 64 ((t.get .rsp).toNat + offset) + (mssaImm n).toBitVec)) := by
  have a := Effect.lea t d .rsp (Int.ofNat (NativeLower.disp .x86_64 (Int.ofNat offset + n)))
  rw [imm_bits,Int.ofNat_eq_natCast,BitVec.ofInt_natCast] at a
  change Effect _ _ (t.set _ (t.get .rsp + (mssaImm (Int.ofNat offset + n)).toBitVec)) at a
  rw [imm_bits,BitVec.ofInt_add,Int.ofNat_eq_natCast,BitVec.ofInt_natCast] at a
  rw [BitVec.ofNat_add,BitVec.ofNat_toNat,BitVec.setWidth_eq,BitVec.add_assoc,imm_bits]
  exact a

/-- Layout addresses precede relocation. Only the image base is added by
the live RIP, for both forward and backward references. -/
theorem leaRel_block {target : RelocTarget} {addr : Int}
    (span : Span c (some [((LambekBackend.X86.RelOp.lea d).bytes.length + 4,
      .rel (.lea d) target)]) i j)
    (link : address c.view c.layout c.fn i target = some addr)
    (code : RuntimeWP.Code c.view c.base c.fp v)
    (k : c.wp Q ⟨t.set (reg d) (BitVec.ofNat 64 c.base + BitVec.ofInt 64 addr),c.pcAt j,f⟩ v) :
    c.wp Q ⟨t,c.pcAt i,f⟩ v := by
  obtain ⟨ts,eq,sl,last⟩ := span
  cases eq
  let len := (LambekBackend.X86.RelOp.lea d).bytes.length + 4
  have mem : FlatSite.mk i len (.rel (.lea d) target) ∈ c.fn.sites := by
    simpa [startOf,place,siteLen,len] using sl [] len (.rel (.lea d) target) [] rfl
  have stop : j = i+len := by simpa [startOf,place,siteLen,len] using last
  subst j
  obtain ⟨op,res,ins,_⟩ := checkFlatX86_site c.valid c.placed c.member mem
  simp only [resolve,link,bind,Option.bind_some,Option.bind_eq_some_iff,pure,
    Option.some.injEq] at res
  obtain ⟨_,_,rfl⟩ := res
  refine .compute (ins.fetch code rfl c.ready rfl) fun _ _ _ _ _ => .leaRip ?_
  have cancel : pc c.view c.base (i+len) +
      Bits.ofInt 64 (addr - Int.ofNat (origin c.view + (i+len))) =
      BitVec.ofNat 64 c.base + BitVec.ofInt 64 addr := by
    have e : pc c.view c.base (i+len) = BitVec.ofNat 64 c.base +
        BitVec.ofNat 64 (origin c.view + (i+len)) := by
      simp only [pc,origin,Bits.ofNat,BitVec.ofNat_add,BitVec.add_assoc]
    rw [e,Bits.ofInt,Int.sub_eq_add_neg,BitVec.ofInt_add,BitVec.ofInt_neg,
      Int.ofNat_eq_natCast,BitVec.ofInt_natCast,BitVec.add_assoc,BitVec.add_comm
      (BitVec.ofNat 64 (origin c.view + (i+len))),← BitVec.sub_eq_add_neg,BitVec.sub_add_cancel]
  rw [← cancel] at k
  exact k

private theorem codeBias (xs : List (FuncId × Nat)) (id base origin : Nat) :
    (xs.map (fun p => (p.1,base + (origin + p.2)))).lookup id =
      ((xs.map (fun p => (p.1,origin + p.2))).lookup id).map (base + ·) := by
  induction xs with
  | nil => rfl
  | cons p xs ih =>
    simp only [List.map_cons,List.lookup_cons]
    split <;> first | rfl | exact ih

theorem fnAddr_block {id val : Nat}
    (span : Span c (native [.x (.leaRipFn d id)]) i j)
    (raw : AddressRel c.view 0 img c.layout.heap)
    (live : AddressRel c.view c.base img h) (found : h.codeAddrs.lookup id = some val)
    (code : RuntimeWP.Code c.view c.base c.fp v)
    (k : c.wp Q ⟨t.set (reg d) (BitVec.ofNat 64 val),c.pcAt j,f⟩ v) :
    c.wp Q ⟨t,c.pcAt i,f⟩ v := by
  have bias : h.codeAddrs.lookup id =
      (c.layout.heap.codeAddrs.lookup id).map (c.base + ·) := by
    rw [raw.code,live.code]
    simpa only [origin,Nat.zero_add,Nat.add_assoc] using codeBias img.text id c.base (origin c.view)
  rw [bias] at found
  obtain ⟨a,lookup,rfl⟩ := Option.map_eq_some_iff.mp found
  have rel : address c.view c.layout c.fn i (.func id) = some (Int.ofNat a) := by
    rw [address,lookup]; rfl
  rw [BitVec.ofNat_add] at k
  apply leaRel_block (d := d) _ rel code k
  rw [native_single,template] at span
  exact span

theorem ripStatic_block {id loc : Nat} {n : Int} {val : UInt64}
    (span : Span c (native [.x (.leaRipStatic d id n)]) i j)
    (raw : AddressRel c.view 0 img c.layout.heap)
    (live : AddressRel c.view c.base img h) (found : h.staticLocs.lookup id = some loc)
    (bits : mssaBits h (.ptr loc 0) = some val)
    (code : RuntimeWP.Code c.view c.base c.fp v)
    (k : c.wp Q ⟨t.set (reg d) ((val + mssaImm n).toBitVec),c.pcAt j,f⟩ v) :
    c.wp Q ⟨t,c.pcAt i,f⟩ v := by
  obtain ⟨b,off,file,addr,bs,data,ro,⟨get,_⟩,_,base,_⟩ := live.statics id loc found
  obtain ⟨l,atL⟩ := Option.isSome_iff_exists.mp (raw.complete id off data)
  obtain ⟨b',_,_,_,_,data',ro',⟨get',_⟩,_,base',_⟩ := raw.statics id l atL
  cases Option.some.inj (data'.symm.trans data)
  cases Option.some.inj (ro'.symm.trans ro)
  have rel : address c.view c.layout c.fn i (.static id n) = some (Int.ofNat b'.baseAddr+n) := by
    simp [address,atL,get']
  simp [mssaBits,get,guard] at bits
  subst val
  have eq : (UInt64.ofNat b.baseAddr + mssaImm n).toBitVec =
      BitVec.ofNat 64 c.base + BitVec.ofInt 64 (Int.ofNat b'.baseAddr+n) := by
    change BitVec.ofNat 64 b.baseAddr + (mssaImm n).toBitVec = _
    simp only [base,base',imm_bits,BitVec.ofInt_add,Int.ofNat_eq_natCast,
      BitVec.ofInt_natCast,Nat.zero_add,BitVec.ofNat_add,BitVec.add_assoc]
  rw [eq] at k
  apply leaRel_block (d := d) _ rel code k
  rw [native_single,template] at span
  exact span

end LambekX86Proof.Flat.Alu
