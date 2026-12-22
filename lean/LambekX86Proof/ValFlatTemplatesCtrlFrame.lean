import LambekX86Proof.ValFlatTemplatesCtrlSites

namespace LambekX86Proof.Flat
open LambekBackend hiding Flags
open LambekSpec hiding Instr
open _root_.X86 _root_.X86.User _root_.X86.User.Linux RuntimeWP
open Alu

namespace Ctrl
variable {c : Context} {t u : FileRegs} {f : Flags} {v : V} {Q : Post}
  {i j n dest : Nat} {a : IntRegs} {r : X86Reg}

open LambekBackend.NativeLower (Frame prologue epilogue)
variable {g : Frame} {bp : U64}

def reserved (g : Frame) (bp : U64) :=
  let raw := bp - BitVec.ofNat 64 g.spec.bytes
  if 16 < g.spec.align then raw &&& -BitVec.ofNat 64 g.spec.align else raw

def entered (g : Frame) (bp : U64) (t : FileRegs) :=
  if g.link then (t.set .rbp bp).set .rsp (reserved g bp) else t

def pushed (g : Frame) (bp : U64) (t : FileRegs) (v : V) :=
  if g.link then storeAt v bp (t.get .rbp) else v

theorem reserved_bounds (size : g.spec.bytes ≤ bp.toNat) (start : bp.toNat % 16 = 0)
    (bytes : g.spec.bytes % 16 = 0) (power : g.spec.align.isPowerOfTwo)
    (mult : 16 ∣ g.spec.align) (small : g.spec.align < 2^64) :
    (reserved g bp).toNat % g.spec.align = 0 ∧
      ∃ pad, pad ≤ g.spec.align - 16 ∧
        (reserved g bp).toNat + g.spec.bytes + pad = bp.toNat := by
  have bound := Nat.lt_of_le_of_lt size bp.isLt
  have raw : (bp - BitVec.ofNat 64 g.spec.bytes).toNat = bp.toNat - g.spec.bytes := by
    unfold Bits.toNat at size ⊢
    rw [BitVec.toNat_sub_of_not_usubOverflow,BitVec.toNat_ofNat,Nat.mod_eq_of_lt bound]
    simp [BitVec.usubOverflow,Nat.mod_eq_of_lt bound,size]
  have al : (bp - BitVec.ofNat 64 g.spec.bytes).toNat % 16 = 0 := by rw [raw]; omega
  unfold reserved
  dsimp only
  split
  · have eq : Bits.toNat (BitVec.ofNat 64 g.spec.align) = g.spec.align := Nat.mod_eq_of_lt small
    obtain ⟨ok,pad,hp,last⟩ := frameRoundDown (align := BitVec.ofNat 64 g.spec.align)
      (by rw [eq]; exact power) (by rw [eq]; exact mult) al
    rw [eq] at ok hp
    rw [raw] at last
    exact ⟨ok,pad,hp,by omega⟩
  · have := Nat.le_of_dvd (Nat.pos_of_isPowerOfTwo power) mult
    rw [show g.spec.align = 16 by omega]
    exact ⟨al,0,Nat.zero_le _,by omega⟩

private theorem reserve_script (span : AtCode c i j (prologue .x86_64 g)) (link : g.link = true) :
    ∃ b d p q, At c.view i b (.stack (.push .b64 (.reg (.low .rbp)))) ∧
      At c.view (i+b) d (movR .b64 .rbp .rsp) ∧
      (if 16 < g.spec.align ∨ g.spec.bytes ≠ 0 then
        At c.view (i+b+d) p (opI .sub .b64 .rsp (BitVec.ofNat 64 g.spec.bytes)) else p = 0) ∧
      (if 16 < g.spec.align then
        At c.view (i+b+d+p) q (opI .and .b64 .rsp (-BitVec.ofNat 64 g.spec.align)) else q = 0) ∧
      j = i+b+d+p+q := by
  simp only [prologue,link,Bool.not_true,Bool.false_eq_true,↓reduceIte] at span
  by_cases wide : 16 < g.spec.align
  · rw [ite_eq_left wide] at span
    have h := span.plain (a := LambekBackend.X86.enter g.spec.bytes g.spec.align) rfl
    rw [LambekBackend.X86.enter,ite_eq_left wide] at h
    obtain ⟨k,s1,rest⟩ := Span.cut (xs := atoms [LambekBackend.X86.push .rbp])
      (ys := atoms [LambekBackend.X86.mov .rbp .rsp,
        .imm .sub .rsp g.spec.bytes,.imm .band .rsp (-Int.ofNat g.spec.align)]) h
    obtain ⟨m,s2,rest⟩ := Span.cut (xs := atoms [LambekBackend.X86.mov .rbp .rsp])
      (ys := atoms [.imm .sub .rsp g.spec.bytes,.imm .band .rsp (-Int.ofNat g.spec.align)]) rest
    obtain ⟨w,s3,s4⟩ := Span.cut (xs := atoms [.imm .sub .rsp g.spec.bytes])
      (ys := atoms [.imm .band .rsp (-Int.ofNat g.spec.align)]) rest
    have one {z : LambekBackend.X86.Atom} {ins : Instr} {i j}
        (h : Span c (atoms [z]) i j) (e : atom z = some ins) :
        At c.view i z.bytes.length ins ∧ j = i+z.bytes.length := by
      simp only [atoms,List.mapM_cons,e,List.mapM_nil,bind,pure,Option.bind_some] at h
      exact h.one
    obtain ⟨push,rfl⟩ := one s1 rfl
    obtain ⟨mov,rfl⟩ := one s2 rfl
    obtain ⟨sub,rfl⟩ := one s3 rfl
    obtain ⟨band,rfl⟩ := one s4 rfl
    simp only [ite_eq_left wide,ite_eq_left (Or.inl wide)]
    refine ⟨_,_,_,_,push,mov,sub,?_,rfl⟩
    change At _ _ _ (opI .and .b64 .rsp (BitVec.ofInt 64 (-Int.ofNat g.spec.align))) at band
    rw [BitVec.ofInt_neg] at band
    exact band
  · rw [ite_eq_right wide] at span
    obtain ⟨_,both,tail⟩ := cut span
    obtain ⟨_,s1,s2⟩ := cut (xs := [.x (.pushReg .rbp)]) (ys := [.x (.movReg .rbp .rsp)]) both
    obtain ⟨_,push,rfl⟩ := fixed s1 rfl rfl
    obtain ⟨_,mov,rfl⟩ := fixed s2 rfl rfl
    by_cases zero : g.spec.bytes = 0
    · simp [zero] at tail
      exact ⟨_,_,0,0,push,mov,by simp [wide,zero],by simp [wide],tail.empty⟩
    · rw [ite_eq_right (mt eq_of_beq zero)] at tail
      obtain ⟨_,sub,rfl⟩ := fixed tail rfl rfl
      exact ⟨_,_,_,0,push,mov,by rw [ite_eq_left (.inr zero)]; exact sub,
        by rw [ite_eq_right wide],rfl⟩

structure FrameSpace (c : Context) (g : Frame) (a : IntRegs) (v : V) (bp : U64) : Prop where
  room : g.link = true → ∃ old, Slot c.fp v bp old
  above : g.link = true → c.base + c.view.baseVaddr + c.view.textBytes.length ≤ bp.toNat
  rsp : g.link = true → a.gpr.get .rsp = bp + 8#64
  apart : v.kernel.space.Apart

theorem prologue_block (span : AtCode c i j (prologue .x86_64 g))
    (code : Code c.view c.base c.fp v) (ip : a.rip = c.pcAt i)
    (space : FrameSpace c g a v bp)
    (k : let y := pushed g bp a.gpr v
         Code c.view c.base c.fp y →
         (g.link = true → PointsTo y.kernel.space c.fp y.mem .read bp.toNat
           (a.gpr.get .rbp).toBytes) →
         ∀ flags, c.wp Q ⟨entered g bp a.gpr,c.pcAt j,flags⟩ y) : c.wp Q a v := by
  cases link : g.link with
  | false =>
    simp [prologue,link] at span
    simp [entered,pushed,link,span.empty,← ip] at k
    exact k code a.flags
  | true =>
    obtain ⟨_,slot⟩ := space.room link
    obtain ⟨b,d,p,q,push,mov,sub,band,rfl⟩ := reserve_script span link
    let y := storeAt v bp (a.gpr.get .rbp)
    have cy : Code c.view c.base c.fp y :=
      ⟨code.text.store_outside space.apart (.inl (space.above link)),code.low⟩
    simp only [pushed,entered,link,↓reduceIte] at k
    refine saveBase c.ready code push ip slot space.apart (space.rsp link) fun held =>
      .compute (mov.fetch cy rfl c.ready rfl) fun _ _ _ _ _ =>
      .movScalar .b64 .rbp (.reg (.low .rsp)) ?_
    specialize k cy (fun _ => held)
    let t := (a.gpr.set .rsp bp).set .rbp bp
    have same (x : U64) : t.set .rsp x = (a.gpr.set .rbp bp).set .rsp x := by
      apply Table.ext
      intro r
      cases r <;> rfl
    have next (flags : Flags) :
        c.wp Q ⟨t.set .rsp (bp - BitVec.ofNat 64 g.spec.bytes),c.pcAt (i+b+d+p),flags⟩ y := by
      unfold reserved at k
      dsimp only at k
      split at band
      · rename_i h
        rw [ite_eq_left h] at k
        refine .sets (band.fetch cy rfl c.ready rfl) (.aluScalar .and .b64 .rsp
          (.imm (-BitVec.ofNat 64 g.spec.align))) fun f => ?_
        change c.wp Q ⟨(t.set .rsp _).set .rsp ((bp - BitVec.ofNat 64 g.spec.bytes) &&&
          -BitVec.ofNat 64 g.spec.align),_,f⟩ y
        rw [set_twice,same]
        exact k _
      · rename_i h
        rw [ite_eq_right h,band,Nat.add_zero] at k
        rw [same]
        exact k _
    split at sub
    · exact .compute (sub.fetch cy rfl c.ready rfl) fun _ _ _ _ _ =>
        .subRsp (BitVec.ofNat 64 g.spec.bytes) (next _)
    · rename_i h
      have zero : g.spec.bytes = 0 := by omega
      rw [sub,Nat.add_zero,zero,show BitVec.ofNat 64 0 = 0#64 by rfl,BitVec.sub_zero] at next
      have eq : t.set .rsp bp = t := set_same t .rsp
      rw [eq] at next
      exact next _

theorem epilogue_block {saved : U64} (span : AtCode c i j (NativeLower.epilogue .x86_64 g))
    (code : Code c.view c.base c.fp v) (ip : a.rip = c.pcAt i)
    (held : g.link = true → a.gpr.get .rbp = bp ∧ bp.toNat % 8 = 0 ∧ bp.toNat < 2^47 ∧
      PointsTo v.kernel.space c.fp v.mem .read bp.toNat saved.toBytes)
    (k : let b := if g.link then ((a.set .rsp bp).set .rsp (bp+8#64)).set .rbp saved else a
         c.wp Q {b with rip := c.pcAt j} v) : c.wp Q a v := by
  cases link : g.link with
  | false =>
    simp [NativeLower.epilogue,link] at span
    simpa [link,span.empty,← ip] using k
  | true =>
    obtain ⟨eq,al,low,ptr⟩ := held link
    simp only [NativeLower.epilogue,link,Bool.not_true,Bool.false_eq_true,↓reduceIte] at span k
    obtain ⟨_,s1,s2⟩ := cut (xs := [.x (.movReg .rsp .rbp)]) (ys := [.x (.popReg .rbp)]) span
    obtain ⟨_,mov,rfl⟩ := fixed s1 rfl rfl
    obtain ⟨_,pop,rfl⟩ := fixed s2 rfl rfl
    subst bp
    exact .compute (mov.fetch code ip c.ready rfl) fun _ _ _ _ _ =>
      .movScalar .b64 .rsp (.reg (.low .rbp)) (.compute (pop.fetch code rfl c.ready rfl)
        fun _ _ _ pl rs => .pop pl rs al low rfl ptr k)

end Ctrl
end LambekX86Proof.Flat
