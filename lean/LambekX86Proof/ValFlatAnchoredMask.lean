import LambekX86Proof.ValFlatAnchoredEffect
import LambekX86Proof.ValFlatTemplatesAluFrame

/-! The sign-mask temporary can itself be the first write to the frame. -/
namespace LambekX86Proof.Flat.Stitch.ScratchAlu
open LambekBackend hiding Flags
open LambekSpec hiding Instr
open _root_.X86 _root_.X86.User _root_.X86.User.Linux RuntimeWP Alu

variable {c : Site} {v : V} {t : FileRegs} {i j off : Nat} {f : Flags} {Q : Post}
  {xs : NativeLower.Code}

def Temp (c : Site) (t : FileRegs) (off : Nat) :=
  (t.get .rsp).toNat + off + 8 ≤ c.run.x.rsp ∧ off % 8 = 0

theorem maskStore (span : Span c.ctx (native (saveMask off)) i j)
    (room : c.space v t) (temp : Temp c t off)
    (next : ∀ y, Code c.view c.run.base c.run.fp y →
      Dirty c ((t.get .rsp).toNat+off) ((t.get .rsp).toNat+off+8) v y →
      (tempPtr t off).toNat < 2^47 → (tempPtr t off).toNat % 8 = 0 →
      PointsTo y.kernel.space c.run.fp y.mem .read (tempPtr t off).toNat (t.get .rdx).toBytes →
      c.run.block Q ⟨t,c.ctx.pcAt j,f⟩ y) :
    c.run.block Q ⟨t,c.ctx.pcAt i,f⟩ v := by
  obtain ⟨endp,pad⟩ := temp
  have limit := room.reserve.pages.low
  unfold taskSize pageBytes at limit
  have eq : (tempPtr t off).toNat = (t.get .rsp).toNat+off := by
    unfold tempPtr Bits.toNat
    rw [BitVec.ofInt_natCast,BitVec.toNat_add,BitVec.toNat_ofNat]
    unfold Bits.toNat at endp
    omega
  have lo : c.cursor ≤ (tempPtr t off).toNat := by have := room.above; omega
  have hi : (tempPtr t off).toNat + 8 ≤ c.run.x.rsp := by omega
  have al : (tempPtr t off).toNat % 8 = 0 := by have := room.align; omega
  have request := room.reserve.probe lo hi al
  obtain ⟨_,ins,rfl⟩ := Ctrl.fixed (p := .storeMem .u64 .rsp off .rdx) span rfl rfl
  have write := storeStack_or_fault (W := c.run.W) (src := .rdx)
    (origin := .regs (some .rsp) none) (d := Bits.ofInt 64 (Int.ofNat off))
    request (room.path.abort room.trace)
    (ins.fetch room.code (a := ⟨t,c.ctx.pcAt i,f⟩) rfl c.run.ready rfl) WpEnv.scalarAddr_base
  refine .step ((LinuxAdvance.ofStackAccess write).thenBlock ?_) (fun _ _ h => h)
  intro b y stored
  obtain ⟨rfl,done⟩ := room.reserve.write request lo stored
  have dirty : Dirty c ((t.get .rsp).toNat+off) ((t.get .rsp).toNat+off+8) v y :=
    .cons (Nat.le_of_eq eq.symm) (by rw [eq]; exact Nat.le_refl _) done .refl
  exact next _ (dirty.code room.code (by have := room.below; omega)) dirty (by omega) al done.held

theorem liftEffect {u : FileRegs} {ts : Option Template} (work : Effect ts t u)
    (span : Span c.ctx ts i j) (code : Code c.view c.run.base c.run.fp v)
    (tail : ∀ flags, c.run.block Q ⟨u,c.ctx.pcAt j,flags⟩ v) :
    c.run.block Q ⟨t,c.ctx.pcAt i,f⟩ v :=
  (LinuxBlock.ofBlock (work f span code (Q := c.run.block Q)
    (fun flags _ => .done (tail flags)))).seq (fun _ _ h => h)

theorem signed_block {d m k : UInt64} {r : Bool} {z x : X86Reg}
    (valid : divConstValid d m k true = true)
    (span : Span c.ctx (native (signedCode off d m k r z x)) i j)
    (room : c.space v t) (temp : Temp c t off)
    (next : ∀ u : FileRegs, ∀ y flags, Code c.view c.run.base c.run.fp y →
      Dirty c ((t.get .rsp).toNat + off) ((t.get .rsp).toNat + off + 8) v y →
      u.get (reg z) = quotient r true (t.get (reg x)) d.toBitVec →
      Framed t u (reg z :: divTemps) → c.run.block Q ⟨u,c.ctx.pcAt j,flags⟩ y) :
    c.run.block Q ⟨t,c.ctx.pcAt i,f⟩ v := by
  unfold signedCode at span
  rw [native_append,native_append,native_append,native_append] at span
  obtain ⟨_,s1,post⟩ := span.cut
  obtain ⟨_,s2,load⟩ := s1.cut
  obtain ⟨_,s3,body⟩ := s2.cut
  obtain ⟨_,pre,save⟩ := s3.cut
  obtain ⟨a,init,num,mask,fa⟩ := Effect.prepare x t
  obtain ⟨b,work,value,fb⟩ := magicBody valid r _ _ num
  obtain ⟨u,finish,result,fu⟩ := Effect.signPost b z r _ _ value
  have sp := fa .rsp (by decide)
  have pb : tempPtr b off = tempPtr a off := by rw [tempPtr,fb .rsp (by decide)]; rfl
  apply liftEffect init pre room.code
  intro flags
  apply maskStore save
  · unfold Site.space; rw [sp]; exact room
  · unfold Temp; rw [sp]; exact temp
  intro y code mem low al held
  apply liftEffect work body code
  intro fl
  refine (LinuxBlock.ofBlock (loadMask_block (Q := c.run.block Q) (f := fl) load code pb low al held
    (.done ?_))).seq (fun _ _ h => h)
  rw [mask]
  apply liftEffect finish post code
  intro f'
  rw [sp] at mem
  refine next _ _ _ code mem result ?_
  intro g ng
  have free : g ∉ divTemps := fun h => ng (List.mem_cons_of_mem _ h)
  exact (fu g ng).trans ((fb g free).trans (fa g free))

end LambekX86Proof.Flat.Stitch.ScratchAlu
