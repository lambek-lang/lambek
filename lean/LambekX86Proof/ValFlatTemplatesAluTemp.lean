import LambekX86Proof.ValFlatTemplatesAluSign

namespace LambekX86Proof.Flat.Alu
open LambekBackend hiding Flags
open LambekSpec hiding Instr
open _root_.X86 _root_.X86.User _root_.X86.User.Linux RuntimeWP
open LambekBackend.X86 (Atom)

variable {c : Context} {v : V} {t : FileRegs} {i j off : Nat} {f : Flags} {Q : Post}
  {p value : U64} {old : List Byte}

def saveMask (off : Nat) : NativeLower.Code := [.x (.storeMem .u64 .rsp off .rdx)]
def loadMask (off : Nat) : NativeLower.Code := [.x (.loadMem .u64 .rdx .rsp off)]
def tempPtr (t : FileRegs) (off : Nat) := t.get .rsp + BitVec.ofInt 64 (↑off)

theorem saveMask_block (span : Span c (native (saveMask off)) i j)
    (code : RuntimeWP.Code c.view c.base c.fp v)
    (eq : tempPtr t off = p) (slot : Slot c.fp v p old)
    (k : c.wp Q ⟨t,c.pcAt j,f⟩ (storeAt v p (t.get .rdx))) :
    c.wp Q ⟨t,c.pcAt i,f⟩ v := by
  obtain ⟨ins,rfl⟩ := Span.one
    (n := (Atom.mem .store .u64 .rdx .rsp (↑off)).bytes.length)
    (ins := put .rdx (addr .rsp (.ofInt 64 (↑off)))) (Span.plain (p := .storeMem .u64 .rsp off .rdx)
      (a := [.mem .store .u64 .rdx .rsp off]) span rfl)
  refine .compute (ins.fetch code rfl c.ready rfl) fun _ _ _ pl rs =>
    .storeMem pl rs (.inr rfl) ?_ slot.low .b64 (.reg (.low .rdx))
      slot.aligned slot.write slot.size k
  rw [WpEnv.scalarAddr_base]
  exact eq

theorem loadMask_block (span : Span c (native (loadMask off)) i j)
    (code : RuntimeWP.Code c.view c.base c.fp v)
    (eq : tempPtr t off = p) (low : p.toNat < 2^47) (align : p.toNat % 8 = 0)
    (held : PointsTo v.kernel.space c.fp v.mem .read p.toNat value.toBytes)
    (k : c.wp Q ⟨t.set .rdx value,c.pcAt j,f⟩ v) :
    c.wp Q ⟨t,c.pcAt i,f⟩ v := by
  obtain ⟨ins,rfl⟩ := Span.one
    (n := (Atom.mem .mov .u64 .rdx .rsp (↑off)).bytes.length)
    (ins := getWord .rdx (addr .rsp (.ofInt 64 (↑off)))) (Span.plain (p := .loadMem .u64 .rdx .rsp off)
      (a := [.mem .mov .u64 .rdx .rsp off]) span rfl)
  refine .compute (ins.fetch code rfl c.ready rfl) fun _ _ _ pl rs =>
    .loadMem pl rs (.inr rfl) ?_ low .b64 align held k
  rw [WpEnv.scalarAddr_base]
  exact eq

def Temp (c : Context) (v : V) (t : FileRegs) (off : Nat) :=
  (tempPtr t off).toNat = (t.get .rsp).toNat + off ∧ ∃ old, Slot c.fp v (tempPtr t off) old

theorem Temp.ofFrame {bytes : Nat}
    (frame : Scratch c.fp v (t.get .rsp).toNat ((t.get .rsp).toNat + bytes))
    (low : (t.get .rsp).toNat + bytes ≤ 2^47)
    (aligned : (t.get .rsp).toNat % 8 = 0) (bound : off + 8 ≤ bytes)
    (align : off % 8 = 0) : Temp c v t off := by
  have eq : (tempPtr t off).toNat = (t.get .rsp).toNat + off := by
    unfold tempPtr Bits.toNat
    rw [BitVec.ofInt_natCast,BitVec.toNat_add,BitVec.toNat_ofNat]
    unfold Bits.toNat at low
    omega
  obtain ⟨bs,len,rd,wr⟩ := frame.slotBytes (j := (t.get .rsp).toNat+off) 8 (by omega) (by omega)
  refine ⟨eq,bs,?_⟩
  constructor <;> first | exact len | rw [eq]; assumption | rw [eq]; omega

def signedCode (off : Nat) (d m k : UInt64) (r : Bool) (z x : X86Reg) :=
  prepare x ++ saveMask off ++
    (qcode m k ++ remCode (ISel.magnitude .w64 true d) r) ++ loadMask off ++
    signPost (!r && BitVec.msb d.toBitVec) z

theorem signed_block {d m k : UInt64} {r : Bool} {z x : X86Reg}
    (valid : divConstValid d m k true = true)
    (span : Span c (native (signedCode off d m k r z x)) i j)
    (room : Space c v (t.get .rsp).toNat headroom) (temp : Temp c v t off)
    (next : ∀ u : FileRegs, ∀ y flags, RuntimeWP.Code c.view c.base c.fp y →
      Changes ((t.get .rsp).toNat + off) ((t.get .rsp).toNat + off + 8) v y →
      u.get (reg z) = quotient r true (t.get (reg x)) d.toBitVec →
      Framed t u (reg z :: divTemps) → c.wp Q ⟨u,c.pcAt j,flags⟩ y) :
    c.wp Q ⟨t,c.pcAt i,f⟩ v := by
  obtain ⟨addrEq,old,slot⟩ := temp
  unfold signedCode at span
  rw [native_append,native_append,native_append,native_append] at span
  obtain ⟨_,s1,post⟩ := span.cut
  obtain ⟨_,s2,load⟩ := s1.cut
  obtain ⟨_,s3,body⟩ := s2.cut
  obtain ⟨_,pre,save⟩ := s3.cut
  obtain ⟨a,init,num,mask,fa⟩ := Effect.prepare x t
  obtain ⟨b,work,value,fb⟩ := magicBody valid r _ _ num
  obtain ⟨u,finish,result,fu⟩ := Effect.signPost b z r _ _ value
  have pa : tempPtr a off = tempPtr t off := by rw [tempPtr,fa .rsp (by decide)]; rfl
  have pb : tempPtr b off = tempPtr t off := by rw [tempPtr,fb .rsp (by decide)]; exact pa
  let y := storeAt v (tempPtr t off) (a.get .rdx)
  have code : RuntimeWP.Code c.view c.base c.fp y :=
    ⟨room.code.text.store_outside room.apart (.inl (by have := room.below; omega)),room.code.low⟩
  apply init f pre room.code
  intro f' _
  apply saveMask_block save room.code pa slot
  apply work f' body code
  intro f'' _
  apply loadMask_block load code pb slot.low slot.aligned (slot.saved room.apart (a.get .rdx))
  rw [mask]
  apply finish f'' post code
  intro flags _
  refine next u y flags code (.store .refl (Nat.le_of_eq addrEq.symm) (by omega) _)
    result ?_
  intro g ng
  have free : g ∉ divTemps := fun h => ng (List.mem_cons_of_mem _ h)
  exact (fu g ng).trans ((fb g free).trans (fa g free))

end LambekX86Proof.Flat.Alu
