import LambekX86Proof.ValFlatTemplatesMemCall

namespace LambekX86Proof.Flat.Mem
open LambekBackend RegAlloc
open LambekSpec hiding Instr
open _root_.X86 _root_.X86.User _root_.X86.User.Linux RuntimeWP

variable {view : ElfView} {p : MSSAProg} {l : FlatLayout} {f : FlatFunc}
  {base i j n : Nat} {fp : Footprint} {a : IntRegs} {v : V}
  {ω : Type} {W : World interface ω} {e h launch} {goal : TraceSpec interface} {Q : Post}
variable {c : NativeLower.Ctx} {xs : NativeLower.Code} {src : X86Reg}
  {img : ImageOffsets} {root : U64} {fn : MSSAFunc} {pt : Point} {fr : NativeLower.Frame}
  {m : HeapMap} {s : MSSAState} {sp : U64} {top : Nat} {b : IntRegs}

variable {old : List Byte} {x : MVReg} {word : UInt64} {limit : Nat}

section
variable (ready : ReadyHost e h .any launch W)
    (rel : FlatStackRel view base img p fn pt fr root fp m s a v)
    (rip : a.rip = pc view base i) (cross : pt.cross = true)
    (arch : c.arch = .x86_64)
    (lower : NativeLower.runtimeArgs c [.x86Gpr src] = .ok xs)
    (arg : s.word x = some word) (val : a.gpr.get (reg src) = word.toBitVec)
    (slot : Slot fp v sp old) (size : sp.toNat + 8 = (a.gpr.get .rsp).toNat)
include ready rel rip cross arch lower val slot size

include arg in
theorem ioEmit (win : Window view p l f i j (xs ++ [.x (.callExtern 0 "rt_io_emit")]))
    (space : 32 ≤ sp.toNat) (room : Scratch fp v (sp.toNat-32) sp.toNat)
    (below : base + view.baseVaddr + view.textBytes.length ≤ sp.toNat - 32)
    (sep : ∀ l b, Live s.heap l b → ∀ j, HeapMap.holds b (m l) j →
      j < sp.toNat-32 ∨ sp.toNat ≤ j)
    (permit : ∀ tr, soloTraceOk tr = true → goal.allowed (v.trace ++ tr))
    (k : ∀ (t : IntRegs) (y : V), t.rip = pc view base j → t.gpr.get .rsp = sp + 8#64 →
      stepMSSAInstr ⟨p,limit⟩ s.toMSSACore (.ioEmit x) = some (s.toMSSACore,[word]) →
      RegsRel fp y t s.toMSSACore fn fr (a.gpr.get .rsp).toNat pt.through →
      HeapRel fp y s.heap m → TraceRel y (s.ioLog ++ [word]) → Code view base fp y →
      Block h.config fp W goal Q t y) : Block h.config fp W goal Q a v := by
  have bytes := (stubs win).2.2
  have low := At.low (n := 3) (checkScript_cons.mp bytes).1 rel.code
  refine unary ready rel cross arch lower win (n := 447) rfl rip low slot size
    (by omega) fun t entry di => ?_
  have step : stepMSSAInstr ⟨p,limit⟩ s.toMSSACore (.ioEmit x) = some (s.toMSSACore,[word]) := by
    rw [stepMSSAInstr,arg]; rfl
  have bound := rel.room.low
  refine .seq (P := Block h.config fp W goal Q)
    (rt_io_emit ready bytes entry.code entry.rip entry.rsp entry.slot word (di.trans val)
      (by omega) space (room.changeMem _) entry.apart below permit ?_) (fun _ _ h => h)
  intro b y back restored code above under keep frame trace out
  obtain ⟨regs,heap,log⟩ := entry.live.rt_io_emit entry.caller entry.heap sep above under
    keep frame trace out
  exact k b y back restored step regs heap log code

include arg in
theorem freeCell {loc : Nat} {block : AllocBlock} {g : RawHeap} {start len : U64}
    (win : Window view p l f i j (xs ++ [.x (.callExtern 0 "rt_free_cell")]))
    (below : base + view.baseVaddr + view.textBytes.length ≤ sp.toNat)
    (live : Live s.heap loc block) (entry : m loc = some (start,len))
    (index : Indexed s.heap)
    (pointer : s.regs.find? x = some (.ptr loc 0) ∨
      (s.regs.find? x = some (.word word) ∧ resolvePtr s.heap word = some (.ptr loc 0)))
    (free : s.heap.freeBlock loc = some g)
    (text : Outside start len (base + view.baseVaddr) view.textBytes.length)
    (ret : Outside start len sp.toNat 8)
    (sep : ∀ i off : Nat, fr.spills[i]? = some off →
      Outside start len ((a.gpr.get .rsp).toNat+off) 8)
    (filter : (v.kernel.task 0).seccomp = launch.seccomp) (permit : Notices goal 0 .munmap v)
    (k : ∀ (t : IntRegs) (y : V), t.rip = pc view base j → t.gpr.get .rsp = sp + 8#64 →
      stepMSSAInstr ⟨p,limit⟩ s.toMSSACore (.freeCell x) = some ({s.toMSSACore with heap := g},[]) →
      RegsRel fp y t s.toMSSACore fn fr (a.gpr.get .rsp).toNat pt.through →
      HeapRel fp y g (m.put loc none) → TraceRel y s.ioLog → Code view base fp y →
      (Released (storeAt v sp (pc view base j)) y start len (t.gpr.get .rax) ∨
        Refused 0 .munmap (storeAt v sp (pc view base j)) y (t.gpr.get .rax)) →
      Block h.config fp W goal Q t y) : Block h.config fp W goal Q a v := by
  have bytes := (stubs win).2.1
  have low := At.low (n := 2) (checkScript_cons.mp bytes).1 rel.code
  refine unary ready rel cross arch lower win (n := 426) rfl rip low slot size below
    fun t atStub di => ?_
  obtain ⟨q,bp,hdr,lo,_⟩ := (atStub.heap.cell loc block live).header start len entry
  have dynamic := (atStub.heap.cell loc block live).dynamic
  rw [entry] at dynamic
  have stack : block.isStack = false := by
    cases h : block.isStack <;> simp [h] at dynamic ⊢
  have eq : q = word.toBitVec := by
    rcases pointer with raw|⟨_,ptr⟩
    · simp only [MSSACore.word,bind,raw,Option.bind_some,mssaBits,live.1,bp,Nat.add_zero] at arg
      change some (UInt64.ofNat q.toNat) = some word at arg
      rw [← Option.some.inj arg,UInt64.toBitVec_ofNat',BitVec.ofNat_toNat,BitVec.setWidth_eq]
    exact BitVec.eq_of_toNat_eq (bp.symm.trans (resolved index ptr live))
  have source : s.free x = some {s.toMSSACore with heap := g} := by
    rcases pointer with raw|⟨raw,ptr⟩
    · rw [MSSACore.free,raw]; simp only [bind,Option.bind_some,live.1,stack,free]; rfl
    rw [MSSACore.free,raw]; simp only [bind,Option.bind_some,ptr,live.1,stack,free]; rfl
  subst q
  have nonzero : word.toBitVec ≠ 0#64 := by
    intro z; rw [z] at lo; change _ ≤ 0 at lo; omega
  have step : stepMSSAInstr ⟨p,limit⟩ s.toMSSACore (.freeCell x) =
      some ({s.toMSSACore with heap := g},[]) := by rw [stepMSSAInstr,source]; rfl
  refine .seq (P := Block h.config fp W goal Q)
    (rt_free_cell ready bytes atStub.code atStub.rip atStub.rsp atStub.slot (di.trans val)
      atStub.ready filter permit (fun _ => ⟨hdr,text,by rw [toBytes8]; exact ret⟩)
      (fun _ z => False.elim (nonzero z)) ?_) (fun _ _ h => h)
  intro b y result back restored res keep post _ out
  obtain ⟨regs,heap,log⟩ := atStub.live.rt_free_cell atStub.heap free entry sep keep post out
  exact k b y back restored step regs heap log
    ⟨unmapFrame post out atStub.code.text text,atStub.code.low⟩ (by rw [res]; exact out)
end

end LambekX86Proof.Flat.Mem
