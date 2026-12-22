import LambekX86Proof.ValFlatTemplatesMemFree
import LambekX86Proof.ValFlatTemplatesMemStub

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

variable {tmp : U64} {size al : UInt64} {x z min d limit : Nat} {old pad : List Byte}
  {r u dst : X86Reg}

theorem allocCode (arch : c.arch = .x86_64) (upper : NativeLower.upper c = [])
    (rx : c.reg x = .ok (.x86Gpr r)) (rz : c.reg z = .ok (.x86Gpr u))
    (rd : c.reg d true = .ok (.x86Gpr dst))
    (lower : NativeLower.alloc c x z min d = .ok xs) :
    ∃ pre post, NativeLower.runtimeArgs c [.x86Gpr r,.x86Gpr u] = .ok pre ∧
      NativeLower.mov (.x86Gpr dst) (.x86Gpr .rax) = .ok post ∧
      xs = pre ++ minimum min ++ [.x (.callExtern 0 "rt_alloc_aligned")] ++ post := by
  rw [NativeLower.alloc,rx,bindPure,rz,bindPure] at lower
  obtain ⟨pre,args,more⟩ := bindOk lower
  obtain ⟨post,out,eq⟩ := bindOk more
  rw [NativeLower.runtimeOut,arch] at out
  change (c.reg d true >>= fun q => NativeLower.mov q (.x86Gpr .rax)) = .ok post at out
  rw [rd,bindPure] at out
  refine ⟨pre,post,args,out,?_⟩
  rw [NativeLower.runtime,upper,arch] at eq
  cases eq
  rfl

theorem allocCell (ready : ReadyHost e h .any launch W)
    (rel : FlatStackRel view base img p fn pt fr root fp m s a v)
    (rip : a.rip = pc view base i) (cross : pt.cross = true)
    (arch : c.arch = .x86_64) (upper : NativeLower.upper c = [])
    (rx : c.reg x = .ok (.x86Gpr r)) (rz : c.reg z = .ok (.x86Gpr u))
    (rd : c.reg d true = .ok (.x86Gpr dst))
    (lower : NativeLower.alloc c x z min d = .ok xs)
    (win : Window view p l f i j xs)
    (readN : s.word x = some size) (readA : s.word z = some al)
    (valN : a.gpr.get (reg r) = size.toBitVec) (valA : a.gpr.get (reg u) = al.toBitVec)
    (idx : Indexed s.heap) (fresh : s.heap.getBlock s.heap.nextLoc = none)
    (empty : ∀ i block, Live s.heap i block → block.size = 0 →
      v.kernel.pages.get (block.baseAddr / pageBytes) ≠ none)
    (slot : Slot fp v sp old) (topEq : sp.toNat + 8 = (a.gpr.get .rsp).toNat)
    (scratch : Slot fp v tmp pad) (room : tmp.toNat+8 = sp.toNat)
    (below : base + view.baseVaddr + view.textBytes.length ≤ tmp.toNat)
    (filter : (v.kernel.task 0).seccomp = launch.seccomp) (permit : Notices goal 0 .mmap v)
    (k : ∀ ret, AllocPost view base ret p limit x z min d fn pt fr s fp m
      (a.gpr.get .rsp).toNat size.toBitVec sp fun t y => Block h.config fp W goal Q
        {t.set (reg dst) (t.gpr.get .rax) with rip := pc view base j} y) :
    Block h.config fp W goal Q a v := by
  obtain ⟨pre,post,args,out,rfl⟩ := allocCode arch upper rx rz rd lower
  have bytes := (stubs win).1
  have low := At.low (n := 2) (checkScript_cons.mp bytes).1 rel.code
  obtain ⟨ret,body,last⟩ := win.split
  obtain ⟨_,init,rt⟩ := body.split
  obtain ⟨_,copies,test⟩ := init.split
  refine argsTwo ready rel.code rip arch args copies fun b next rsp keep di si =>
    minA ready rel.code next test fun t here sp' more di' si' =>
      call ready rel cross (keep.trans more) (sp'.trans rsp) rt (n := 327) rfl here low
        slot topEq (by omega) fun q entry hd hs => ?_
  have tmpSlot : Slot fp (storeAt v sp (pc view base ret)) tmp pad :=
    {scratch with
      read := scratch.read.store_outside rel.apart (.inl (by rw [scratch.size,room]; exact Nat.le_refl _))
      write := scratch.write.store_outside rel.apart (.inl (by rw [scratch.size,room]; exact Nat.le_refl _))}
  rw [si,valA] at si'
  refine allocStub ready entry bytes (hd.trans (di'.trans (di.trans valN))) (hs.trans si')
    readN readA idx fresh empty tmpSlot room below filter permit (limit := limit) (d := d) ?_
  intro t y choice core m' back restored code result step regs heap trace
  exact mov ready code back out last
    (k ret t y choice core m' back restored code result step regs heap trace)

end LambekX86Proof.Flat.Mem
