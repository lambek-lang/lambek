import LambekX86Proof.ValFlatTemplatesMemArgs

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

theorem stubs {ys} (win : Window view p l f i j ys) :
    checkScript view 327 allocAligned = true ∧ checkScript view 426 freeCell = true ∧
    checkScript view 447 ioEmit = true := by
  have ok := checkFlatX86_stubs win.ok win.layout
  simp only [checkStubs,Bool.and_eq_true] at ok
  exact ⟨ok.1.1.2,ok.1.2,ok.2⟩

theorem callSite {name : String} (win : Window view p l f i j [.x (.callExtern 0 name)])
    (hit : stub name = some n) (rip : b.rip = pc view base i) :
    ∃ len delta, SiteAt view p base b ⟨i,len,.rel .call (.extern 0 name)⟩
      (.branch (.call .b64 delta)) ∧ i+len = j ∧
      pc view base j + delta = pc view base n := by
  obtain ⟨len,hs,rfl⟩ := win.relative (k := .call) (q := .extern 0 name) rfl
  obtain ⟨inst,eq,_⟩ := checkFlatX86_site win.ok win.layout win.member hs
  have h := eq
  simp only [resolve,address,hit,bind,pure,Option.bind_some,Option.bind_eq_some_iff,
    Option.some.injEq] at h
  obtain ⟨_,_,rfl⟩ := h
  exact ⟨len,_,⟨win.ok,⟨l,f,win.layout,win.member,hs,eq⟩,rip⟩,rfl,relocated ..⟩

/-- State at the first instruction of a runtime stub. -/
structure Entry (view : ElfView) (base : Nat) (p : MSSAProg) (fn : MSSAFunc) (pt : Point)
    (fr : NativeLower.Frame) (s : MSSAState) (fp : Footprint) (m : HeapMap)
    (v : V) (b : IntRegs) (top : Nat) (sp : U64) (j n : Nat) : Prop where
  live : CallLive p fn pt fr s fp v b top
  heap : HeapRel fp v s.heap m
  room : LambekX86Proof.StackRoom fp v s.heap m top
  ready : HeapReady v
  apart : v.kernel.space.Apart
  spare : Spare fp v
  code : Code view base fp v
  slot : ReturnSlot fp v sp (pc view base j)
  rip : b.rip = pc view base n
  rsp : b.gpr.get .rsp = sp
  caller : sp.toNat + 8 = top

theorem call {name : String} {old}
    (ready : ReadyHost e h .any launch W)
    (rel : FlatStackRel view base img p fn pt fr root fp m s a v)
    (cross : pt.cross = true) (keep : PreservesCallee a b)
    (same : b.gpr.get .rsp = a.gpr.get .rsp)
    (win : Window view p l f i j [.x (.callExtern 0 name)])
    (hit : stub name = some n) (rip : b.rip = pc view base i)
    (low : (pc view base n).toNat < 2^47)
    (slot : Slot fp v sp old) (size : sp.toNat + 8 = (a.gpr.get .rsp).toNat)
    (below : base + view.baseVaddr + view.textBytes.length ≤ sp.toNat)
    (k : ∀ t : IntRegs, Entry view base p fn pt fr s fp m (storeAt v sp (pc view base j)) t
      (a.gpr.get .rsp).toNat sp j n → t.gpr.get .rdi = b.gpr.get .rdi →
      t.gpr.get .rsi = b.gpr.get .rsi → Block h.config fp W goal Q t
        (storeAt v sp (pc view base j))) : Block h.config fp W goal Q b v := by
  obtain ⟨len,delta,site,rfl,link⟩ := callSite win hit rip
  have add : b.gpr.get .rsp = sp + 8#64 := by
    rw [same]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add]
    change _ = (sp.toNat + 8)%2^64
    rw [size,Nat.mod_eq_of_lt (a.gpr.get .rsp).isLt]
  refine invoke ready rel.code site link low slot rel.apart add fun saved => k _ ?_ rfl rfl
  have preserved : PreservesCallee a {b.set .rsp sp with rip := pc view base n} :=
    keep.trans (by rintro _ (rfl|rfl|rfl|rfl|rfl|rfl) <;> rfl)
  obtain ⟨live,heap,room⟩ := rel.call (target := pc view base (i+len))
    (checkFlatX86_alloc win.ok) cross preserved size
  exact ⟨live,heap,room,storeHeap rel.ready _ _,rel.apart,rel.spare,
    ⟨rel.code.text.store_outside rel.apart (.inl below),rel.code.low⟩,saved,rfl,rfl,size⟩

theorem unary {name : String} {old} (ready : ReadyHost e h .any launch W)
    (rel : FlatStackRel view base img p fn pt fr root fp m s a v)
    (cross : pt.cross = true) (arch : c.arch = .x86_64)
    (lower : NativeLower.runtimeArgs c [.x86Gpr src] = .ok xs)
    (win : Window view p l f i j (xs ++ [.x (.callExtern 0 name)]))
    (hit : stub name = some n) (rip : a.rip = pc view base i)
    (low : (pc view base n).toNat < 2^47)
    (slot : Slot fp v sp old) (size : sp.toNat + 8 = (a.gpr.get .rsp).toNat)
    (below : base + view.baseVaddr + view.textBytes.length ≤ sp.toNat)
    (k : ∀ t : IntRegs, Entry view base p fn pt fr s fp m (storeAt v sp (pc view base j)) t
      (a.gpr.get .rsp).toNat sp j n → t.gpr.get .rdi = a.gpr.get (reg src) →
      Block h.config fp W goal Q t (storeAt v sp (pc view base j))) :
    Block h.config fp W goal Q a v := by
  obtain ⟨_,args,rt⟩ := win.split
  exact argsOne ready rel.code rip arch lower args fun b next rsp keep di =>
    call ready rel cross keep rsp rt hit next low slot size below fun t entry arg _ =>
      k t entry (arg.trans di)

end LambekX86Proof.Flat.Mem
