import LambekX86Proof.ValFlatAnchoredImage
import LambekX86Proof.ValFlatTemplatesAluFrame
import LambekX86Proof.EndToEndEntry
import LambekX86Proof.EndToEndTrap

/-! Recover the exact source addresses from the loaded ELF. Startup code
lies outside the function-pointer domain. -/
namespace LambekX86Proof.Flat
open LambekBackend LambekSpec
open _root_.X86 _root_.X86.User _root_.X86.User.Linux

variable {v : ElfView} {l : FlatLayout} {m : MSSAProg} {base : Nat}
  {p : Prog} {plan : CertLivePlan} {ω : Type} {h launch} {s : Closed interface State ω}

private theorem placement {text off fs gs} (placed : Placed v text off fs gs) :
    (gs.map FlatFunc.start).Nodup ∧ ∀ g ∈ gs, off ≤ g.start ∧ v.entryOff + g.start < v.textEnd := by
  suffices (gs.map FlatFunc.start).Nodup ∧ off + v.entryOff ≤ v.textEnd ∧
      ∀ g ∈ gs, off ≤ g.start ∧ v.entryOff + g.start < v.textEnd from ⟨this.1,this.2.2⟩
  induction placed with
  | done last => exact ⟨.nil,by omega,by simp⟩
  | next here _ ih =>
    obtain ⟨eq,lt⟩ := mainBounds here
    obtain ⟨nd,last,all⟩ := ih
    refine ⟨List.nodup_cons.mpr ⟨?_,nd⟩,by omega,?_⟩
    · intro mem
      obtain ⟨g,hg,e⟩ := List.mem_map.mp mem
      have := (all g hg).1
      omega
    intro g mem
    rcases List.mem_cons.mp mem with rfl | later
    · exact ⟨by omega,by omega⟩
    exact ⟨by have := (all g later).1; omega,(all g later).2⟩

private theorem addresses (mach : checkMach p m plan = true)
    (layout : flatLayout v m = some l) (image : InitialLayout v base h launch s) :
    CodeAddrsOk p (codeMap v l m base) := by
  obtain ⟨_,loaded⟩ := image
  obtain ⟨_,checked⟩ := ValMach.checked mach
  obtain ⟨_,_,placed,_⟩ := flatLayout_placed layout
  obtain ⟨distinct,bounds⟩ := placement placed
  have ids : (codeMap v l m base).map Prod.fst = m.funcs.map MSSAFunc.id := by
    simpa [Stitch.textOffsets,codeMap,Function.comp_def] using (Stitch.textIds layout).1
  have keys := ids.symm ▸ (Stitch.textIds layout).2
  refine ⟨keys,?_,?_,?_⟩
  · have nd : ((l.funcs.map FlatFunc.start).take m.funcs.length).Nodup := distinct.take
    rw [← List.map_take] at nd
    have inj : Function.Injective (fun n => base + (origin v + n)) := by
      intro a b e; exact Nat.add_left_cancel (Nat.add_left_cancel e)
    have mapped : (((l.funcs.take m.funcs.length).map FlatFunc.start).map
        (fun n => base + (origin v + n))).Nodup := List.Pairwise.map _ (fun _ _ ne eq => ne (inj eq)) (show List.Pairwise (· ≠ ·) _ from nd)
    simpa [codeMap,Function.comp_def,List.map_take] using mapped
  · intro x mem
    obtain ⟨g,found,rfl⟩ := List.mem_map.mp mem
    have lt := (bounds g (List.mem_of_mem_take found)).2
    have low := loaded.low
    rw [loaded.parsed.size] at low
    rw [checked.width]
    change 0 < base + (v.baseVaddr + v.entryOff + g.start) ∧
      base + (v.baseVaddr + v.entryOff + g.start) < 2 ^ 64
    have := loaded.parsed.offset
    omega
  intro f mem
  have hit : p.lookupFunc? f.id = some f := by
    rw [← Verify.index_functions checked.index]
    exact (Verify.Table.make_get_mem (Verify.index_sound checked.index).funcs _ _).mpr
      (List.mem_map.mpr ⟨_,mem,rfl⟩)
  obtain ⟨g,get,_⟩ := checked.lookup hit
  have present : f.id ∈ (codeMap v l m base).map Prod.fst := by
    rw [ids]
    exact List.mem_map.mpr ⟨g,List.mem_of_find?_eq_some get,eq_of_beq (List.find?_some (p := fun g : MSSAFunc => g.id == f.id) get)⟩
  obtain ⟨⟨id,addr⟩,inside,e⟩ := List.mem_map.mp present
  change id = f.id at e
  subst id
  exact ⟨addr,Ctrl.Link.lookup keys inside⟩

namespace Stitch.Statics

variable {a g u : RawHeap} {pos : Nat} {ss : List StaticDecl} {w : WordWidth}
  {xs : List AllocBlock} {code : List (FuncId × PhysAddr)}

private def Fits (base : Nat) (w : WordWidth) (xs : List AllocBlock) :=
  ∀ b ∈ xs, base + b.baseAddr + b.size < w.maxAddr

/-- Installation only changes bytes, so the final address bounds also hold
at the end of reservation. -/
private theorem beforeInstall (run : RawHeap.install w a ss = some u)
    (fits : Fits base w u.blocks) : Fits base w a.blocks := by
  induction ss generalizing a with
  | nil => cases run; exact fits
  | cons d ss ih =>
    simp only [RawHeap.install,bind,Option.bind_eq_some_iff] at run
    obtain ⟨_,_,b,get,bs,_,rest⟩ := run
    have same {ys : List AllocBlock} {k} (found : RawHeap.findBlock k ys = some b) :
        Fits base w (RawHeap.replace {b with bytes := bs.map some} ys) → Fits base w ys := by
      induction ys with
      | nil => cases found
      | cons c ys step =>
        rw [RawHeap.findBlock] at found
        rw [RawHeap.replace]
        split at found
        · cases found
          simp [Fits]
        · rename_i ne
          rw [ite_eq_right (show c.loc ≠ b.loc by rw [RawHeap.loc_of_find found]; exact ne)]
          simp only [Fits,List.forall_mem_cons] at step ⊢
          exact fun h => ⟨h.1,step found h.2⟩
    exact same get (ih rest)

private def shifted (base : Nat) (code : List (FuncId × PhysAddr)) (a : RawHeap) : RawHeap :=
  {a with blocks := a.blocks.map (shift base), codeAddrs := code}

/-- Each step adds one block. Propagating the bound back through the
remaining reservations supplies exactly the guard for that block. -/
private theorem reserveShift (code : List (FuncId × PhysAddr))
    (aligned : ∀ d ∈ ss, d.align ∣ base)
    (run : RawHeap.reserve w a pos ss = some u) (fits : Fits base w u.blocks) :
    Fits base w a.blocks ∧ RawHeap.reserve w (shifted base code a) (base+pos) ss =
      some (shifted base code u) := by
  induction ss generalizing a pos with
  | nil => cases run; exact ⟨fits,rfl⟩
  | cons d ss ih =>
    simp only [RawHeap.reserve,bind,Option.bind_eq_some_iff] at run ⊢
    obtain ⟨x,check,_,bound,rest⟩ := run
    obtain ⟨bounds,tail⟩ := ih (fun _ mem => aligned _ (.tail _ mem)) rest
    refine ⟨fun _ mem => bounds _ (.tail _ mem),x,check,(),?_⟩
    simp [guard] at check bound
    have bias : (base + pos + (d.align - 1)) / d.align * d.align =
        base + (pos + (d.align - 1)) / d.align * d.align := by
      obtain ⟨q,eq⟩ := aligned d (.head _)
      rw [eq,Nat.add_assoc,Nat.add_comm (d.align*q),Nat.add_mul_div_left _ _ check.1,
        Nat.add_mul,Nat.mul_comm q,Nat.add_comm _ (d.align*q)]
    rw [bias]
    constructor
    · simp [guard]
      exact ⟨Nat.add_pos_right _ bound.1,bounds _ (.head _)⟩
    rw [Nat.add_assoc base _ d.bytes.length]
    exact tail

private theorem installShift (rel : Shift base a g) (plain : ∀ d ∈ ss, d.relocs = [])
    (run : RawHeap.install w a ss = some u) : ∃ t, RawHeap.install w g ss = some t := by
  induction ss generalizing a g with
  | nil => exact ⟨g,rfl⟩
  | cons d ss ih =>
    simp only [RawHeap.install,plain d (.head _),RawHeap.relocate,bind,
      Option.bind_eq_some_iff,Option.some.injEq] at run
    obtain ⟨k,hit,b,get,_,rfl,rest⟩ := run
    simp only [RawHeap.install,plain d (.head _),RawHeap.relocate,bind,rel.locs,hit,
      Option.bind_some,rel.get,get,Option.map_some]
    refine ih ?_ (fun _ mem => plain _ (.tail _ mem)) rest
    refine ⟨rfl,rel.next,?_⟩
    dsimp only
    rw [rel.blocks]
    exact shift_replace (base := base) (b := {b with bytes := d.bytes.map some})

private theorem validShift {n : Nat} (valid : ViewHeap.valid w n xs)
    (aligned : ∀ b ∈ xs, b.align ∣ base) (fits : Fits base w xs) :
    ViewHeap.valid w n (xs.map (shift base)) := by
  induction xs with
  | nil => exact valid
  | cons b xs ih =>
    obtain ⟨loc,len,addr,st,apart,tail⟩ := ViewHeap.valid_cons.mp valid
    apply ViewHeap.valid_cons.mpr
    refine ⟨loc,len,?_,st,?_,ih tail (fun _ mem => aligned _ (.tail _ mem))
      (fun _ mem => fits _ (.tail _ mem))⟩
    · simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at addr ⊢
      refine ⟨⟨⟨addr.1.1.1,Nat.add_pos_right _ addr.1.1.2⟩,?_⟩,fits _ (.head _)⟩
      exact Nat.mod_eq_zero_of_dvd (Nat.dvd_add (aligned b (.head _)) (Nat.dvd_of_mod_eq_zero addr.1.2))
    intro y mem
    obtain ⟨c,hit,rfl⟩ := List.mem_map.mp mem
    have sep := apart c hit
    change (c.loc != b.loc && (!c.alive || !b.alive ||
      base + c.baseAddr + c.size ≤ base + b.baseAddr ||
      base + b.baseAddr + b.size ≤ base + c.baseAddr)) = true
    simp only [Nat.add_assoc,Nat.add_le_add_iff_left]
    exact sep

private theorem staticsShift (rel : Shift base a g) (plain : ∀ d ∈ p.statics, d.relocs = [])
    (ok : a.staticsOk p = true) : g.staticsOk p = true := by
  have installed := ok
  simp only [RawHeap.staticsOk,Bool.and_eq_true,List.all_eq_true] at ok ⊢
  refine ⟨⟨by rw [rel.locs]; exact ok.1.1,?_⟩,?_⟩
  · rw [rel.blocks,rel.locs]
    intro b mem
    obtain ⟨c,hit,rfl⟩ := List.mem_map.mp mem
    exact ok.1.2 c hit
  intro d mem
  obtain ⟨k,b,bs,block⟩ := Verify.Static.block installed mem
  have image := block.image
  rw [plain d mem] at image
  cases image
  simp [rel.locs,block.loc,rel.get,block.get,plain d mem,RawHeap.relocate,shift,
    block.static,block.align,block.size,block.bytes,guard]

private theorem initShift (newCode : List (FuncId × PhysAddr))
    (init : RawHeap.initStaticHeap p code pos = some a)
    (plain : ∀ d ∈ p.statics, d.relocs = []) (aligned : ∀ d ∈ p.statics, d.align ∣ base)
    (blocks : ∀ b ∈ a.blocks, b.align ∣ base ∧ base + b.baseAddr + b.size < p.wordWidth.maxAddr) :
    ∃ t, RawHeap.initStaticHeap p newCode (base+pos) = some t := by
  obtain ⟨⟨tmp,reserve,install⟩,wf,ok⟩ := parts init
  have fits : Fits base p.wordWidth a.blocks := fun b mem => (blocks b mem).2
  have reserved := (reserveShift newCode aligned reserve (beforeInstall install fits)).2
  have rel : Shift base tmp (shifted base newCode tmp) := ⟨rfl,rfl,rfl⟩
  obtain ⟨t,installed⟩ := installShift rel plain install
  have final := rel.install plain install installed
  have valid : t.wellFormed p.wordWidth = true := by
    change ViewHeap.valid p.wordWidth t.nextLoc t.blocks
    rw [final.next,final.blocks]
    exact validShift wf (fun b mem => (blocks b mem).1) fits
  refine ⟨t,?_⟩
  change RawHeap.reserve p.wordWidth {codeAddrs := newCode} (base+pos) p.statics = _ at reserved
  simp only [RawHeap.initStaticHeap,reserved,bind,Option.bind_some,installed,
    ite_eq_left (And.intro valid (staticsShift final plain ok))]

/-- Every allocated block is represented by bytes in the ELF read-only
segment, whose end precedes the loaded BSS. -/
private theorem blockBounds {x} (flat : checkFlatX86 v m = true)
    (layout : flatLayout v m = some l) (loaded : InitialImage v base h launch s x)
    (b : AllocBlock) (mem : b ∈ l.heap.blocks) :
    b.align ∣ base ∧ base + b.baseAddr + b.size < WordWidth.w64.maxAddr := by
  obtain ⟨init,link,ro⟩ := checkFlatX86_data flat layout
  have dir := directory init
  obtain ⟨_,wf,ok⟩ := parts init
  obtain ⟨_,_,_,id,hit⟩ := dir.2.2 b mem
  obtain ⟨d,hd,rfl⟩ := List.mem_map.mp (List.mem_reverse.mp (dir.2.1 _ _ hit))
  have get := BlockIndex.indexedOf (h := l.heap) (shape wf).1 b mem
  obtain ⟨_,_,_,block⟩ := Verify.Static.block ok hd
  cases Option.some.inj (block.loc.symm.trans hit)
  cases Option.some.inj (block.get.symm.trans get)
  refine ⟨block.align.symm ▸ staticBias layout loaded hd,?_⟩
  have size : ∀ i c, l.heap.getBlock i = some c → c.bytes.length = c.size :=
    fun _ _ found => ((shape wf).2.1 _ (BlockIndex.member found)).2
  obtain ⟨_,_,pre,bs,post,find,read,addr,rel,eq⟩ := data link size d hd
  cases Option.some.inj (find.symm.trans hit)
  cases Option.some.inj (read.symm.trans get)
  have len := rel.length.trans (size _ _ get)
  have nz : 0 < b.size := block.size.symm ▸ List.length_pos_iff.mpr ((linkFacts layout).1 d hd)
  have total := congrArg List.length eq
  simp only [List.length_append] at total
  have nonempty : l.roBytes ≠ [] := List.length_pos_iff.mp (by omega)
  have range : v.roRange = some (l.roOff,l.roAddr,l.roBytes) := by
    rw [ro]; simp [FlatLayout.roRange,nonempty]
  obtain ⟨_,_,_,_,_,_,bound⟩ := loaded.parsed.data _ _ _ range
  have := loaded.bssLow
  change base + b.baseAddr + b.size < 2 ^ 64
  rw [addr]
  omega

end Stitch.Statics

private theorem heap (mach : checkMach p m plan = true)
    (flat : checkFlatX86 v m = true) (layout : flatLayout v m = some l)
    (image : InitialLayout v base h launch s) :
    0 < base + l.roAddr ∧
    ∃ raw, RawHeap.initStaticHeap p (codeMap v l m base) (base + l.roAddr) = some raw := by
  obtain ⟨_,loaded⟩ := image
  obtain ⟨_,checked⟩ := ValMach.checked mach
  obtain ⟨_,_,_,_,link⟩ := flatLayout_lower layout
  have static := (checkFlatX86_data flat layout).1
  simp only [Flat.link,Option.ite_none_right_eq_some,Bool.and_eq_true,beq_iff_eq,
    Option.bind_eq_some_iff,Option.map_eq_some_iff] at link
  obtain ⟨_,_,_,_,_,_,_,eq⟩ := link
  constructor
  · rw [← eq]
    let a := m.statics.foldl (fun a s => max a s.align) 4096
    have le (ss : List StaticDecl) (n : Nat) :
        n ≤ ss.foldl (fun a s => max a s.align) n := by
      induction ss generalizing n with
      | nil => exact Nat.le_refl _
      | cons s ss ih => exact Nat.le_trans (Nat.le_max_left ..) (ih _)
    have bound : 4096 ≤ a := le _ _
    have one := Alu.align_ge v.textEnd 4096 (by decide)
    have two := Alu.align_ge (v.baseVaddr + align v.textEnd 4096) a (by omega)
    have := loaded.parsed.inside
    change 0 < base + NativeLower.alignUp (v.baseVaddr + align v.textEnd 4096) a
    unfold align at *
    omega
  have init : RawHeap.initStaticHeap p (codeMap v l m 0) l.roAddr = some l.heap := by
    unfold staticHeap RawHeap.initStaticHeap RawHeap.staticsOk at static
    unfold RawHeap.initStaticHeap RawHeap.staticsOk codeMap
    simp only [Nat.zero_add,checked.width,← checked.statics]
    exact static
  cases dyn : v.isDyn with
  | false =>
    rw [loaded.fixed dyn,Nat.zero_add]
    exact ⟨_,init⟩
  | true =>
    apply Stitch.Statics.initShift _ init
    · rw [← checked.statics]
      exact (Stitch.Statics.linkFacts layout).2 dyn
    · rw [← checked.statics]
      exact fun _ mem => staticBias layout loaded mem
    · rw [checked.width]
      exact Stitch.Statics.blockBounds flat layout loaded

theorem RawInput.of_checks (ver : verifyProg p = .ok ()) (solo : Solo.Program p)
    (closed : p.hasExtern = false) (entry : entryOK p = true) (mach : checkMach p m plan = true)
    (flat : checkFlatX86 v m = true) (layout : flatLayout v m = some l)
    (image : InitialLayout v base h launch s) : RawInput p v l m base := by
  obtain ⟨types,built⟩ := (collectRawProgTypes_iff p).mp (verifyProg_collectProgTypes ver)
  obtain ⟨f,main,ports⟩ := Entry.ports entry
  obtain ⟨pos,_,stat⟩ := heap mach flat layout image
  obtain ⟨r,init⟩ := Entry.initRaw pos main ports stat
  obtain ⟨_,conc,_,eq⟩ := Entry.liftRaw solo init
  refine ⟨solo,closed,Flat.addresses mach layout image,types,f,r,built,main,init,?_⟩
  rw [← Entry.heapEq eq]
  exact ports.init conc

end LambekX86Proof.Flat
