import LambekX86Proof.ValFlatAnchoredRbp
import LambekX86Proof.ValFlatAnchoredRestore

namespace LambekX86Proof.Flat.Stitch
open LambekBackend RegAlloc LambekSpec
open _root_.X86 _root_.X86.User _root_.X86.User.Linux RuntimeWP Ctrl

variable {view : ElfView} {l : FlatLayout} {m : MSSAProg} {r : Run view l m} {pt : Point}
  {h g : RawHeap} {map updated : HeapMap} {fp : Footprint} {v y : V}
  {ss : MSSASlots} {limit sp top low high i n k cost off addr al : Nat} {b : AllocBlock}
  {s t : MSSAState} {op : MSSAInstr} {e : MSSAExpr} {core dst : MSSACore}
  {fn : MSSAFunc} {fr : NativeLower.Frame} {machine' : MSSAMachine} {log : List UInt64}
variable {cursor first ret next : Nat} {p target : U64}
variable {f : FlatFunc} {mem : f ∈ l.funcs} {a d : IntRegs} {bp : U64}
variable {caller entry : IntRegs} {returnAddr : U64}
variable {rs : List NativeReg} {original : IntRegs} {j : Nat} {xs : NativeLower.Code}
  {Q : Post}

structure Left (caller a d : IntRegs) : Prop where
  rsp : d.gpr.get .rsp = caller.gpr.get .rsp
  callee : PreservesCallee caller d
  args : ∀ g, g ≠ .rsp → ¬CalleeSaved g → d.gpr.get g = a.gpr.get g

theorem Restored.callee (restore : Restored a d entry rs.reverse)
    (saved : SavedRel fp v fr sp entry original rs)
    (unchanged : PreservesCallee original a) : PreservesCallee entry d := by
  intro g cs
  have one (u : X86Reg) (eq : g = reg u) : d.gpr.get g = entry.gpr.get g := by
    subst g
    simp only [restore.2,List.mem_reverse]
    split
    · rfl
    rename_i no
    have old := saved u cs
    rw [ite_eq_right no] at old
    exact (unchanged _ cs).trans old
  rcases cs with h|h|h|h|h|h
  · exact one .rbx h
  · exact one .rbp h
  · exact one .r12 h
  · exact one .r13 h
  · exact one .r14 h
  exact one .r15 h

def popped (fr : NativeLower.Frame) (caller entry d : IntRegs) :=
  if fr.link then
    ((d.set .rsp (entry.gpr.get .rbp)).set .rsp (entry.gpr.get .rbp+8#64)).set
      .rbp (caller.gpr.get .rbp)
  else d

theorem Activation.left (h : Activation fp top fr sp caller entry v)
    (rsp : (d.gpr.get .rsp).toNat = sp)
    (cs : PreservesCallee entry d)
    (free : ∀ g, ¬CalleeSaved g → d.gpr.get g = a.gpr.get g) :
    Left caller a (popped fr caller entry d) := by
  have before (g) (no : g ≠ .rbp) : entry.gpr.get g = caller.gpr.get g := by
    rw [h.same]
    exact (Table.get_set' ..).trans (ite_eq_right no)
  have diff (g) (save : CalleeSaved g) : g ≠ .rsp := by
    intro eq
    subst g
    simp [CalleeSaved] at save
  unfold popped
  split
  · rename_i on
    have eq := (h.linked on).1
    refine ⟨?_,?_,?_⟩
    · change entry.gpr.get .rbp + 8#64 = caller.gpr.get .rsp
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add,Nat.mod_eq_of_lt]
      · exact eq
      change (entry.gpr.get .rbp).toNat + 8 < 2^64
      rw [eq]; exact (caller.gpr.get .rsp).isLt
    · intro g save
      by_cases same : g = .rbp
      · subst g; rfl
      simp only [IntRegs.set,Table.get_set',ite_eq_right same,ite_eq_right (diff _ save)]
      exact (cs _ save).trans (before _ same)
    intro g ne no
    have miss : g ≠ .rbp := fun eq => no (.inr (.inl eq))
    simp only [IntRegs.set,Table.get_set',ite_eq_right miss,ite_eq_right ne]
    exact free g no
  rename_i off
  obtain ⟨stack,base⟩ := h.leaf (Bool.eq_false_iff.mpr off)
  refine ⟨BitVec.eq_of_toNat_eq (rsp.trans stack),?_,fun g _ => free g⟩
  intro g save
  apply (cs g save).trans
  by_cases same : g = .rbp
  · rw [same,base]
  exact before _ same

theorem Activation.leave (h : Activation r.fp r.x.rsp fr sp caller entry v)
    (code : Code view r.base r.fp v) (lowAddr : r.x.rsp ≤ 2^47)
    (member : fn ∈ m.funcs) (site : pt ∈ liveness m.arch fn) (last : pt.terminal = true)
    (bounds : SavedLayout.Bounds fn fr low high)
    (saved : SavedRel r.fp v fr sp entry original (SW.savedAt fn.shrinkWrap pt))
    (unchanged : PreservesCallee original a)
    (stack : (a.gpr.get .rsp).toNat = sp)
    (plan : sequence fr false (SW.restoredAt fn.shrinkWrap pt) = .ok xs)
    (span : AtCode (r.context f mem) i j (xs ++ NativeLower.epilogue .x86_64 fr))
    (ip : a.rip = pc view r.base i)
    (k : ∀ d, d.rip = pc view r.base j → Left caller a d → r.block Q d v) :
    r.block Q a v := by
  obtain ⟨_,before,after⟩ := cut span
  have bound := h.bound
  have endp := h.geom.hi
  obtain ⟨cal,eq⟩ := Shrink.restore (checkFlatX86_sw r.valid)
    (checkFlatX86_iff.mp r.valid).1 member site last
  have start := saved
  rw [← stack] at start
  refine (LinuxBlock.ofBlock (restoreList (top := a.gpr.get .rsp) code
    (by rw [stack]; exact h.geom.aligned) (by omega) bounds cal
    (by rw [eq]; exact fun _ h => List.mem_reverse.mp h) start plan before ip rfl
    (Q := r.block Q) ?_)).seq fun _ _ h => h
  intro d rip rsp kept
  rw [eq] at kept
  have cs := kept.callee saved unchanged
  have done := h.left (by rw [rsp]; exact stack) cs kept.1
  refine epilogue_block (bp := entry.gpr.get .rbp) (saved := caller.gpr.get .rbp)
    after code rip ?_ (.done (k _ rfl ⟨done.rsp,done.callee,done.args⟩))
  intro on
  obtain ⟨addr,_,held⟩ := h.linked on
  have := h.aligned
  exact ⟨cs _ (.inr (.inl rfl)),by omega,by omega,held⟩

end LambekX86Proof.Flat.Stitch
