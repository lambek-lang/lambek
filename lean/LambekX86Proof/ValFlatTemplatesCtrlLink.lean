import LambekX86Proof.ValFlatTemplatesCtrlRows

namespace LambekX86Proof.Flat
open LambekBackend hiding Flags
open LambekSpec hiding Instr
open _root_.X86 _root_.X86.User _root_.X86.User.Linux RuntimeWP
open Alu

namespace Ctrl
variable {c : Context} {t u : FileRegs} {f : Flags} {v : V} {Q : Post}
  {i j n dest : Nat} {a : IntRegs} {r : X86Reg}

namespace Link
abbrev Acc := Nat × List Byte × List (Nat × Nat)

def step (view : ElfView) (fn : FlatFunc) (site : FlatSite) (s : Acc) :
    Option (ForInStep Acc) := do
  if let .rel _ (.jmpTable ts) := site.op then
    let base := align s.1 4
    let words ← tableBytes view fn base ts
    return .yield (base+words.length,
      words.reverseAux (List.replicate (base-s.1) 0 ++ s.2.1),(site.off,base)::s.2.2)
  return .yield s

def scan (view : ElfView) (fn : FlatFunc) (s : Acc) : Option (ForInStep Acc) := do
  return .yield (← forIn fn.sites s (step view fn))

def Extends (s z : Acc) : Prop := s.2.2 ⊆ z.2.2 ∧ ∃ more, z.2.1.reverse = s.2.1.reverse ++ more

def Has (view : ElfView) (ro : Nat) (fn : FlatFunc) (z : Acc) (site : FlatSite) : Prop :=
  ∀ k ts, site.op = .rel k (.jmpTable ts) → ∃ base bs pre post,
    (site.off,base) ∈ z.2.2 ∧ tableBytes view fn base ts = some bs ∧
    base % 4 = 0 ∧ base = ro + pre.length ∧ z.2.1.reverse = pre ++ bs ++ post

variable {view : ElfView} {fn : FlatFunc} {ro : Nat} {s z y : Acc} {site : FlatSite}

theorem Extends.refl (s) : Extends s s := ⟨List.Subset.refl _,[],(List.append_nil _).symm⟩

theorem Extends.trans (a : Extends s y) (b : Extends y z) : Extends s z := by
  obtain ⟨sub,bs,h⟩ := a
  obtain ⟨more,cs,i⟩ := b
  exact ⟨sub.trans more,bs ++ cs,by rw [i,h,List.append_assoc]⟩

theorem Has.weaken (h : Has view ro fn s site) (e : Extends s z) : Has view ro fn z site := by
  intro k ts eq
  obtain ⟨base,bs,pre,post,m,w,al,addr,cat⟩ := h k ts eq
  obtain ⟨sub,more,tail⟩ := e
  exact ⟨_,_,_,post ++ more,sub m,w,al,addr,by rw [tail,cat,List.append_assoc]⟩

private theorem sites {xs : List FlatSite} (pos : s.1 = ro + s.2.1.length)
    (run : forIn xs s (step view fn) = some z) :
    z.1 = ro + z.2.1.length ∧ Extends s z ∧ ∀ x ∈ xs, Has view ro fn z x := by
  induction xs generalizing s with
  | nil =>
    rw [List.forIn_nil] at run
    cases run
    exact ⟨pos,.refl _,by simp⟩
  | cons x xs ih =>
    rw [List.forIn_cons] at run
    have advance : ∃ y, step view fn x s = some (.yield y) ∧ y.1 = ro + y.2.1.length ∧
        Extends s y ∧ Has view ro fn y x := by
      unfold step
      split
      · rename_i k ts eq
        let base := align s.1 4
        have lo : s.1 ≤ base := by unfold base align NativeLower.alignUp; omega
        have al : base % 4 = 0 := by unfold base align NativeLower.alignUp; omega
        cases data : tableBytes view fn (align s.1 4) ts with
        | none =>
          simp only [step,eq,data,bind,Option.bind_none] at run
          contradiction
        | some bs =>
          let gap := List.replicate (base-s.1) (0 : Byte)
          let pre := s.2.1.reverse ++ gap.reverse
          let y : Acc := (base+bs.length,bs.reverseAux (gap ++ s.2.1),(x.off,base)::s.2.2)
          have cat : y.2.1.reverse = pre ++ bs := by
            simp [y,pre,List.reverseAux_eq]
          have addr : base = ro + pre.length := by simp [pre,gap]; omega
          refine ⟨y,by simp only [data]; rfl,?_,⟨fun _ h => .tail _ h, gap.reverse ++ bs,?_⟩,?_⟩
          · rw [← List.length_reverse,cat,List.length_append,← Nat.add_assoc,← addr]
          · rw [cat,List.append_assoc]
          · intro op targets matchOp
            rw [eq] at matchOp
            cases matchOp
            exact ⟨base,bs,pre,[],.head _,data,al,addr,by rw [cat,List.append_nil]⟩
      · rename_i different
        exact ⟨s,rfl,pos,.refl _,fun k ts eq => (different k ts eq).elim⟩
    obtain ⟨y,hit,py,ext,head⟩ := advance
    simp only [hit,bind,Option.bind_some] at run
    obtain ⟨endPos,rest,hs⟩ := ih py run
    refine ⟨endPos,ext.trans rest,?_⟩
    intro b mem
    rcases List.mem_cons.mp mem with rfl | later
    · exact head.weaken rest
    exact hs b later

private theorem funcs {fs : List FlatFunc} (pos : s.1 = ro + s.2.1.length)
    (run : forIn fs s (scan view) = some z) :
    Extends s z ∧ ∀ f ∈ fs, ∀ x ∈ f.sites, Has view ro f z x := by
  induction fs generalizing s with
  | nil => rw [List.forIn_nil] at run; cases run; exact ⟨.refl _,by simp⟩
  | cons f fs ih =>
    rw [List.forIn_cons] at run
    cases hit : forIn f.sites s (step view f) with
    | none => simp [scan,hit] at run
    | some y =>
      simp only [scan,hit,bind,pure,Option.bind_some] at run
      obtain ⟨py,ext,head⟩ := sites pos hit
      obtain ⟨rest,all⟩ := ih py run
      refine ⟨ext.trans rest,?_⟩
      intro b mem x hx
      rcases List.mem_cons.mp mem with rfl | later
      · exact (head x hx).weaken rest
      exact all b later x hx

theorem linked {m fs heap tables bytes}
    (run : linkData view m fs ro heap = some (tables,bytes))
    (hf : fn ∈ fs) (mem : site ∈ fn.sites) {k ts} (eq : site.op = .rel k (.jmpTable ts)) :
    ∃ base bs pre post, (site.off,base) ∈ tables ∧ tableBytes view fn base ts = some bs ∧
      base % 4 = 0 ∧ base = ro + pre.length ∧ bytes = pre ++ bs ++ post := by
  let limit := (view.roRange.map fun r => r.2.2.length).getD 0
  change (do
    let data ← staticBytes heap ro limit m.statics
    let out ← forIn fs (ro+data.length,data.reverse,[]) (scan view)
    pure (out.2.2,out.2.1.reverse)) = some (tables,bytes) at run
  simp only [bind,pure,Option.bind_eq_some_iff,Option.some.injEq,Prod.mk.injEq] at run
  obtain ⟨data,_,out,scanOk,rfl,rfl⟩ := run
  exact (funcs (ro := ro) (by simp) scanOk).2 fn hf site mem k ts eq

theorem lookup {xs : List (Nat × Nat)} {off base : Nat}
    (nd : (xs.map Prod.fst).Nodup) (mem : (off,base) ∈ xs) :
    xs.lookup off = some base := by
  induction xs with
  | nil => contradiction
  | cons head xs ih =>
    obtain ⟨k,b⟩ := head
    rw [List.lookup_cons]
    rcases List.mem_cons.mp mem with eq | later
    · cases eq; simp
    rw [List.map_cons,List.nodup_cons] at nd
    have ne : off ≠ k := fun eq => nd.1 (List.mem_map.mpr ⟨_,later,eq⟩)
    rw [show (off == k) = false by simp [ne]]; exact ih nd.2 later

theorem mapped {off len ts}
    (nd : (c.layout.tables.map Prod.fst).Nodup)
    (aligned : c.base % 4 = 0)
    (low : c.base+c.layout.roAddr+c.layout.roBytes.length < 2^47)
    (image : PointsTo v.kernel.space c.fp v.mem .read (c.base+c.layout.roAddr) c.layout.roBytes)
    (site : FlatSite.mk off len (.rel (.lea .r11) (.jmpTable ts)) ∈ c.fn.sites) :
    ∃ base bs, c.layout.tables.lookup off = some base ∧ tableBytes c.view c.fn base ts = some bs ∧
      (c.base+base) % 4 = 0 ∧ c.base+base+bs.length < 2^47 ∧
      PointsTo v.kernel.space c.fp v.mem .read (c.base+base) bs := by
  obtain ⟨base,bs,pre,post,m,w,al,addr,cat⟩ :=
    linked (checkFlatX86_data c.valid c.placed).2.1 c.member site rfl
  rw [cat,List.length_append,List.length_append] at low
  refine ⟨_,_,lookup nd m,w,by omega,by omega,?_⟩
  rw [cat,List.append_assoc] at image
  have slice := (image.drop pre.length).take bs.length
  rw [List.drop_left,List.take_left,Nat.add_assoc,← addr] at slice
  exact slice

end Link
end Ctrl
end LambekX86Proof.Flat
