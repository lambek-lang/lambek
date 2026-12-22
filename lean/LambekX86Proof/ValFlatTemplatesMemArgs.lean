import LambekX86Proof.ValFlatTemplatesMemReload

namespace LambekX86Proof.Flat.Mem
open LambekBackend RegAlloc
open LambekSpec hiding Instr
open _root_.X86 _root_.X86.User _root_.X86.User.Linux RuntimeWP

variable {view : ElfView} {p : MSSAProg} {l : FlatLayout} {f : FlatFunc}
  {base i j n : Nat} {fp : Footprint} {a : IntRegs} {v : V}
  {ω : Type} {W : World interface ω} {e h launch} {goal : TraceSpec interface} {Q : Post}

variable {c : NativeLower.Ctx} {xs : NativeLower.Code} {src dst : X86Reg}
   {size align : U64}

private theorem keptArgs {b : IntRegs}
    (keep : ∀ r : X86Reg, r ≠ .r11 → r ≠ .rdi → r ≠ .rsi →
      b.gpr.get (reg r) = a.gpr.get (reg r)) :
    b.gpr.get .rsp = a.gpr.get .rsp ∧ PreservesCallee a b := by
  refine ⟨keep .rsp (by decide) (by decide) (by decide),?_⟩
  rintro _ (rfl|rfl|rfl|rfl|rfl|rfl)
  · exact keep .rbx (by decide) (by decide) (by decide)
  · exact keep .rbp (by decide) (by decide) (by decide)
  · exact keep .r12 (by decide) (by decide) (by decide)
  · exact keep .r13 (by decide) (by decide) (by decide)
  · exact keep .r14 (by decide) (by decide) (by decide)
  · exact keep .r15 (by decide) (by decide) (by decide)

private theorem edgeArg {ms : Moves} {b : IntRegs} {r : X86Reg}
    (hit : (NativeReg.x86Gpr src,NativeReg.x86Gpr r,SimdWidth.v128) ∈ ms)
    (fresh : r ≠ .r11)
    (unique : ∀ m ∈ ms, m.2.1 = .x86Gpr r → m.1 = .x86Gpr src)
    (post : ∀ m ∈ edges ms, gprValue b m.2 = gprValue a m.1)
    (keep : ∀ x : X86Reg, x ≠ .r11 → NativeReg.x86Gpr x ∉ (edges ms).map Prod.snd →
        b.gpr.get (reg x) = a.gpr.get (reg x)) :
    b.gpr.get (reg r) = a.gpr.get (reg src) := by
  by_cases eq : src = r
  · subst src
    apply keep r fresh
    intro mem
    obtain ⟨m,hm,rfl'⟩ := List.mem_map.mp mem
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hm
    obtain ⟨em,ok⟩ := List.mem_filter.mp he
    change e.2.1 = .x86Gpr r at rfl'
    exact (bne_iff_ne.mp (Bool.and_eq_true_iff.mp ok).1) ((unique _ em rfl').trans rfl'.symm)
  exact post (.x86Gpr src,.x86Gpr r) (List.mem_map.mpr
    ⟨_,List.mem_filter.mpr ⟨hit,by simp [eq,NativeReg.bank]⟩,rfl⟩)

variable (ready : ReadyHost e h .any launch W) (code : Code view base fp v)
    (rip : a.rip = pc view base i)
include ready code rip

theorem argsTwo (arch : c.arch = .x86_64)
    (lower : NativeLower.runtimeArgs c [.x86Gpr src,.x86Gpr dst] = .ok xs)
    (win : Window view p l f i j xs)
    (k : ∀ b : IntRegs, b.rip = pc view base j → b.gpr.get .rsp = a.gpr.get .rsp →
      PreservesCallee a b → b.gpr.get .rdi = a.gpr.get (reg src) →
      b.gpr.get .rsi = a.gpr.get (reg dst) → Block h.config fp W goal Q b v) :
    Block h.config fp W goal Q a v := by
  rw [NativeLower.runtimeArgs,arch] at lower
  let ms : Moves := [(.x86Gpr src,.x86Gpr .rdi,.v128),(.x86Gpr dst,.x86Gpr .rsi,.v128)]
  change NativeLower.shuffle .x86_64 0 ms = .ok xs at lower
  have scalar : Scalar ms := by
    intro m hit
    simp only [ms,List.mem_cons,List.not_mem_nil,or_false] at hit
    rcases hit with rfl|rfl <;> exact ⟨_,_,_,rfl⟩
  have mem (r) (hit : NativeReg.x86Gpr r ∈ (edges ms).map Prod.snd) : r = .rdi ∨ r = .rsi := by
    obtain ⟨m,hm,eq⟩ := List.mem_map.mp hit
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hm
    have := (List.mem_filter.mp he).1
    simp only [ms,List.mem_cons,List.not_mem_nil,or_false] at this
    rcases this with rfl|rfl <;> cases eq <;> simp
  have nd : ((edges ms).map Prod.snd).Nodup := by
    simp only [edges,ms,List.filter_cons]
    split <;> split <;> simp
  apply shuffle ready code rip scalar nd (fun hit => by have := mem _ hit; simp at this) lower win
  intro b here post keep
  obtain ⟨sp,callee⟩ := keptArgs (a := a) (b := b) fun r ne hd hs =>
    keep r ne fun hit => (mem r hit).elim hd hs
  refine k b here sp callee (edgeArg (r := .rdi) (.head _) (by decide) ?_ post keep)
    (edgeArg (r := .rsi) (.tail _ (.head _)) (by decide) ?_ post keep)
  all_goals
    intro m hit
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hit
    rcases hit with rfl|rfl <;> simp

theorem argsOne (arch : c.arch = .x86_64)
    (lower : NativeLower.runtimeArgs c [.x86Gpr src] = .ok xs)
    (win : Window view p l f i j xs)
    (k : ∀ b : IntRegs, b.rip = pc view base j → b.gpr.get .rsp = a.gpr.get .rsp →
      PreservesCallee a b → b.gpr.get .rdi = a.gpr.get (reg src) →
      Block h.config fp W goal Q b v) : Block h.config fp W goal Q a v := by
  rw [NativeLower.runtimeArgs,arch] at lower
  let ms : Moves := [(.x86Gpr src,.x86Gpr .rdi,.v128)]
  change NativeLower.shuffle .x86_64 0 ms = .ok xs at lower
  have scalar : Scalar ms := by
    intro m hit
    cases List.mem_singleton.mp hit
    exact ⟨_,_,_,rfl⟩
  have mem (r) (hit : NativeReg.x86Gpr r ∈ (edges ms).map Prod.snd) : r = .rdi := by
    obtain ⟨m,hm,eq⟩ := List.mem_map.mp hit
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hm
    cases List.mem_singleton.mp (List.mem_filter.mp he).1
    cases eq; rfl
  have nd : ((edges ms).map Prod.snd).Nodup := by
    simp only [edges,ms,List.filter_cons]
    split <;> simp
  apply shuffle ready code rip scalar nd (fun hit => by cases mem _ hit) lower win
  intro b here post keep
  obtain ⟨sp,callee⟩ := keptArgs (a := a) (b := b) fun r ne hd _ =>
    keep r ne fun hit => hd (mem r hit)
  refine k b here sp callee (edgeArg (r := .rdi) (.head _) (by decide) ?_ post keep)
  intro m hit
  cases List.mem_singleton.mp hit
  simp

end LambekX86Proof.Flat.Mem
