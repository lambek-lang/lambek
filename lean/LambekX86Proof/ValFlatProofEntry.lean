import LambekX86Proof.ValFlat

namespace LambekX86Proof.Flat
open LambekBackend

variable {v : ElfView} {m : MSSAProg} {l : FlatLayout} {p : NativePhysProg}
  {f : MSSAFunc} {entry : FlatFunc}

theorem Placed.lookup {text off fs gs} (placed : Placed v text off fs gs)
    (member : entry ∈ gs) :
    entry.native ∈ fs ∧ layoutFunc text entry.start entry.native = some entry := by
  induction placed with
  | done => contradiction
  | next here _ ih =>
    rcases List.mem_cons.mp member with rfl | later
    · have h := here
      unfold layoutFunc at h
      simp only [bind,pure,Option.bind_eq_some_iff,Option.some.injEq] at h
      obtain ⟨_,_,⟨_,_,_⟩,_,_,_,rfl⟩ := h
      exact ⟨.head _,here⟩
    obtain ⟨mem,laid⟩ := ih later
    exact ⟨.tail _ mem,laid⟩

private theorem fresh (fs : List NativeFunc) (n : Nat) :
    let k := fs.foldl (fun j g => max j (g.id + 1)) n
    n ≤ k ∧ ∀ g ∈ fs, g.id < k := by
  induction fs generalizing n with
  | nil => exact ⟨Nat.le_refl _,by simp⟩
  | cons g gs ih =>
    obtain ⟨le,lt⟩ := ih (max n (g.id+1))
    simp only [List.foldl_cons]
    refine ⟨Nat.le_trans (Nat.le_max_left ..) le,fun x mem => ?_⟩
    rcases List.mem_cons.mp mem with rfl | later
    · exact Nat.le_trans (Nat.le_max_right ..) le
    exact lt x later

private theorem bindOK {α β} {x : Except String α} {k : α → Except String β} {b : β}
    (ok : (x >>= k) = .ok b) : ∃ a, x = .ok a ∧ k a = .ok b := by
  cases x with
  | error => contradiction
  | ok a => exact ⟨a,rfl,ok⟩

theorem lowerEntry (lower : lowerProg m = .ok p)
    (found : m.funcs.find? (·.id == m.main) = some f)
    (member : entry.native ∈ p.funcs) (target : entry.native.id = p.startup.getD m.main) :
    (f.abi.sretBytes = 0 ∧ p.startup = none ∧ entry.native.id = m.main) ∨
    (0 < f.abi.sretBytes ∧ p.startup = some entry.native.id ∧
      NativeLower.startup m.arch f entry.native.id = .ok entry.native) := by
  unfold lowerProg at lower
  obtain ⟨fs,_,more⟩ := bindOK lower
  obtain ⟨ws,_,finish⟩ := bindOK more
  simp only [found] at finish
  split at finish
  · obtain ⟨start,ok,last⟩ := bindOK finish
    cases Except.ok.inj last
    change entry.native.id = (fs ++ ws).foldl (fun j g => max j (g.id + 1)) 0 at target
    rcases List.mem_append.mp member with prev | wrapper
    · exact False.elim ((Nat.ne_of_lt ((fresh (fs ++ ws) 0).2 _ prev)) target)
    have same := List.mem_singleton.mp wrapper
    exact .inr ⟨by assumption,congrArg some target.symm,by rw [target,same]; exact ok⟩
  · cases Except.ok.inj finish
    exact .inl ⟨by omega,rfl,target⟩

open NativeLower in
theorem startupBody (ok : startup .x86_64 f entry.native.id = .ok entry.native)
    (valid : frameOK entry.native = true) :
    ∃ g : Frame, g.link = true ∧ entry.native.frame = g.spec ∧
      entry.native.blocks = [⟨0,prologue .x86_64 g ++ [.x (.leaDisp .r10 .rsp g.result)] ++
        intel [.callDirect f.id,.loadMem .u64 .rax .rsp g.result] ++
        intel [.movReg .rsp .rbp,.popReg .rbp] ++ [.x .ret]⟩] := by
  unfold startup at ok
  obtain ⟨g,_,more⟩ := bindOK ok
  obtain ⟨init,addr,last⟩ := bindOK more
  have initEq : init = [.x (.leaDisp .r10 .rsp g.result)] := (Except.ok.inj addr).symm
  subst init
  have same := (Except.ok.inj last).symm
  have link : g.link = true := by
    cases h : g.link with
    | true => rfl
    | false =>
      rw [same] at valid
      simp [frameOK,linked,prologue,epilogue,h,intel,calls] at valid
  refine ⟨g,link,congrArg NativeFunc.frame same,?_⟩
  rw [same]
  simp only [epilogue,link,Bool.not_true,Bool.false_eq_true,↓reduceIte]
  rfl

/-- Identify the actual script reached by the startup call. In particular
the extra caller is fresh and cannot alias a user function. -/
theorem entryScript (ok : checkFlatX86 v m = true) (eq : flatLayout v m = some l) :
    ∃ f entry, m.funcs.find? (·.id == m.main) = some f ∧ f.cc ≠ .bare ∧ f.params = [] ∧
      entry ∈ l.funcs ∧ entry.start = l.mainOff ∧
      layoutFunc (v.textBytes.drop v.entryOff).toArray l.mainOff entry.native = some entry ∧
      (∃ xs, script v l entry entry.sites = some xs ∧
        RuntimeWP.checkScript v l.mainOff xs = true) ∧
      ((entry.native.id = m.main ∧ f.abi.sretBytes = 0 ∧ f.abi.returnABI = .direct ∧
          ∃ c rest, f.abi.rets = .reg (.x86Gpr .rax) c :: rest) ∨
       (NativeLower.startup .x86_64 f entry.native.id = .ok entry.native ∧
          8 ≤ f.abi.sretBytes ∧ f.abi.returnABI = .sret (.x86Gpr .r10) ∧
          ∃ rest, f.abi.rets = .mem 0 .gpr :: rest)) := by
  obtain ⟨f,found,cc,args,abi⟩ := checkFlatX86_entry ok
  obtain ⟨p,lower,placed,entry,mem,id,addr⟩ := flatLayout_placed eq
  obtain ⟨member,layout⟩ := placed.lookup mem
  refine ⟨f,entry,found,cc,args,mem,addr.symm,addr.symm ▸ layout,?_,?_⟩
  · rw [addr]
    exact checkFlatX86_script ok eq mem
  rcases lowerEntry lower found member id with ⟨zero,_,same⟩ | ⟨pos,_,wrapper⟩
  · exact .inl ⟨same,abi.resolve_right (fun h => by have := h.1; omega)⟩
  · rw [(checkFlatX86_iff.mp ok).1] at wrapper
    exact .inr ⟨wrapper,abi.resolve_left (fun h => by have := h.1; omega)⟩

open _root_.X86 _root_.X86.User _root_.X86.User.Linux

theorem staticBias {ω : Type} {h launch x base s} {d : LambekSpec.StaticDecl}
    (eq : flatLayout v m = some l) (image : InitialImage v base h launch (ω := ω) s x)
    (mem : d ∈ m.statics) : d.align ∣ base := by
  obtain ⟨_,_,_,_,linked⟩ := flatLayout_lower eq
  simp only [link,Option.ite_none_right_eq_some,Bool.and_eq_true] at linked
  have check := linked.1.2
  cases dyn : v.isDyn with
  | false => rw [image.fixed dyn]; exact Nat.dvd_zero _
  | true =>
    simp only [biasOK,dyn,Bool.not_true,Bool.false_or,Bool.or_eq_true,List.all_eq_true,
      Option.any_eq_true,Bool.and_eq_true,beq_iff_eq] at check
    rcases check with pages | ⟨elf,parse,align⟩
    · exact Nat.dvd_trans (Nat.dvd_of_mod_eq_zero (pages _ mem))
        (Nat.dvd_of_mod_eq_zero image.aligned)
    cases Option.some.inj (parse.symm.trans image.valid.parsed.2)
    obtain ⟨large,offset⟩ := align d mem
    have place := image.valid.aligned (by simp [image.parsed.kind,dyn])
    rw [Image.place,Image.start,image.valid.parsed.1,Nat.add_assoc] at place
    rw [image.bias]
    exact (Nat.dvd_add_iff_left (Nat.dvd_of_mod_eq_zero offset)).mpr
      (Nat.dvd_trans (Nat.dvd_of_mod_eq_zero large) (Nat.dvd_of_mod_eq_zero place))

end LambekX86Proof.Flat
