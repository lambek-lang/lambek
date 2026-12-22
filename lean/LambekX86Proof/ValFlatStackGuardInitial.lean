import LambekX86Proof.ValFlatStackGuard

/-! Initial run endpoints come from the loader's BSS and vDSO ranges. -/
namespace LambekX86Proof.Flat.Stitch.StackGuard
open X86 X86.User X86.User.Linux RuntimeWP StackFault

variable {ω : Type} {W : World interface ω} {e h A launch view base}
  {s : Closed interface State ω} {x : ProcessImage} {q : Nat} {m : UserPage}

private theorem segment (i : InitialImage view base h launch s x)
    (hit : x.imagePages.get q = true) (found : x.pages.get q = some m) :
    m.readable = true ∧ (x.pages.get (q+1) = none → ∃ p ∈ x.bss, p.stop - 1 = q) := by
  simp [ProcessImage.imagePages,i.noInterp,Image.contains] at hit
  obtain ⟨le,g,member,covered⟩ := hit
  have info : g.readable = true ∧ g.fileSize ≤ g.memSize := by
    rw [i.parsed.loads,ElfView.segments] at member
    simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false,Option.mem_toList,
      Option.map_eq_some_iff] at member
    rcases member with (rfl | ⟨⟨_,_,_⟩,_,rfl⟩) | rfl <;> exact ⟨rfl,by first | exact Nat.le_refl _ | exact Nat.zero_le _⟩
  have atPage (j : Nat) (lo : x.program.base ≤ j * pageBytes)
      (inside : g.contains (j * pageBytes - x.program.base)) :
      ∃ frame, x.pages.get j = some ⟨frame,g.readable,g.writable,g.executable,.normal⟩ := by
    obtain ⟨f,eq,_⟩ := i.valid.segments _ _ member inside
    rw [Nat.add_sub_of_le lo,Nat.mul_div_cancel _ (by decide : 0 < pageBytes)] at eq
    exact ⟨f,eq⟩
  obtain ⟨_,eq⟩ := atPage q le covered
  rw [found] at eq
  cases eq
  refine ⟨info.1,fun absent => ?_⟩
  let p := PageRange.between (x.program.base +
    if g.fileSize == 0 then g.pageStart else g.addr + g.fileSize) (x.program.base + g.pageEnd)
  refine ⟨p,List.mem_flatMap.mpr ⟨x.program,.head _,List.mem_map.mpr ⟨g,member,rfl⟩⟩,?_⟩
  have stop : ¬g.contains ((q+1)*pageBytes - x.program.base) = true := by
    intro next
    obtain ⟨_,eq'⟩ := atPage (q+1)
      (Nat.le_trans le (Nat.mul_le_mul_right _ (Nat.le_succ q))) next
    rw [absent] at eq'
    contradiction
  have align := i.valid.placed.1
  simp only [Elf.Segment.contains,Bool.and_eq_true,leb_iff,ltb_iff] at covered stop
  have size := info.2
  simp only [p,PageRange.between,PageRange.stop,PageRange.span,pagesFor,Elf.Segment.pageEnd,
    Elf.Segment.pageStart,pageBytes] at *
  split <;> omega

private theorem vdsoRead (ready : ReadyHost e h A launch W)
    (i : InitialImage view base h launch s x) (inside : x.vdso.contains q)
    (found : x.pages.get q = some m) : m.readable = true ∨ q+1 ∈ x.vdso.toList := by
  have ok := i.valid.vdso
  have file : h.boot.vdsoFile.all Vdso.valid := ready.host.vdso
  simp only [PageRange.contains,Bool.and_eq_true,leb_iff,ltb_iff] at inside
  cases eq : h.boot.vdsoFile with
  | none =>
    rw [eq] at ok
    rw [ok.2.1] at inside
    simp [nowhere,PageRange.stop] at inside
  | some lib =>
    rw [eq] at ok file
    obtain ⟨page,l⟩ := ok
    have size : 4096 ≤ lib.image.size := leb_iff.mp (Bool.and_eq_true_iff.mp (show lib.valid = true from file)).1
    have hi := l.pages.2
    by_cases small : q < page
    · right
      rw [SoloMM.mem]
      unfold pagesFor pageBytes at hi
      omega
    let j := (q-page)*4096
    unfold pagesFor pageBytes at hi
    obtain ⟨_,mapped⟩ := (l.image j (by unfold j; omega)).1
    rw [show (page*pageBytes+j)/pageBytes = q by unfold pageBytes j; omega,found] at mapped
    cases mapped
    exact .inl rfl

theorem initial (i : InitialImage view base h launch s x) (ready : ReadyHost e h A launch W) :
    StackGuard s.machine.view := by
  have stack := ofReserve (Reserve.initial i)
  have heap := (initialHeap i).vdso
  rw [i.machine] at stack heap ⊢
  let k := x.state h.boot launch
  have fork : ∀ j, k.forkAdvice.get j = ⟨false,false⟩ := fun _ => rfl
  refine ⟨?_,rfl,rfl,fork,stack,?_,?_,?_⟩
  · have := i.valid.settings
    simp only [Settings.valid,Bool.and_eq_true,ltb_iff] at this
    exact this.1.1.1.2
  · intro j low last
    obtain ⟨absent,hit⟩ := (ends fork j).mp last
    change j < x.stackLow at low
    change x.pages.get (j+1) = none at absent
    change j ∈ (x.vdso :: x.bss).map (·.stop - 1)
    rcases i.valid.only _ hit with img | vdso | above
    · obtain ⟨_,found⟩ := Option.isSome_iff_exists.mp hit
      obtain ⟨p,member,eq⟩ := (segment i img found).2 absent
      exact List.mem_map.mpr ⟨p,.tail _ member,eq⟩
    · simp only [PageRange.contains,Bool.and_eq_true,leb_iff,ltb_iff] at vdso
      have outside : j+1 ∉ x.vdso.toList :=
        fun hj => Option.isSome_iff_ne_none.mp (heap _ hj) absent
      rw [SoloMM.mem] at outside
      exact List.mem_map.mpr ⟨_,.head _,by omega⟩
    · exact False.elim (Nat.not_le.mpr low above.1)
  · intro j page found low
    have bound := i.valid.unused.1 j page found
    refine ⟨?_,.inr ?_⟩
    · rcases i.valid.only _ (Option.isSome_iff_exists.mpr ⟨page,found⟩) with img | vdso | above
      · exact .inl (segment i img found).1
      · exact vdsoRead ready i vdso found
      · exact False.elim (Nat.not_le.mpr low above.1)
    · change (PageRange.mk 0 x.frames).contains page.frame = true
      simpa [PageRange.contains,PageRange.stop] using bound
  · intro j low hit
    have := i.valid.stackRoom j hit low
    have := i.valid.stackSize.2.2.2.1
    change j + h.boot.guard < x.stackLow
    omega

end LambekX86Proof.Flat.Stitch.StackGuard
