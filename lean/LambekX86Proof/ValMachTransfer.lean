import LambekX86Proof.ValMachPrefix

/-! Source transfer across a lexical edge. Witness substitution changes
nominals but preserves slot erasure. -/
namespace LambekX86Proof.ValMach
open LambekSpec LambekBackend
open LambekBackend.ValMach (Ctx ports)

variable {p : Prog} {types : RawProgTypes} {r : RawState} {c : Ctx} {x y : Verify.Ctx}
  {f : Func} {env : Verify.Env} {xs : List VReg} {ps : ValPorts} {vs : List RawVal}
  {w : ExistsWits} {v : Values}

theorem substSlot (w : ExistsWits) (ty : Verify.V) :
    (w.substVal ty).isZeroSlot = ty.isZeroSlot := by
  cases ty <;> rfl

theorem transferArgs {cs t} (ok : Verify.complete x t xs cs w = some y) :
    x.args xs (t.vs.map w.substVal) = true := by
  obtain ⟨_,act,_⟩ := option_bind_some ok
  obtain ⟨_,test,_⟩ := option_bind_some act
  exact ((Bool.and_eq_true ..).mp (guarded test)).2

theorem completeSize {cs t} (ok : Verify.complete x t xs cs w = some y) :
    y.vs = x.vs ∧ targets y = targets x := by
  obtain ⟨_,act,ok⟩ := option_bind_some ok
  obtain ⟨_,_,ok⟩ := option_bind_some ok
  cases ok
  iterate 3 obtain ⟨_,_,act⟩ := option_bind_some act
  have same {a b : Verify.Ctx} {ps : CapPorts}
      (fold : ps.foldlM (fun t i => t.useC i.1 i.2) a = some b) :
      b.vs = a.vs ∧ targets b = targets a := by
    induction ps generalizing a with
    | nil => cases fold; exact ⟨rfl,rfl⟩
    | cons i ps ih =>
      rw [List.foldlM_cons] at fold
      obtain ⟨_,use,fold⟩ := option_bind_some fold
      have take := Verify.Ctx.useC_iff.mp use
      obtain ⟨_,_,take⟩ := option_bind_some take
      cases take
      have eq := ih fold
      exact eq
  exact same act

theorem slotArgs (h : Traced env f c x r.expr)
    (ok : x.args xs ((ps.map Prod.snd).map w.substVal) = true) :
    xs.length = ps.length ∧
    ∀ j ty, (j,ty) ∈ xs.zip (ps.map Prod.snd) → c.runtime j = !ty.isZeroSlot := by
  induction xs generalizing ps with
  | nil =>
    cases ps <;> simp [Verify.Ctx.args] at ok <;> simp
  | cons j xs ih =>
    cases ps with
    | nil => simp [Verify.Ctx.args] at ok
    | cons port ps =>
      simp only [Verify.Ctx.args,List.map_cons,List.length_cons,beq_iff_eq,
        Nat.succ.injEq,List.zip_cons_cons,List.all_cons,Bool.and_eq_true] at ok
      obtain ⟨len,tail⟩ := ih (ps := ps) (by
        simp only [Verify.Ctx.args,Bool.and_eq_true,beq_iff_eq]; exact ⟨ok.1,ok.2.2⟩)
      refine ⟨congrArg Nat.succ len,?_⟩
      intro i ty mem
      rw [List.map_cons,List.zip_cons_cons] at mem
      rcases List.mem_cons.mp mem with eq|m
      · cases eq
        have get := h.values (of_decide_eq_true ok.2.1)
        simp only [Ctx.runtime,get,Option.any_some,substSlot]
      exact tail _ _ m

/-- Obtained from the dynamic verifier context, even when the proof of
the original syntax occurrence came from a different derivation. -/
def LiveArgs (c : Ctx) (r : RawState) (xs : List VReg) :=
  ∀ i ∈ xs, ∀ a, r.regs.find? i = some a → a ≠ .zeroSlot → c.runtime i = true

theorem Typed.live {ts} (h : Typed p r c env f x) (ok : x.args xs ts = true) :
    LiveArgs c r xs := by
  intro i mem val read nz
  obtain ⟨ty,get⟩ := argType ok mem
  obtain ⟨_,_,_,sat⟩ := h.sat
  obtain ⟨a,hit,valid⟩ := sat i ty get
  rw [read] at hit
  cases hit
  have rt := runtimeSat valid nz
  rw [Ctx.runtime,h.values _ _ get]
  simp [rt]

theorem Safe.liveLoop {cs} (safe : Safe p types r) (table : types.get r.funcId = some c.ft)
    (run : r.status = .running) (pc : r.expr = .contLoop xs cs w) :
    LiveArgs c r xs := by
  obtain ⟨_,_,_,typed⟩ := safe.typed run table
  obtain ⟨_,ok⟩ := typed.checked
  rw [pc,Verify.verifyExpr] at ok
  obtain ⟨_,_,ok⟩ := option_bind_some ok
  exact typed.live (transferArgs ok)

theorem Safe.liveEntry {cs ks q body} (safe : Safe p types r)
    (table : types.get r.funcId = some c.ft) (run : r.status = .running)
    (pc : r.expr = .loop xs cs w ps ks q body) : LiveArgs c r xs := by
  obtain ⟨_,_,_,typed⟩ := safe.typed run table
  obtain ⟨_,ok⟩ := typed.checked
  rw [pc,Verify.verifyExpr] at ok
  obtain ⟨_,act,_⟩ := option_bind_some ok
  exact typed.live (transferArgs act)

def Fits (ps : ValPorts) (vs : List RawVal) :=
  ListMatches (fun (t : Verify.V) (a : RawVal) =>
    if t.isZeroSlot then a = .zeroSlot else a ≠ .zeroSlot) (ps.map Prod.snd) vs

theorem transferFits (h : Traced env f c x r.expr) (words : WordEnv r v)
    (aliases : Aliases c r) (live : LiveArgs c r xs)
    (ok : x.args xs ((ps.map Prod.snd).map w.substVal) = true)
    (read : RawMachine.values r xs = some vs) :
    Fits ps vs ∧ Represents c v r xs := by
  obtain ⟨len,rt⟩ := slotArgs h ok
  unfold RawMachine.values at read
  clear ok
  induction xs generalizing ps vs with
  | nil => cases ps <;> cases len; cases read; exact ⟨trivial,by intro i m; cases m⟩
  | cons j xs ih =>
    cases ps with
    | nil => contradiction
    | cons port ps =>
      rw [List.mapM_cons] at read
      obtain ⟨a,get,read⟩ := option_bind_some read
      obtain ⟨as,tail,out⟩ := option_bind_some read
      cases out
      obtain ⟨fit,rep⟩ := ih (ps := ps) (fun i m => live i (.tail _ m))
        tail (Nat.succ.inj len) (fun i ty m => rt i ty (.tail _ m))
      have slot := rt j port.2 (.head _)
      have head : (if port.2.isZeroSlot then a = .zeroSlot else a ≠ .zeroSlot) ∧
          represents c v r.heap j a := by
        rcases words j _ get with bits|rfl
        · have nz : a ≠ .zeroSlot := by intro eq; rw [eq] at bits; cases bits
          have runtime := live j (.head _) _ get nz
          rw [runtime] at slot
          have no : port.2.isZeroSlot = false := by simpa using slot.symm
          simp [no,represents,runtime,words.alias aliases,nz,bits]
        have zero := aliases.proof j get
        rw [zero] at slot
        have yes : port.2.isZeroSlot = true := by simpa using slot.symm
        simp [yes,represents,zero]
      refine ⟨⟨head.1,fit⟩,?_⟩
      intro i mem b hit
      rcases List.mem_cons.mp mem with rfl|m
      · rw [hit] at get
        cases get
        exact head.2
      exact rep i m b hit

end LambekX86Proof.ValMach
