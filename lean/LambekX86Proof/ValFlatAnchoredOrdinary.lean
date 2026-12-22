import LambekX86Proof.ValFlatAnchoredChange

/-! Complete scalar transfer, with the same continuation for every
ordinary instruction, including erased operations. -/
namespace LambekX86Proof.Flat.Stitch
open LambekBackend RegAlloc LambekSpec
open _root_.X86 _root_.X86.User _root_.X86.User.Linux RuntimeWP Ctrl

variable {view : ElfView} {l : FlatLayout} {m : MSSAProg} {r : Run view l m} {pt : Point}
  {c : NativeLower.Ctx} {s : MSSAState} {entry a : IntRegs} {map : HeapMap} {v : V}
  {sp i j : Nat} {n : MSSAExpr} {env : RegAlloc.Env} {op : MSSAInstr}
  {f : FlatFunc} {mem : f ∈ l.funcs} {xs : NativeLower.Code} {Q : Post}

theorem Ordinary.transfer (ok : Ordinary m c pt op)
    (cross : pt.cross = runtimeCall .x86_64 op) (upper : NativeLower.upper c = [])
    (aligned : pt.cross = true → sp % 16 = 0)
    (path : Reached view l m r.base s) (live : s.status = .running)
    (expr : s.expr = .step op n) (inside : Inside (.step op n) c.f.body)
    (scope : Defs.Scope c.f env (.step op n))
    (old : AtPoint r c pt sp entry map pt.liveIn s a v)
    (print : Print c op xs) (span : AtCode (r.context f mem) i j xs)
    (ip : a.rip = pc view r.base i) (next : Resumes r c pt sp j entry map s v n Q) :
    r.block Q a v := by
  by_cases family : Alu.PureInstr op
  · exact ok.arithmetic path live expr inside family scope old print span ip next
  have good := (Bool.and_eq_true_iff.mp (scalarInside r.valid ok.member inside)).1
  have text := old.current.resident.text
  have bss := old.current.resident.bss
  cases op <;> try first | contradiction | exact (family trivial).elim
  case load =>
    refine ok.read path live expr inside scope old print span ip ?_
    intro _ _ edge b y frame rip keep
    exact next _ _ b y edge rfl ⟨rfl,rfl,rfl,rfl,rfl⟩ frame rip (.above .same keep)
  case store =>
    refine ok.write path live expr scope old text print span ip ?_
    intro _ _ edge step _ _ b y frame rip keep
    obtain ⟨_,_,_,write⟩ := step
    exact next _ _ b y edge rfl ⟨rfl,rfl,rfl,rfl,rfl⟩ frame rip
      ⟨.write write,fun _ _ => keep⟩
  case stackAlloc =>
    refine ok.localAlloc path live expr inside scope old print span ip ?_
    intro p _ _ get alloc edge b y frame rip keep
    have room := (LocalLayout.fromFrame ok.arch old.current.area.plan).1
    obtain ⟨_,found,_,hi,_⟩ := room.slot (stackCovers ok.arch inside) good
    cases Option.some.inj (found.symm.trans get)
    exact next _ _ b y edge rfl ⟨rfl,rfl,rfl,rfl,rfl⟩ frame rip
      (.above (.push alloc (by omega)) keep)
  case stackFree =>
    refine ok.localFree path live expr scope old print span ip ?_
    intro loc sz rest _ slots free _ edge b frame rip
    obtain ⟨_,_,get,hit,_,base,_,cover,pow⟩ :=
      old.current.area.locals.slot _ loc sz (by rw [slots]; exact .head _)
    have room := (LocalLayout.fromFrame ok.arch old.current.area.plan).1
    obtain ⟨_,found,_,hi,_⟩ := room.slot cover pow
    cases Option.some.inj (found.symm.trans get)
    exact next _ _ b v edge rfl ⟨rfl,rfl,rfl,rfl,rfl⟩ frame rip
      (.above (.pop free hit (by rw [base,Nat.add_assoc]; exact Nat.add_le_add_left hi _)) (fun _ h => h))
  case ioEmit =>
    refine ok.io cross upper path live expr scope old print span ip ?_
    intro _ _ edge b y frame rip keep
    exact next _ _ b y edge rfl ⟨rfl,rfl,rfl,rfl,rfl⟩ frame rip
      (.above .same (fun lo => keep (Nat.le_trans (Nat.le_add_right ..) lo)))
  case freeCell =>
    refine ok.free cross upper path live expr scope old text bss print span ip ?_
    intro _ _ _ _ _ out edge b y frame rip keep
    exact next _ _ b y edge rfl ⟨rfl,rfl,rfl,rfl,rfl⟩ frame rip
      ⟨.release out,fun lo hi _ => keep (Nat.le_trans (Nat.le_add_right ..) lo) hi⟩
  case allocCell =>
    refine ok.allocCell cross upper (aligned cross) path live expr scope old print span ip ?_
    intro _ _ _ edge control ext b y frame rip keep
    exact next _ _ b y edge rfl
      ⟨control.live,control.fn,control.joins,control.loop,control.stack⟩ frame rip
      (.above (.alloc ext) keep)
  all_goals
    cases print with
    | copy same =>
      obtain ⟨_,_,_,h,_⟩ := same
      rcases h with h|h <;> contradiction
    | ordinary _ code _ => cases code <;> contradiction

end LambekX86Proof.Flat.Stitch
