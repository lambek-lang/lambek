import LambekX86Proof.ValFlatAnchoredCommands

namespace LambekX86Proof.Flat.Stitch.Copy
open LambekBackend NativeLower RegAlloc LambekSpec
open _root_.X86 _root_.X86.User _root_.X86.User.Linux RuntimeWP

variable {view : ElfView} {m : MSSAProg} {fn : MSSAFunc} {fr : Frame} {pt : Point}
  {low stop start limit stage n x y k : Nat} {s d : HomeSlot} {g : NativeReg}
  {xs ys : List Nat} {ps : MPorts} {slots : List CallSlot} {ms : List HomeMove}
  {c : Ctx} {out : Code} {a : IntRegs} {v : V} {z sp : U64} {fp : Footprint}
  {core : MSSACore} {q : RematRecipe}

variable {before : List HomeMove} {tail : Array Code} {b : Batch} {a' : CallSlot}

theorem one (cfg : Setup c) (hd : a'.cls = .gpr)
    (step : gather c x (#[],before,tail,0,a'::slots) = .ok (.yield b)) :
    (∃ s, Home c.f c.fr x s ∧ b = (#[],(s,slot a',.gpr)::before,tail,0,slots)) ∨
    (∃ q pre, c.h[x]?.join = some (.remat q) ∧ Delayed c x (slot a') pre ∧
        b = (#[],before,tail.push pre,0,slots)) := by
  rw [gather] at step
  simp only [show Std.Stream.next? (a'::slots) = some (a',slots) from rfl,hd] at step
  split at step
  · rename_i r h
    cases step
    exact .inl ⟨_,.reg (cfg.home ▸ h),rfl⟩
  · rename_i i bank w h
    obtain ⟨n,get,last⟩ := Mem.bindOk step
    cases last
    cases cfg.bank x i bank w h
    exact .inl ⟨_,.mem (cfg.home ▸ h) (spill get),rfl⟩
  · rename_i r h
    rw [ite_eq_left (cfg.imm x r h)] at step
    cases a' with
    | reg =>
      obtain ⟨pre,get,last⟩ := Mem.bindOk step
      cases last
      exact .inr ⟨_,_,h,.reg get,rfl⟩
    | mem =>
      obtain ⟨pre,get,last⟩ := Mem.bindOk step
      cases last
      exact .inr ⟨_,_,h,.mem get,rfl⟩
  contradiction

theorem yielded {st : ForInStep Batch}
    (step : gather c x (#[],before,tail,0,a'::slots) = .ok st) :
    ∃ b, st = .yield b := by
  rw [gather] at step
  simp only [show Std.Stream.next? (a'::slots) = some (a',slots) from rfl] at step
  split at step
  · cases step; exact ⟨_,rfl⟩
  · obtain ⟨_,_,last⟩ := Mem.bindOk step; cases last; exact ⟨_,rfl⟩
  · split at step
    · split at step <;> obtain ⟨_,_,last⟩ := Mem.bindOk step <;> cases last <;> exact ⟨_,rfl⟩
    cases step; exact ⟨_,rfl⟩
  contradiction

theorem collect (cfg : Setup c)
    (classes : xs.map (fun _ => VClass.gpr) = ps.map Prod.snd)
    (dst : Mem.destinations c ps = .ok slots)
    (run : forIn xs (#[],before,tail,0,slots) (gather c) = .ok b) :
    ∃ ms out, Commands c xs ps ms out ∧ b.1 = #[] ∧
      b.2.1.reverse = before.reverse ++ ms ∧
      b.2.2.1.toList.flatten = tail.toList.flatten ++ out := by
  induction xs generalizing ps before tail slots with
  | nil =>
    cases ps <;> try contradiction
    rw [List.forIn_nil] at run
    cases run
    exact ⟨_,_,.nil,rfl,(List.append_nil _).symm,(List.append_nil _).symm⟩
  | cons x xs ih =>
    cases ps with
    | nil => contradiction
    | cons p ps =>
      obtain ⟨y,cl⟩ := p
      simp only [List.map_cons,List.cons.injEq] at classes
      obtain ⟨rfl,more⟩ := classes
      obtain ⟨a,as',rfl,hd,home,ds⟩ := cfg.head dst
      rw [List.forIn_cons] at run
      obtain ⟨st,step,rest⟩ := Mem.bindOk run
      obtain ⟨b',rfl⟩ := yielded step
      rcases one cfg hd step with ⟨s,src,rfl⟩ | ⟨q,pre,h,write,rfl⟩
      · obtain ⟨ms,out,plan,zero,first,last⟩ := ih more ds rest
        exact ⟨_,_,.move src home plan,zero,by simpa using first,last⟩
      obtain ⟨ms,out,plan,zero,first,last⟩ := ih more ds rest
      exact ⟨_,_,.late h home write plan,zero,first,by simpa using last⟩

end LambekX86Proof.Flat.Stitch.Copy
