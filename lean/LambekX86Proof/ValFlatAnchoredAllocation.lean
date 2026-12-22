import LambekX86Proof.ValFlatAnchoredGather

/-! Factor the printed transfer into the scheduled copies and the
deferred recipes. Relate its temporary demand to the earlier sizing pass. -/
namespace LambekX86Proof.Flat.Stitch.Copy
open LambekBackend NativeLower RegAlloc LambekSpec
open _root_.X86 _root_.X86.User _root_.X86.User.Linux RuntimeWP

variable {view : ElfView} {m : MSSAProg} {fn : MSSAFunc} {fr : Frame} {pt : Point}
  {low stop start limit stage n x y k : Nat} {s d : HomeSlot} {g : NativeReg}
  {xs ys : List Nat} {ps : MPorts} {slots : List CallSlot} {ms : List HomeMove}
  {c : Ctx} {out : Code} {a : IntRegs} {v : V} {z sp : U64} {fp : Footprint}
  {core : MSSACore} {q : RematRecipe}

def logical (h : Homes) (xs : List Nat) (ps : MPorts) : List HomeMove :=
  (xs.zip ps).filterMap fun (x,y,cl) => do
    return (← homeSlot h x, ← homeSlot h y, cl)

private theorem indexed {h : Homes} {e : Emb}
    (src : (homeSlot h x).map e.slot = some s)
    (dst : (homeSlot h y).map e.slot = some d) :
    (logical h (x::xs) ((y,.gpr)::ps)).map e.move =
      (s,d,.gpr)::(logical h xs ps).map e.move := by
  obtain ⟨a,hs,rfl⟩ := Option.map_eq_some_iff.mp src
  obtain ⟨b,hd,rfl⟩ := Option.map_eq_some_iff.mp dst
  simp [logical,hs,hd,Emb.move]

theorem Commands.logicalMoves (cfg : Setup c)
    (bank : Spill.Bank low stop c.fr.spills) (cmd : Commands c xs ps ms out) :
    (logical c.h xs ps).map (place bank).move = ms ∧ Scalar (logical c.h xs ps) := by
  induction cmd with
  | nil => exact ⟨rfl,fun _ h => nomatch h⟩
  | @move x y xs ps s d ms out src dst rest ih =>
    have left := src.index bank
    have right := dst.index bank
    rw [← cfg.home] at left right
    refine ⟨by rw [indexed left right,ih.1],?_⟩
    obtain ⟨_,hs,_⟩ := Option.map_eq_some_iff.mp left
    obtain ⟨_,hd,_⟩ := Option.map_eq_some_iff.mp right
    intro m hit
    simp only [logical,List.zip_cons_cons,List.filterMap_cons,hs,hd,bind,Option.bind_some,pure] at hit
    rcases List.mem_cons.mp hit with rfl|tail
    · rfl
    exact ih.2 _ tail
  | @late x y xs ps q d ms out pre src dst write rest ih =>
    have miss : homeSlot c.h x = none := by simp [homeSlot,src]
    have eq : logical c.h (x::xs) ((y,.gpr)::ps) = logical c.h xs ps := by
      simp [logical,miss]
    rw [eq]
    exact ih

theorem Commands.fits (cfg : Setup c)
    (bank : Spill.Bank low stop c.fr.spills) (cmd : Commands c xs ps ms out)
    {req : Needs} (fit : (req.transfer .w64 c.f.classes (homes c.f) xs ps).stage ≤ limit) :
    cycleBytes .w64 (scheduleHomes ms) ≤ limit := by
  obtain ⟨eq,narrow⟩ := cmd.logicalMoves cfg bank
  rw [← eq,(place bank).cycles narrow,cfg.home]
  exact Nat.le_trans (Nat.le_add_left ..) (Nat.le_trans (Nat.le_max_right ..) fit)

theorem splitEdge (cfg : Setup c)
    (classes : xs.map (fun _ => VClass.gpr) = ps.map Prod.snd)
    (lower : edgeMoves c xs ps = .ok out) :
    ∃ ms code tail, Commands c xs ps ms tail ∧
      NativeLower.concat (scheduleHomes ms) (emitHome c (Mem.captureStart c ms)) = .ok code ∧
      out = code ++ tail := by
  rw [edgeMoves] at lower
  obtain ⟨slots,dst,moves⟩ := Mem.bindOk lower
  have sent : sendEdge c xs slots = .ok out := by
    rw [sendValues,ite_eq_left rfl] at moves
    exact moves
  obtain ⟨caps,ms,after,save,mid,plan,first,middle,rfl⟩ := Mem.edgeParts sent
  obtain ⟨b,run,rfl,rfl,rfl⟩ := gatherPlan plan
  obtain ⟨ms,tail,cmd,zero,scheduled,last⟩ := collect cfg classes dst run
  simp only [List.reverse_nil,List.nil_append,List.flatten_nil] at scheduled last
  rw [zero] at first
  cases first
  rw [scheduled] at middle
  exact ⟨_,_,_,cmd,middle,by rw [last]; rfl⟩

end LambekX86Proof.Flat.Stitch.Copy
