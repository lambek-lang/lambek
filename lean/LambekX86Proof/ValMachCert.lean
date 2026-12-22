import LambekX86Proof.ValMachSource

/-! Resolve the validator's compact site key against a reached source
occurrence. No certificate (or existence of a closed entry) is required
when the plan is empty. -/
namespace LambekX86Proof.ValMach
open LambekBackend LambekSpec LambekProof
open LambekBackend.ValMach (Ctx)
variable {p : Prog} {types : RawProgTypes} {plan : CertLivePlan}
  {limit : Nat} {z : ErasedMachine} {c : Ctx}

def source (p : Prog) (types : RawProgTypes) (limit : Nat) : Machine :=
  ⟨p,types,zeroMmio,noRawExtern,limit⟩

def Certified (p : Prog) (plan : CertLivePlan) :=
  plan = [] ∨ ClosedDeadArmBundle p plan

structure Site (p : Prog) (types : RawProgTypes) (limit : Nat) (plan : CertLivePlan)
    (z : ErasedMachine) (c : Ctx) : Prop where
  reached : Reached (source p types limit) (EntryCaps (source p types limit)) z
  fid : c.fid = z.raw.funcId
  sites : c.plan = plan.filter (·.1 == c.fid)
  path : c.plan ≠ [] → c.path.reverse = z.pc.path
  lookup : ∃ f, p.lookupFunc? z.raw.funcId = some f ∧ subtree z.pc.path f.body = some z.raw.expr
  ft : types.get z.raw.funcId = some c.ft
  image : c.p = p

theorem Site.initial {r args code start f ft env}
    (raw : initRawState p args code start = some r)
    (main : p.lookupFunc? p.main = some f)
    (ty : types.get f.id = some ft) (caps) (idx : Verify.index p = some env) :
    Site p types limit plan { raw := {r with caps} } (initialCtx env plan f ft) := by
  have reached : Reached (source p types limit) (EntryCaps (source p types limit))
      { raw := {r with caps} } := ⟨_,[],EntryCaps.of_initRawState raw caps,rfl⟩
  have hit := main
  unfold Prog.lookupFunc? at hit
  have eq := List.find?_some hit
  have id : f.id = p.main := beq_iff_eq.mp eq
  unfold initRawState at raw
  rw [main] at raw
  obtain ⟨_,_,raw⟩ := option_bind_some raw
  obtain ⟨_,e,raw⟩ := option_bind_some raw
  cases e
  iterate 2 obtain ⟨_,_,raw⟩ := option_bind_some raw
  cases raw
  exact ⟨reached,rfl,rfl,fun _ => rfl,⟨f,id.symm ▸ main,rfl⟩,ty,(Verify.index_sound idx).prog⟩

private theorem certMem {i} (hit : c.certified = some i) :
    (c.fid,c.path.reverse,i) ∈ c.plan := by
  unfold Ctx.certified at hit
  obtain ⟨_,_,hit⟩ := option_bind_some hit
  obtain ⟨⟨fid,path,arm⟩,found,hit⟩ := option_bind_some hit
  have mem := List.mem_of_find?_eq_some found
  have same := List.find?_some found
  simp only [Bool.and_eq_true,beq_iff_eq] at same
  obtain ⟨rfl,rfl⟩ := same
  cases hit
  exact mem

theorem Site.live (site : Site p types limit plan z c)
    (build : RawProgTypes.build p = some types) (cert : Certified p plan)
    (run : z.raw.status = .running) {q arms i}
    (pc : z.raw.expr = .branch q arms) (hit : c.certified = some i) (choice : RawChoice) :
    ∃ y, RawMachine.narrow p c.ft choice z.raw q = some (i,y) ∧
      erasedNarrow p c.ft z.raw q i = some y := by
  have mem := certMem hit
  have path := site.path (List.ne_nil_of_mem mem)
  rw [site.sites] at mem
  have found := (List.mem_filter.mp mem).1
  rcases cert with rfl | ⟨_,_,ts,ds,eq,proof⟩
  · contradiction
  rw [← eq,site.fid,path] at found
  obtain ⟨a,ma,ea⟩ := List.mem_map.mp found
  have good := (proof zeroMmio limit).2
  have agree : types = ts := Option.some.inj (build.symm.trans good.built)
  subst ts
  simp only [Prod.mk.injEq] at ea
  obtain ⟨fid,whereAt,arm⟩ := ea
  obtain ⟨erase,f,_,_,get,atPath,_⟩ := good.valid a ma
  obtain ⟨g,lookup,atExpr⟩ := site.lookup
  rw [fid,lookup] at get
  cases get
  rw [whereAt,atExpr,pc] at atPath
  cases atPath
  obtain ⟨y,step⟩ := good.live a ma z site.reached run fid.symm whereAt.symm arms pc
    c.ft (by rw [fid]; exact site.ft) choice
  subst i
  exact ⟨y,step,erasedNarrow_sound erase step⟩

end LambekX86Proof.ValMach
