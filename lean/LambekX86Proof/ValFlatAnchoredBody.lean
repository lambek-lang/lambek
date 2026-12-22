import LambekX86Proof.ValFlatAnchoredCallSite
import LambekX86Proof.ValFlatAnchoredBranch
import LambekX86Proof.ValFlatAnchoredLoop
import LambekX86Proof.ValFlatAnchoredJoin
import LambekX86Proof.ValFlatAnchoredTransit
import LambekX86Proof.ValFlatAnchoredExitSite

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
variable {abi other : CallABI} {cs : List MSSAFrame} {prev : MSSAFrame}
  {vals : List RawVal} {ws : List U64} {args : List Nat} {regs : MSSAEnv} {z : V}
  {active : MSSAState → Post}
variable {calleeFn : MSSAFunc} {kind : MCallTarget} {ctx : NativeLower.Ctx}
  {ds : List Nat} {scope : NativeLower.Scope} {dest : Nat}
  {bs : List NativeBlock} {env : RegAlloc.Env} {labels : NativeLower.Scope}
  {seed : Live.Seed} {prior : List Nat} {rank hops : Nat}



open Listing

def Handles (r : Run view l m) (rank hops : Nat) (e : MSSAExpr) :=
  ∀ {s a v fn fr f} {mem : f ∈ l.funcs} {bs env labels seed prior sp caller entry target map i},
    Reached view l m r.base s → s.expr = e →
    Running r (continuation r s.callStack) fn fr sp caller entry target s v →
    Location r fn fr f mem bs env labels seed prior e i rank hops →
    Lexical r fn fr f mem bs env labels seed prior s →
    AtBody r fn fr sp entry map env seed prior e s a v → a.rip = pc view r.base i →
    r.Fragment (activeAt r) s a v

theorem transit (earlier : ∀ n h, Earlier rank hops n h → ∀ e, Handles r n h e)
    (path : Reached view l m r.base t)
    (run : Running r (continuation r t.callStack) fn fr sp caller entry target t v)
    (loc : Location r fn fr f mem bs env labels seed prior e i n k)
    (lex : Lexical r fn fr f mem bs env labels seed prior t)
    (old : AtBody r fn fr sp entry map env seed prior e t a v)
    (ip : a.rip = pc view r.base i) (expr : t.expr = e) :
    activeAt r t a v ∧ (Earlier rank hops n k → r.Fragment (activeAt r) t a v) := by
  subst e
  exact ⟨⟨_,_,_,mem,_,_,_,_,_,_,_,_,_,_,_,_,_,run,loc,lex,old,ip⟩,
    fun lt => earlier _ _ lt _ path rfl run loc lex old ip⟩

theorem handle (enters : Enters r)
    (earlier : ∀ n h, Earlier rank hops n h → ∀ e, Handles r n h e)
    (e : MSSAExpr) : Handles r rank hops e := by
  induction fuel : sizeOf e using Nat.strongRecOn generalizing e with
  | ind fuel ih =>
  intro s a v fn fr f mem bs env labels seed prior sp caller entry target map i
    path expr run loc lex old ip
  have member := old.current.area.member
  have fresh := lex.fresh
  rw [expr] at fresh
  cases e with
  | step op e =>
    refine loc.step path run.live expr run.act.calls old ip ?_
    intro t updated b y child j edge eq same caps lock regions here frame rip change
    have nextLex := lex.next (child := child) (t := t) (by
      rw [eq]; intro x h; apply fresh; rw [joinIds]; exact h)
      caps lock (fun h => ⟨regions,lock.trans h⟩) same.joins same.loop
    exact ih (sizeOf e) (by simp at fuel; omega) e rfl (path.step edge) eq
      (run.step old.current expr edge same change) here nextLex frame rip
  | jp id ps body e =>
    refine loc.join lex path run.live expr old ip ?_
    rintro t child labels' j u y edge rfl here nextLex frame rip keep
    exact ih (sizeOf e) (by simp at fuel; omega) e rfl (path.step edge) rfl
      (run.control keep rfl rfl rfl rfl rfl) here nextLex frame rip
  | call => exact loc.call enters path run lex expr old ip
  | tailCall => exact loc.tail enters path run expr old ip
  | branch =>
    refine loc.branch path run.live expr old ip ?_
    intro e child j n h b y edge hit caps lock locked here frame rip keep
    exact transit earlier (path.step edge) (run.control keep rfl rfl rfl rfl rfl) here
      (lex.next (fresh.arm hit) caps lock locked rfl rfl) frame rip rfl
  | jmp | loop | contLoop =>
    first | refine (loc.jump lex member expr).execute path run.live old ip ?_
          | refine (loc.loop lex member expr).execute path run.live old ip ?_
          | refine (loc.continueLoop lex member expr).execute path run.live old ip ?_
    intro rs dst back env labels child j n h b y t edge nextLex here frame rip keep
    exact transit earlier (path.step edge) (run.control keep rfl rfl rfl rfl rfl)
      here nextLex frame rip rfl
  | ret => exact run.unwind path expr loc old ip
  | exit => exact loc.exit path run.live expr old ip
  | trap => exact Run.Fragment.trap path run.live expr
  | spawn | join => cases scalarInside r.valid member loc.inside

theorem body (enters : Enters r) (s : MSSAState) (a : IntRegs) (v : V)
    (path : Reached view l m r.base s) (active : activeAt r s a v) :
    r.Fragment (activeAt r) s a v := by
  have all (rank hops : Nat) : ∀ e, Handles r rank hops e := by
    induction rank using Nat.strongRecOn generalizing hops with
    | ind rank outer =>
      induction hops using Nat.strongRecOn with
      | ind hops inner =>
        apply handle enters
        rintro n h (lt|⟨rfl,lt⟩)
        · exact outer _ lt _
        exact inner _ lt
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,run,loc,lex,old,ip⟩ := active
  exact all _ _ _ path rfl run loc lex old ip

end LambekX86Proof.Flat.Stitch
