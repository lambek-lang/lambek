import LambekX86Proof.EndToEndCheck
import LambekX86Proof.ValFlatPreserveSite

namespace LambekX86Proof.Flat
open LambekBackend

private theorem insideNoTrap {e body} (path : Inside e body)
    (ok : exprNoTrap body = true) : exprNoTrap e = true := by
  induction path with
  | here => exact ok
  | step _ ih | call _ ih | join _ ih | loop _ ih => exact ih ok
  | jpLeft _ ih | spawnLeft _ ih => exact ih (Bool.and_eq_true_iff.mp ok).1
  | jpRight _ ih | spawnRight _ ih => exact ih (Bool.and_eq_true_iff.mp ok).2
  | @arm q es b mem _ ih =>
    apply ih
    change armsNoTrap es = true at ok
    clear ih
    induction mem with
    | head => exact (Bool.and_eq_true_iff.mp ok).1
    | tail _ _ rest => exact rest (Bool.and_eq_true_iff.mp ok).2

theorem TrapFree.of_mssaNoTrap {view l m base} (ok : mssaNoTrap m = true) :
    TrapFree view l m base := by
  intro s init t reach _ _ trap
  obtain ⟨f,mem,_,site⟩ := (Stitch.Located.star (Stitch.Located.initial init) reach).current
  have good := insideNoTrap site.here (List.all_eq_true.mp ok f mem)
  rw [trap] at good
  contradiction

end LambekX86Proof.Flat
