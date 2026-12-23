#!/usr/bin/env python3
"""Compile the VC interface and link its actual Lean proof in both frozen kernels."""
from pathlib import Path
import subprocess
import tempfile

from test_pstt_checker import BASE, BIN, LANG, ROOT, source

SAMPLE = """## alias Numbers := Sequence[Nat]
## definition sum_nat(xs: Numbers) -> Nat {
##     match xs {
##         case nil => 0
##         case cons(h, t) => h + sum_nat(t)
##     }
## }
## inductive State { Empty, Saved(WorldPerm, PoolMap) }
## definition save(w: WorldPerm, p: PoolMap) -> State { Saved(w, p) }
## quotient WP { base WorldPerm; by Eq; equivalence eq_is_equiv }
## definition wrap(w: WorldPerm) -> WP { WP.mk(w) }
## quotient Bag[T] { base Sequence[T]; by Permutation[T]; equivalence perm_is_equiv }
## definition size[T](a: Bag[T]) -> Nat {
##     Quotient.lift(fn(xs) => xs.len, length_respects, a)
## }
## proof size_ok[T](xs: Sequence[T], a: Bag[T]) {
##     ensures size(Bag.mk(xs)) == xs.len
##     ensures size(a) == Quotient.lift(fn(ys) => ys.len, length_respects, a)
##     extern lean "SampleCert.size_ok"
## }
## definition first[T: Inhabited](xs: Sequence[T]) -> Option[T] { xs.get?(0) }
## proof poly[T: Inhabited](w: WorldPerm, xs: Sequence[T]) {
##     ensures first(xs) == xs.get?(0)
##     ensures wrap(w) == WP.mk(w)
##     extern lean "SampleCert.poly"
## }
## proposition Same[T](x: T, y: T) { x == y }
## proof refl_law[T](x: T) { ensures Same(x, x); show x == x by reflexivity }
## proof symm_law[T](x: T, y: T) { requires h: Same(x, y); ensures Same(y, x); show y == x by symmetry(h) }
## proof trans_law[T](x: T, y: T, z: T) {
##     requires h: Same(x, y); requires k: Same(y, z); ensures Same(x, z)
##     chain { x == y by h; == z by k }
## }
## quotient Box[T] {
##     base T
##     by Same[T]
##     reflexive refl_law
##     symmetric symm_law
##     transitive trans_law
## }
## definition identity[T](x: T) -> T { x }
## proof respects[T](x: T, y: T) {
##     requires h: Same(x, y); ensures identity(x) == identity(y); show x == y by h
## }
## definition unbox[T](a: Box[T]) -> T { Quotient.lift(identity, respects, a) }
## proof checked(w: WorldPerm, p: PoolMap, xs: Numbers) {
##     ensures save(w, p) == Saved(w, p)
##     ensures unbox(Box.mk(xs)) == xs
##     ensures sum_nat(xs) == sum_nat(xs)
##     extern lean "SampleCert.checked"
## }
"""

PROOF = """
theorem SampleCert.size_ok : Sample_VC.size_ok_stmt := by
  intro T xs a
  exact ⟨rfl, rfl⟩

theorem SampleCert.poly : Sample_VC.poly_stmt := by
  intro WorldPerm T inst w xs
  exact ⟨rfl, rfl⟩

theorem SampleCert.checked : Sample_VC.checked_stmt := by
  intro WorldPerm PoolMap w p xs
  exact ⟨rfl, rfl, rfl⟩

example : PSTT.Sample.sum_nat [3, 5] = 8 := rfl
"""


def run(*args, reject=False):
    result = subprocess.run(args, cwd=ROOT, capture_output=True, timeout=600)
    if result.returncode != int(reject):
        raise AssertionError(f"{args} exited {result.returncode}\n"
                             f"{result.stderr.decode()}\n{result.stdout[:4000].decode(errors='replace')}")
    return result.stderr if reject else result.stdout


def main():
    with tempfile.TemporaryDirectory(prefix="lambek-vc-") as directory:
        work = Path(directory)
        src = source(work, "sample", SAMPLE)
        run(LANG, src, "--emit-vc", work)
        vc = work / "Sample_VC.lean"
        text = vc.read_text()
        assert "sorry" not in text and "axiom" not in text
        assert text.index("def PSTT.Sample.Same") < text.index("def PSTT.Sample.Box")
        assert text.index("theorem PSTT.Sample.respects") < text.index("namespace Sample_VC")
        vc.write_text(text + PROOF)
        run("lake", "env", "lean", "-R", work, "-o", vc.with_suffix(".olean"), vc)
        print("PASS compiled Lean obligations and proof", flush=True)
        paths = run("lake", "env", "printenv", "LEAN_PATH").decode().strip()
        paths = f"{work}:{paths}:{run('lean', '--print-prefix').decode().strip()}/lib/lean"
        provider = work / "provider.kexp"
        provider.write_bytes(run(BIN / "lambek-kernel-olean-native", "--olean-path", paths,
                                 "--policy", "std", "--dump-kexp", vc.stem))
        cert = work / "closed.kexp"
        opts = ["--base-kexp", BASE, "--import-kexp", provider, "--emit-kexp", cert]
        run(LANG, src, *opts)
        for backend in ("native", "llvm"):
            run(BIN / f"lambek-kernel-olean-{backend}", "--kexp", cert, "--policy", "std")
            print(f"PASS {backend} linked proof", flush=True)
        cert.unlink()
        for old, new in [("nil => 0", "nil => 1"), ("Empty,", "Other,")]:
            changed = source(work, "changed", SAMPLE.replace(old, new))
            assert b"conflicting KEXP declarations" in run(LANG, changed, *opts, reject=True)
            assert not cert.exists()
            print(f"PASS rejected conflicting {old}", flush=True)


if __name__ == "__main__":
    main()
