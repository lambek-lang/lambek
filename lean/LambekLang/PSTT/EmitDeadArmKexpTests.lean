import LambekLang.PSTT.EmitDeadArmKexp
import LambekText.PrintLirt
import LambekTool.SpecHash

open LambekLang PSTT.EmitDeadArmKexp

private def dir := "examples/forest_chase/"

private def planText (plan : Plan) : String :=
  String.join (plan.map fun (id,path,arm) =>
    let steps := if path.isEmpty then "-" else String.intercalate "," (path.map toString)
    s!"{id} {steps} {arm}\n")

private def exercise (base : ByteArray) (m : Ast.Module) (out entry file : String) : IO Unit := do
  let (p,_,info) ← IO.ofExcept (lowerWithSpecMap m entry)
  let lirt := LambekText.printLirt p
  unless lirt == (← IO.FS.readFile (dir ++ file ++ ".lirt")) do
    throw (IO.userError s!"{entry} LIRT changed")
  let expect ← IO.ofExcept (LambekKexp.encodeClosedDeadArmBundleExpect p info.plan)
  let path := out ++ "/" ++ entry
  IO.FS.writeBinFile (path ++ ".expect") expect
  IO.FS.writeFile (path ++ ".plan") (planText info.plan)
  let cert ← IO.ofExcept (emitDeadArmKexp base m entry)
  unless cert.plan == info.plan && LambekText.printLirt cert.prog == lirt do
    throw (IO.userError "inconsistent certificate output")
  IO.FS.writeBinFile (path ++ ".kexp") cert.kexp
  IO.println s!"{entry} PASS {cert.kexp.size} bytes"

private def source := include_str "../../../examples/forest_chase/forest_chase.lbk"
private def broken := source.replace "i >> 1" "i << 1"
private def missing := source.replace "ValidForest(value(m)) && cur.toNat" "cur.toNat"

private def matchesIR (entry ir : String) : Bool := Id.run do
  let .ok m := parse source | return false
  let .ok (p,_,info) := lowerWithSpecMap m entry | return false
  return LambekText.printLirt p == ir && !info.plan.isEmpty

#guard matchesIR "main" (include_str "../../../examples/forest_chase/lbk_forest.lirt")
#guard matchesIR "bench_main" (include_str "../../../examples/forest_chase/lbk_forest_bench.lirt")
#guard (parse source).toOption.any fun m => (PSTT.checkModule m).toOption.isSome
#guard broken != source && missing != source
#guard (parse broken).toOption.any fun m => (PSTT.checkModule m >>= PSTT.Discharger.dischargeModule >>= PSTT.FuncVC.verifyModule m).toOption.isNone

-- The runtime parser has no left-shift production. Exercise the AST API
-- independently, then exercise the arithmetic failure with multiplication.
private def leftShift : Ast.Stmt → Ast.Stmt
  | .node (.ret (some (.call "U32" [.bin ">>" x k]))) r b =>
    .node (.ret (some (.call "U32" [.bin "<<" x k]))) r b
  | .node cmd r b => .node cmd r (b.map leftShift)

private def shifted (m : Ast.Module) : Ast.Module :=
  {m with funcs := m.funcs.map fun f => {f with body := f.body.map leftShift}}

#guard (parse source).toOption.any fun m => shifted m != m
#guard (holdsProof ⟨[],.eq (.var 3) (.const 0)⟩).toOption.isNone
#guard (holdsProof ⟨[],.le (.u64Trunc (.mul (.var 7) (.const 2))) (.var 7)⟩).toOption.isNone
#guard (holdsProof ⟨[.lt (.var 4) size],.lt (.bufGet 0 (.var 4)) size⟩).toOption.isNone
#guard (holdsProof ⟨[forest,.lt (.var 4) size],.lt (.bufGet 0 (.var 4)) size⟩).toOption.isSome

-- Allocation sizes, declaration names, function IDs and branch paths all
-- change. Check the plan against lowering, including the actual condition.
#guard Id.run do
  let src := (((source.replace "n := 64" "n := 77").replace "ValidForest" "Closed")
    |>.replace "chase_root" "follow_root").replace "if rem == 0" "extra := 0\n        if rem == 0"
  let .ok m := parse src | return false
  let m := {m with funcs := m.funcs.reverse}
  let .ok (ctx,_,sites,vcs) := extract m "main" false | return false
  let .ok (_,_,info) := lowerWithSpecMap m "main" | return false
  let [a] := ctx.plan | return false
  let some f := ctx.prog.lookupFunc? a.funcId | return false
  let some (.branch test _) := LambekProof.subtree a.path f.body | return false
  return !vcs.isEmpty && sites == info.plan && decide (test = a.cond) &&
    ctx.ann.loopInvs.any (fun l => l.funcId == ctx.prog.main &&
      match l.inv with
      | .and (.eq (.bufLen 0) (.const n)) _ => n == 77
      | _ => false)

private def reject (base : ByteArray) (m : Ast.Module) (label : String) : IO Unit := do
  discard <| IO.ofExcept (PSTT.checkModule m)
  match emitDeadArmKexp base m "main" with
  | .error msg => IO.println s!"{label} rejected ({msg.take 60})"
  | .ok _ => throw (IO.userError s!"accepted {label}")

private def bin := ".lake/build/bin/"

private def checkKernel (path backend : String) : IO Unit := do
  let start ← IO.monoMsNow
  let result ← IO.Process.output {
    cmd := bin ++ "lambek-kernel-olean-" ++ backend
    args := #["--kexp",path ++ ".kexp","--policy","std","--cert-decl","LbkSelfCert.cert",
      "--cert-expect",path ++ ".expect","--spec-hash",LambekTool.SpecHash.expectedSpecHash] }
  unless result.exitCode == 0 do throw (IO.userError (result.stderr ++ result.stdout))
  IO.println s!"{backend} PASS {(← IO.monoMsNow) - start} ms"

private def checkBuild (path input backend : String) (rejectInput := false) : IO Unit := do
  let target := path ++ "." ++ backend ++ (if rejectInput then ".bad" else "")
  let args := #["build","--ir",input,"--no-opt","--target","x86_64","--backend",backend,
    "--cert-kexp",path ++ ".kexp","--cert-plan",path ++ ".plan","--cert-decl","LbkSelfCert.cert",
    "--cert-policy","std","--kernel-bin",bin ++ "lambek-kernel-olean-llvm","-o",target]
  let args := if backend == "llvm" then args ++ #["--opt-level","O2","--runtime-dir","runtime"] else args
  let result ← IO.Process.output {cmd := bin ++ "lambek", args}
  if rejectInput then
    unless result.exitCode == 1 && result.stderr.contains "kernel rejected" &&
        !(← System.FilePath.pathExists target) do
      throw (IO.userError s!"unexpected tamper result {result.exitCode} {result.stderr}")
    IO.println "single-byte program change rejected"
    return
  unless result.exitCode == 0 do throw (IO.userError (result.stderr ++ result.stdout))
  let dump ← IO.Process.run {cmd := "objdump",args := #["-d","--no-show-raw-insn",target]}
  let bodies := (dump.splitOn "\n\n").filter fun body =>
    (body.splitOn "\n").any fun line => line.contains "mov" && line.contains ",4),%"
  if bodies.isEmpty then throw (IO.userError "missing indexed chase load")
  for body in bodies do
    for line in body.splitOn "\n" do
      let op := ((line.splitOn "\t").getLast?.getD "").trimAscii.toString
      if ["ja","jae","jb","jbe"].contains ((op.splitOn " ").headD "") then
        throw (IO.userError s!"remaining unsigned branch {line}")
  IO.println s!"{backend} PASS zero chase bounds branches"

private def verify (out entry : String) : IO Unit := do
  let path := out ++ "/" ++ entry
  for backend in ["llvm","native"] do checkKernel path backend
  let input := dir ++ (if entry == "main" then "lbk_forest.lirt" else "lbk_forest_bench.lirt")
  for backend in ["native","llvm"] do
    checkBuild path input backend
    let run ← IO.Process.output {cmd := path ++ "." ++ backend}
    let expected : Nat := if entry == "main" then 20912 else 2973856000
    unless run.exitCode.toNat == expected % 256 do throw (IO.userError "wrong program exit")
  if entry == "main" then
    let orig ← IO.FS.readFile input
    let modified := orig.replace "const.u64 16 ->" "const.u64 15 ->"
    unless orig.utf8ByteSize == modified.utf8ByteSize &&
        ((orig.toUTF8.data.zip modified.toUTF8.data).filter fun (x,y) => x != y).size == 1 do
      throw (IO.userError "expected exactly one byte to change")
    let tampered := path ++ ".tampered.lirt"
    IO.FS.writeFile tampered modified
    checkBuild path tampered "native" true

/-- Run from the repository root with lake env lean --run. No arguments runs the
complete integration check and removes the temporary certificates. -/
def main (args : List String) : IO Unit := do
  let base ← IO.FS.readBinFile "build/lambek-proof-base.kexp"
  let m ← IO.ofExcept (parse source)
  let run := fun out entry => exercise base m out entry
    (if entry == "main" then "lbk_forest" else "lbk_forest_bench")
  let negative := do
    let bogus := source ++ "\n## proof invalid(x: Nat) {\n##     ensures x < x\n##     show x < x by auto\n## }\n"
    reject base (← IO.ofExcept (parse bogus)) "unrelated false proof"
    reject base (shifted m) "left shift"
    reject base (← IO.ofExcept (parse (source.replace "i >> 1" "i * 2"))) "doubling"
    reject base (← IO.ofExcept (parse missing)) "missing forest precondition"
  match args with
  | [out,entry] => run out entry
  | ["verify",out,entry] => verify out entry
  | ["negative"] => negative
  | [] => IO.FS.withTempDir fun tmp => do
    negative
    for entry in ["main","bench_main"] do
      run tmp.toString entry
      verify tmp.toString entry
  | _ => throw (IO.userError "expected [output-directory entry]")
