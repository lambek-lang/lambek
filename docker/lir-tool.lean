import LambekLang.Lower
import LambekOracles.CodecBinFast
import LambekSpec.CodecBin
import LambekSpec.ConcMachine
import LambekSpec.Verify
import LambekText.ReadProg

open LambekSpec

private def isSolo (p : Prog) : Bool :=
  !p.usesThreads && !p.usesAtomics

private def summary (p : Prog) : String :=
  s!"OK: {p.funcs.length} funcs, {p.statics.length} statics, solo={isSolo p}"

def main : List String → IO Unit
  | ["verify", path] => do
    let p ← LambekText.readProgFile path LambekOracles.CodecBinFast.decodeProgBytes
    IO.ofExcept (verifyProg p)
    IO.println (summary p)
  | ["check-solo", path] => do
    let p ← LambekText.readProgFile path LambekOracles.CodecBinFast.decodeProgBytes
    IO.println (summary p)
    unless isSolo p do throw (IO.userError s!"{path} is not Solo")
  | ["lirt-to-lirb", src, dst] => do
    let p ← LambekText.readProgFile src LambekOracles.CodecBinFast.decodeProgBytes
    IO.ofExcept (verifyProg p)
    IO.FS.writeBinFile dst (CodecBin.encodeProg p)
    IO.println (summary p)
  | ["lbk-to-lirb", src, entry, dst] => do
    let text ← IO.FS.readFile src
    IO.ofExcept (LambekLang.checkErasure text)
    let m ← IO.ofExcept (LambekLang.parse text (src.endsWith ".lbkc"))
    let (p, _, _) ← IO.ofExcept (LambekLang.lower m entry)
    IO.ofExcept (verifyProg p)
    IO.FS.writeBinFile dst (CodecBin.encodeProg p)
    IO.println (summary p)
  | _ => throw (IO.userError
      "Usage: lir-tool.lean (verify | check-solo) FILE | lirt-to-lirb IN.lirt OUT.lirb | lbk-to-lirb IN.lbk ENTRY OUT.lirb")
