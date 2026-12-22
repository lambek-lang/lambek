import LambekOracles.ParCompile
import LambekOracles.CodecBinFast
import LambekText.ReadProg

namespace LambekOracles.Native
open LambekSpec LambekBackend

def usage := "Usage: lambek_native [--arch x86_64|aarch64|armv6|thumbv8m|riscv32] [-j N|--jobs N] [--opt|--no-opt] [--no-symtab] " ++
  "[--board mps2-an505|qemu-virt-rv32|rp2350] [--uf2] " ++
  "[--dead-arms file] [--verify-only | -o output.elf|output.uf2] <input.lirt|input.lirb>\n" ++
  "Dead arms are whitespace-separated function, branch and arm numbers, one triple per line."

structure Options where
  arch : ArchId := .x86_64
  board : Option String := none
  uf2 : Bool := false
  jobs : Nat := 1
  input : String := ""
  output : String := ""
  dead : Option String := none
  opt : Bool := true
  symtab : Bool := true
  check : Bool := false

def parse (o : Options) : List String → Except String Options
  | [] => if o.input.isEmpty || (!o.check && o.output.isEmpty) then .error usage else .ok o
  | "--arch"::"x86_64"::xs => parse { o with arch := .x86_64 } xs
  | "--arch"::"aarch64"::xs => parse { o with arch := .aarch64 } xs
  | "--arch"::"armv6"::xs => parse { o with arch := .armv6 } xs
  | "--arch"::"thumbv8m"::xs => parse { o with arch := .thumbv8m } xs
  | "--arch"::"riscv32"::xs => parse { o with arch := .riscv32 } xs
  | "--board"::name::xs => parse { o with board := some name } xs
  | "--uf2"::xs => parse { o with uf2 := true } xs
  | "-j"::n::xs | "--jobs"::n::xs => do
    parse { o with jobs := ← ParCompile.parseJobs n } xs
  | "--dead-arms"::path::xs => parse { o with dead := some path } xs
  | "-o"::path::xs => if o.output.isEmpty then parse { o with output := path } xs else .error usage
  | "--opt"::xs => parse { o with opt := true } xs
  | "--no-opt"::xs => parse { o with opt := false } xs
  | "--no-symtab"::xs => parse { o with symtab := false } xs
  | "--verify-only"::xs => parse { o with check := true } xs
  | path::xs => if path.startsWith "-" || !o.input.isEmpty then .error usage
    else parse { o with input := path } xs

def parseDead (s : String) : Except String DeadSites := do
  let mut out := #[]
  for (line,i) in (s.splitOn "\n").zipIdx do
    let row := ((line.splitOn "#").headD "").splitToList Char.isWhitespace |>.filter (!·.isEmpty)
    if row.isEmpty then continue
    let [some f,some b,some a] := row.map String.toNat?
      | throw s!"invalid dead arm on line {i+1}"
    out := out.push (f,b,a)
  return out.toList

def run (args : List String) : IO Unit := do
  if args == ["--help"] || args == ["-h"] then return ← IO.println usage
  let o ← IO.ofExcept (parse {} args)
  let board ← IO.ofExcept (ParCompile.parseBoard o.arch o.board o.uf2)
  let dead ← match o.dead with
    | none => pure []
    | some path => do IO.ofExcept (parseDead (← IO.FS.readFile path))
  let p ← LambekText.readProgFile o.input CodecBinFast.decodeProgBytes
  if o.check then
    IO.ofExcept (ParCompile.verifyOnly o.jobs o.arch p dead o.opt)
    return ← IO.println "OK"
  if o.output == o.input then throw (IO.userError "input and output paths coincide")
  let buf ← IO.ofExcept (ParCompile.image o.jobs o.arch p dead o.opt o.symtab [] board o.uf2)
  IO.FS.writeBinFile o.output buf
  if o.uf2 then return
  IO.setAccessRights o.output {
    user := { read := true, write := true, execution := true }
    group := { read := true, execution := true }
    other := { read := true, execution := true } }
end LambekOracles.Native

def main (args : List String) : IO UInt32 := do
  try
    LambekOracles.Native.run args
    return 0
  catch err =>
    IO.eprintln s!"lambek_native: {err}"
    return 1
