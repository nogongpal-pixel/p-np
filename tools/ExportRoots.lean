import Lean
import LeanExport.Basic

open Lean

/-!
# Read a list of theorem roots without a command-line length limit

The Python caller writes ASCII dotted names, one per line, in the
requested order, without a final line break. Load PNP separately so
this driver's own imports are never added to the target environment.
-/

def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "Pass a file listing the theorem roots")
  initSearchPath (← findSysroot)
  let env ← importModules #[{ module := `PNP }] {}
  let lines := (← IO.FS.readFile path).splitOn "\n"
  let mut names := #[]
  for line in lines do
    let name := line.toName
    unless (`PNP.Pure).isPrefixOf name && name.toString == line do
      throw (IO.userError s!"Unexpected name {line}")
    let some ci := env.find? name | throw (IO.userError s!"Missing declaration {name}")
    unless ci.isTheorem && !name.isInternal do
      throw (IO.userError s!"Not a public theorem {name}")
    names := names.push name
  LeanExport.dumpEnv env (some names.toList)
