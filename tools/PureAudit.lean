import Lean
import PNP
open Lean

run_cmd do
  let env ← getEnv
  let mut total : Nat := 0
  let mut names : Array String := #[]
  for (name, ci) in env.constants do
    let some mod := env.getModuleIdxFor? name | continue
    if !(`PNP).isPrefixOf env.header.moduleNames[mod.toNat]! then continue
    total := total + 1
    let dependencies ← collectAxioms name
    if !dependencies.isEmpty then throwError m!"{name} requires {dependencies}"
    if ci.isTheorem && !name.isInternal && (`PNP.Pure).isPrefixOf name then
      names := names.push name.toString
  IO.println s!"Checked {total}"
  for name in names.qsort (· < ·) do IO.println name
