import Lean
import LeanExport.Basic

open Lean

/-!
# Index every project declaration and export its entire safe fragment

Read compiled PNP imports into a separate environment. Keep the full
Name structure in the roster, including private names and inaccessible
names. No tool definitions become part of the proof environment.
-/

private def components : Name → List Json
  | .anonymous => []
  | .str p s => Json.str s :: components p
  | .num p i => toJson i :: components p

private def category : ConstantInfo → String
  | .thmInfo _ => "thm"
  | .defnInfo _ => "def"
  | .inductInfo _ => "types"
  | .ctorInfo _ => "ctors"
  | .recInfo _ => "recs"
  | .opaqueInfo _ => "opaque"
  | .axiomInfo _ => "axiom"
  | .quotInfo _ => "quot"

def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "Pass a filename for the declaration roster")
  initSearchPath (← findSysroot)
  let env ← importModules #[{ module := `PNP }] {}
  let mut selected : Array Name := #[]
  for (name, _) in env.constants do
    let some mod := env.getModuleIdxFor? name | continue
    if (`PNP).isPrefixOf env.header.moduleNames[mod.toNat]! then
      selected := selected.push name
  let names := selected.qsort Name.lt
  let mut rows := #[]
  let mut safe : Array Name := #[]
  for name in names do
    let some ci := env.find? name | throw (IO.userError "Missing selected declaration")
    let mod := env.getModuleIdxFor? name |>.get!
    if ci.isUnsafe || ci.isPartial then
      let some base := env.find? name.getPrefix
        | throw (IO.userError s!"Compiler helper without a parent {name}")
      if base.isUnsafe || base.isPartial || !base.isDefinition ||
          base.type != ci.type || base.levelParams != ci.levelParams then
        throw (IO.userError s!"Unmatched compiler helper {name}")
    else
      safe := safe.push name
    let entry := Json.mkObj [
      ("unsafe", toJson ci.isUnsafe),
      ("partial", toJson ci.isPartial),
      ("path", toJson (components name).reverse),
      ("kind", toJson (category ci)),
      ("module", toJson env.header.moduleNames[mod.toNat]!.toString)]
    rows := rows.push entry
  IO.FS.writeFile path ((Json.arr rows).compress ++ "\n")
  let first := (safe.filter fun n =>
    (env.find? n).get!.isTheorem && !n.isInternal && (`PNP.Pure).isPrefixOf n).qsort
    (fun a b => a.toString < b.toString)
  LeanExport.dumpEnv env (some (first.toList ++ safe.toList))
