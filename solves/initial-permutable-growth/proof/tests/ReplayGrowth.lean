import Lean
import Lean.Replay
open Lean

def project : List String := ["A297789Words", "A297789Counting", "A297789Upper", "A297789Growth", "A297789Extension", "A297789Dyadic", "A297789", "SwapCode", "Diagrams", "Boundary", "Entropy", "RootLimit", "StateSpace", "Horizontal", "Vertical", "Column", "Matrices", "PressureBounds", "TreeCheck", "GrowthTheorem", "Spectral", "A297789RootGrowth"]

unsafe def main : IO Unit := do
  initSearchPath (← findSysroot)
  let imports : Array Import := #[{module := `Mathlib}]
  let (_, s) ← importModulesCore imports |>.run
  let env ← finalizeImport s imports {} 0 false false (isModule := true)
  let mut dict := {}
  for mod in project do
    let file ← findOLean mod.toName
    let parts ← readModuleDataParts #[file]
    let some (data,_) := parts[0]? | throw (IO.userError "empty module")
    for dep in data.imports do
      unless dep.module == `Mathlib || dep.module == `Init || project.contains dep.module.toString do
        throw (IO.userError s!"outside import {dep.module}")
    IO.println s!"reading {mod}, {data.constants.size} declarations"
    for name in data.constNames, ci in data.constants do
      dict := dict.insert name ci
  let checked ← env.replay dict
  let key := `InitialPermutable.Swap.initial_permutable_growth
  IO.println s!"input theorem {dict.contains key} kernel theorem {(checked.toKernelEnv.find? key).isSome}"
  unless (checked.toKernelEnv.find? key).isSome do
    throw (IO.userError "missing theorem")
  IO.println s!"Grouped replay passed for {project.length} modules"
