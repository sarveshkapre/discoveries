import Example
import Stress

/-!
# Comparing two local builds

Set OLD_PROOF to the earlier build directory and import the new edition. Read only trusted
local outputs from the same Lean release. Compare the kernel types of the old
externally named constants, top-level argument names and binder kinds. Also compare
the bodies of definitions, excluding proofs. Private and internal auxiliaries are outside this test.
-/

open Lean

private def externalName (n : Name) : Bool :=
  !(n.isInternal || n.isImplementationDetail || isPrivateName n)

private def binders : Expr → List (Name × BinderInfo)
  | .forallE n _ body bi => (n.eraseMacroScopes, bi) :: binders body
  | _ => []

-- The earlier proof forced this generated equation while unfolding the list of edges.
private theorem cycle_edges :
    Seven.edges = [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 6), (6, 0)] :=
  Seven.edges.eq_1

run_cmd do
  let some old ← IO.getEnv "OLD_PROOF"
    | throwError "Set OLD_PROOF to the directory of the original compiled modules"
  let env ← getEnv
  let modules := ["ShannonBase", "Online", "Coverage", "History", "Lower", "Linear",
    "Packed", "Cert", "Tables", "Cases0", "Cases1", "Cases2", "Cases3", "Cases4",
    "Cases5", "All", "Stress", "PathOnline", "PathLower", "ArrivalModel", "Reports",
    "WholeCycle", "Keys", "Views", "Unified", "OneDealer", "Example"]
  let mut count := 0
  let mut bodies := 0
  let mut failures := 0
  for mod in modules do
    let (a, _) ← readModuleData (System.FilePath.mk old / (mod ++ ".olean"))
    for c in a.constants do
      unless externalName c.name do continue
      let some d := env.find? c.name
        | throwError "Missing {c.name} from {mod}"
      if c.type != d.type || binders c.type != binders d.type || c.levelParams != d.levelParams then
        IO.println s!"Changed type or binder at {c.name}"
        failures := failures + 1
      count := count + 1
      match c, d with
      | .defnInfo lhs, .defnInfo rhs =>
        bodies := bodies + 1
        if lhs.value != rhs.value then
          IO.println s!"Changed definition at {c.name}"
          failures := failures + 1
      | .defnInfo _, _ => throwError "Lost definition at {c.name}"
      | _, _ => pure ()
  IO.println s!"{modules.length} modules, {count} declarations, {bodies} definition bodies."
  if failures > 0 then throwError "{failures} interface changes"
