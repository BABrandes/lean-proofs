import ExergyHarvestRatio
import Lean.Util.CollectAxioms

/-! Check imported project declarations, including their transitive dependencies.
An unused local axiom also fails the audit. -/
open Lean in
run_cmd do
  let env ← getEnv
  -- Check the files on disk too, so a missing import cannot hide a section.
  for file in ← System.FilePath.walkDir "ExergyHarvestRatio" do
    if file.extension == some "lean" then
      let mod := (file.withExtension "").components.foldl Name.str Name.anonymous
      unless env.header.moduleNames.contains mod do
        throwError "Missing module {mod}. Import it from ExergyHarvestRatio.lean."
  let allowed := [`propext, `Classical.choice, `Quot.sound]
  -- Visit shared Mathlib dependencies only once across all declarations.
  let mut checked : CollectAxioms.State := {}
  let mut count := 0
  for mod in env.header.moduleNames, data in env.header.moduleData do
    unless (`ExergyHarvestRatio).isPrefixOf mod do continue
    for decl in data.constants do
      -- Compiler specializations are unsafe and cannot participate in kernel proofs.
      if decl.isUnsafe then continue
      if decl.isTheorem then count := count + 1
      let (_, next) := ((CollectAxioms.collect decl.name).run env).run checked
      checked := next
      for dep in checked.axioms do
        unless allowed.contains dep do
          throwError "{decl.name} in {mod} depends on disallowed axiom {dep}"
  if count == 0 then throwError "No theorems found. Check the imports in ExergyHarvestRatio.lean."
  logInfo m!"Axiom audit passed for ExergyHarvestRatio ({count} theorem declarations, including generated ones). Dependencies: {checked.axioms}"
