import External.Influence.Stopping
import AaronsonAmbainis.DetBij.Bijection

open Lean Elab Command

/- Audit every theorem in the new modules and the imported determinant
modules, including generated helpers, by their originating module. -/
set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let allowed := [`propext, `Classical.choice, `Quot.sound]
  let mut ours : Nat := 0
  let mut aa : Nat := 0
  for (name, info) in env.constants do
    let some idx := env.getModuleIdxFor? name | continue
    let mod := env.header.moduleNames[idx.toNat]!
    let localResult := (`External.Influence).isPrefixOf mod
    let sourceResult := (`AaronsonAmbainis).isPrefixOf mod
    unless localResult || sourceResult do continue
    if info.isAxiom then throwError "Unproved declaration {name}"
    if info.isTheorem then
      let deps ← collectAxioms name
      for dep in deps do
        unless allowed.contains dep do throwError "{name} relies on {dep}"
      if localResult then ours := ours + 1 else aa := aa + 1
  if ours == 0 || aa == 0 then throwError "Missing theorems"
  logInfo m!"Axiom check passed for {ours} local and {aa} upstream theorem declarations."

#print axioms AaronsonAmbainis.detInequality
#print axioms RefusalAA.brackets
#print axioms RefusalAA.Trial.certificate
#print axioms RefusalAA.Process.missing_grade
#print axioms RefusalAA.Process.a_panel
#print axioms RefusalAA.Process.half

