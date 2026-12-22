import Lean
import Referee

open Lean Elab Command

/- Require all proof modules to rely only on standard Lean axioms.
    Use module provenance so private helper lemmas are checked too. -/
set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let allowed := [`propext, `Classical.choice, `Quot.sound]
  let mut total : Nat := 0
  for (name, info) in env.constants do
    let some idx := env.getModuleIdxFor? name | continue
    let mod := env.header.moduleNames[idx.toNat]!
    unless (`Referee).isPrefixOf mod do continue
    if info.isAxiom then throwError "Unproved declaration: {name}"
    if info.isTheorem then
      let deps ← collectAxioms name
      for dep in deps do
        unless allowed.contains dep do throwError "{name} relies on {dep}"
      total := total + 1
  if total == 0 then throwError "No imported theorems"
  logInfo m!"Checked axiom dependencies of {total} compiled theorem declarations, including generated helpers."
  let functions := [`Referee.Questions.run, `Referee.Majority.vote,
    `Referee.PermutationDesk.adaptive, `Referee.PermutationDesk.appointments]
  for name in functions do
    let some (.defnInfo info) := env.find? name
      | throwError "Missing decoder or interpreter {name}"
    unless info.safety == .safe do throwError "Unexpected definition safety for {name}"
    let deps ← collectAxioms name
    for dep in deps do
      unless allowed.contains dep do throwError "{name} relies on {dep}"
  logInfo m!"Checked the tree interpreter and three decoder definitions."
