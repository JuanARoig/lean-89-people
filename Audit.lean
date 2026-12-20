import Lean
import EightyNine

open Lean

-- Inspect every theorem and axiom in every project library module, including
-- generated lemmas. The executable and the empirical tests are separate.
run_cmd do
  let env ← getEnv
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let mut checked : Nat := 0
  for mod in #[`Priority, `Apportion, `Census, `Threshold, `NextSeat, `Sensitivity, `Order, `EightyNine] do
    let some idx := env.getModuleIdx? mod | throwError "Missing module {mod}"
    for c in env.header.moduleData[idx.toNat]!.constants do
      if c.isTheorem || c.isAxiom then
        let deps ← collectAxioms c.name
        for ax in deps do
          unless allowed.contains ax do
            throwError "{c.name} depends on forbidden axiom {ax}"
        checked := checked + 1
  if checked == 0 then throwError "No theorems found"
  logInfo m!"Checked axiom dependencies of {checked} declarations."

#print axioms House.allocate_valid
#print axioms House.certificate_sound
#print axioms House.every_state_matches
#print axioms House.seats_435_and_436
#print axioms House.exact_exchange
#print axioms House.eighty_nine
#print axioms House.change_possible_iff
#print axioms House.third_state_iff
#print axioms House.ranks_exact
#print axioms House.no_skipped_priority
#print axioms House.statewide_threshold
#print axioms House.boundary_ties
