import Referral

open Referral

-- Direct, handoff and removal of the new model on common tapes.
#check Dispatch.old_or_new
#check Dispatch.cause
#check Dispatch.pivotal
#check Dispatch.threshold
#check Dispatch.necessity

-- Permission to refuse with limited inspection.
#check Gate.sharp
#check Gate.must_answer
#check Cube.exception
#check Cube.attain

-- Overlap of two fixed-quota files.
#check Partition.stability
#check Partition.desk_gain

-- Proper panels, including rational fractional matchings.
#check Panels.unique
#check Panels.agreement
#check Tight.test
#check Tight.adaptive
#check Tight.trees
#check Selection.price

-- The finite clock and the counterfactual interruption checklist.
#check Clock.lift_iff
#check Clock.gap
#check Relays.characterize
#check Relays.extremes

#print axioms Dispatch.cause
#print axioms Gate.sharp
#print axioms Partition.desk_gain
#print axioms Tight.trees
#print axioms Selection.price
#print axioms Relays.characterize
#print axioms Clock.lift_iff
-- Terminal tapes, fixed serial numbers and a pooled enumeration of every seed.
#check Seeds.Family.identical
#check Seeds.Family.serial_numbers
#check Seeds.Family.all_seeds
#print axioms Seeds.Family.identical
#print axioms Seeds.Family.serial_numbers

-- Permission with correlated sessions and an imperfect panel audit.
#check Permission.ceiling
#check Permission.safe_iff
#check Permission.refusal_reads_all
#check Permission.early_bound
#check Permission.early_sharp
#check Permission.must_answer
#check Permission.optimum_reads_all
#print axioms Permission.early_bound
#print axioms Permission.optimum_reads_all
