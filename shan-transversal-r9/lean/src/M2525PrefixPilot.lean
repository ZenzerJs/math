import M2425RepresentativePrune

namespace ShanDenseSemantics.FanoMinus.M2525PrefixPilot
open M2425Census
theorem pilot_has_no_four :
    hasFourB (seed 5 2 ++ pilot) = false := pilot_noFour
theorem pilot_is_active : pilot ∈ active := pilot_mem
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
theorem pilot_25_eval_false : prefixOrbitEval 5 25 2 5 [pilot] = false := by decide +kernel
#print axioms pilot_has_no_four
#print axioms pilot_is_active
#print axioms pilot_25_eval_false
end ShanDenseSemantics.FanoMinus.M2525PrefixPilot
