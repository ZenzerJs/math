import M2423Cut04Pin04_0
namespace ShanDenseSemantics.FanoMinus.M2423Cut04
open ShanDenseSearch M2523 M2423Literal
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
theorem good04_0_0 : turboEval 5 st04_0_0 = false := by decide +kernel
#print axioms good04_0_0
end ShanDenseSemantics.FanoMinus.M2423Cut04
