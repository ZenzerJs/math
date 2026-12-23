import M2423Cut10Pin10_1_2
namespace ShanDenseSemantics.FanoMinus.M2423Cut10
open ShanDenseSearch M2523 M2423Literal
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
theorem good10_1_2_1 : turboEval 5 st10_1_2_1 = false := by decide +kernel
#print axioms good10_1_2_1
end ShanDenseSemantics.FanoMinus.M2423Cut10
