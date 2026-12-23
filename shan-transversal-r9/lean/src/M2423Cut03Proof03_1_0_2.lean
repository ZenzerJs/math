import M2423Cut03Pin03_1_0
namespace ShanDenseSemantics.FanoMinus.M2423Cut03
open ShanDenseSearch M2523 M2423Literal
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
theorem good03_1_0_2 : turboEval 5 st03_1_0_2 = false := by decide +kernel
#print axioms good03_1_0_2
end ShanDenseSemantics.FanoMinus.M2423Cut03
