import M2423Cut15Pin15_1_1
namespace ShanDenseSemantics.FanoMinus.M2423Cut15
open ShanDenseSearch M2523 M2423Literal
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
theorem good15_1_1_1 : turboEval 5 st15_1_1_1 = false := by decide +kernel
#print axioms good15_1_1_1
end ShanDenseSemantics.FanoMinus.M2423Cut15
