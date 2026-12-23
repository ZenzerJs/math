import M2526Pin3_3
namespace ShanDenseSemantics.FanoMinus.M2526Next
open ShanDenseSearch
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
theorem l3_3_3_3 : turboEval 5 z3_3_3 = false := by decide +kernel
#print axioms l3_3_3_3
end ShanDenseSemantics.FanoMinus.M2526Next
