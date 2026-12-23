import M2526Pin3_4
namespace ShanDenseSemantics.FanoMinus.M2526Next
open ShanDenseSearch
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
theorem l3_3_4_2 : turboEval 5 z3_4_2 = false := by decide +kernel
#print axioms l3_3_4_2
end ShanDenseSemantics.FanoMinus.M2526Next
