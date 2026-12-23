import M2435Pin3_2
namespace ShanDenseSemantics.FanoMinus.M2435N
open ShanDenseSearch
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
theorem no3_2_5 : turboEval 5 q3_2_5 = false := by decide +kernel
#print axioms no3_2_5
end ShanDenseSemantics.FanoMinus.M2435N
