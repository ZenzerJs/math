import M2435Pin3_5
namespace ShanDenseSemantics.FanoMinus.M2435N
open ShanDenseSearch
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
theorem no3_5_4 : turboEval 5 q3_5_4 = false := by decide +kernel
#print axioms no3_5_4
end ShanDenseSemantics.FanoMinus.M2435N
