import M2434RepTable
namespace ShanDenseSemantics.FanoMinus.M2434Census
open ShanDenseSearch
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
theorem suffix7 : suffixEval r7 = false := by decide +kernel
#print axioms suffix7
end ShanDenseSemantics.FanoMinus.M2434Census
