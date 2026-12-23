import M2434RepTable
namespace ShanDenseSemantics.FanoMinus.M2434Census
open ShanDenseSearch
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
theorem suffix21 : suffixEval r21 = false := by decide +kernel
#print axioms suffix21
end ShanDenseSemantics.FanoMinus.M2434Census
