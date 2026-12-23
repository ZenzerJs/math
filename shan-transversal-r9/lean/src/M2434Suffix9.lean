import M2434RepTable
namespace ShanDenseSemantics.FanoMinus.M2434Census
open ShanDenseSearch
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
theorem suffix9 : suffixEval r9 = false := by decide +kernel
#print axioms suffix9
end ShanDenseSemantics.FanoMinus.M2434Census
