import Five62Base4
namespace ShanDenseSemantics.FanoMinus.Five62
open ShanDenseSearch
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
theorem leaf4_3 : turboEval 5 t4_3 = false := by decide +kernel
#print axioms leaf4_3
end ShanDenseSemantics.FanoMinus.Five62
