import Five62Base2
namespace ShanDenseSemantics.FanoMinus.Five62
open ShanDenseSearch
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
theorem leaf2_3 : turboEval 5 t2_3 = false := by decide +kernel
#print axioms leaf2_3
end ShanDenseSemantics.FanoMinus.Five62
