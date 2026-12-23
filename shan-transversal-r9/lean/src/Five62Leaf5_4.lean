import Five62Base5
namespace ShanDenseSemantics.FanoMinus.Five62
open ShanDenseSearch
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
theorem leaf5_4 : turboEval 5 t5_4 = false := by decide +kernel
#print axioms leaf5_4
end ShanDenseSemantics.FanoMinus.Five62
