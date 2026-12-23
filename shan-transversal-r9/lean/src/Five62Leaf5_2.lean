import Five62Base5
namespace ShanDenseSemantics.FanoMinus.Five62
open ShanDenseSearch
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
theorem leaf5_2 : turboEval 5 t5_2 = false := by decide +kernel
#print axioms leaf5_2
end ShanDenseSemantics.FanoMinus.Five62
