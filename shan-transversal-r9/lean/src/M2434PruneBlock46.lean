import M2434RepTable
namespace ShanDenseSemantics.FanoMinus.M2434Census
open ShanDenseSearch
def pr46 : List (List Mask) := [[642, 784, 2192, 3074], [642, 784, 2192, 3076], [642, 784, 2192, 3136], [642, 800, 2192, 3076], [642, 800, 2192, 3136], [642, 832, 2192, 3136], [642, 769, 2240, 3073]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
theorem filtered46 : (pr46.filter (fun W => !hasFourB (seed 5 3 ++ W))) = [] := by decide +kernel
#print axioms filtered46
end ShanDenseSemantics.FanoMinus.M2434Census
