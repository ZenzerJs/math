import M2434RepTable
namespace ShanDenseSemantics.FanoMinus.M2434Census
open ShanDenseSearch
def pr62 : List (List Mask) := [[642, 1160, 2240, 3076], [642, 1160, 2240, 3088], [642, 769, 1160, 2240], [642, 772, 1160, 2240], [642, 776, 1160, 2240], [642, 784, 1160, 2240], [642, 832, 1160, 2240]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
theorem filtered62 : (pr62.filter (fun W => !hasFourB (seed 5 3 ++ W))) = [] := by decide +kernel
#print axioms filtered62
end ShanDenseSemantics.FanoMinus.M2434Census
