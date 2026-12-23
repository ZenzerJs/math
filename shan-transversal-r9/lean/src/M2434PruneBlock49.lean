import M2434RepTable
namespace ShanDenseSemantics.FanoMinus.M2434Census
open ShanDenseSearch
def pr49 : List (List Mask) := [[642, 784, 2240, 3073], [642, 784, 2240, 3074], [642, 784, 2240, 3076], [642, 784, 2240, 3080], [642, 784, 2240, 3088], [642, 784, 2240, 3104], [642, 832, 2240, 3073]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
theorem filtered49 : (pr49.filter (fun W => !hasFourB (seed 5 3 ++ W))) = [] := by decide +kernel
#print axioms filtered49
end ShanDenseSemantics.FanoMinus.M2434Census
