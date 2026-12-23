import M2434RepTable
namespace ShanDenseSemantics.FanoMinus.M2434Census
open ShanDenseSearch
def pr48 : List (List Mask) := [[642, 772, 2240, 3080], [642, 772, 2240, 3088], [642, 776, 2240, 3073], [642, 776, 2240, 3074], [642, 776, 2240, 3076], [642, 776, 2240, 3080], [642, 776, 2240, 3088]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
theorem filtered48 : (pr48.filter (fun W => !hasFourB (seed 5 3 ++ W))) = [] := by decide +kernel
#print axioms filtered48
end ShanDenseSemantics.FanoMinus.M2434Census
