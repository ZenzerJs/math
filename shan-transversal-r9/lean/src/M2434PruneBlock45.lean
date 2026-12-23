import M2434RepTable
namespace ShanDenseSemantics.FanoMinus.M2434Census
open ShanDenseSearch
def pr45 : List (List Mask) := [[642, 772, 2192, 3076], [642, 772, 2192, 3104], [642, 772, 2192, 3136], [642, 776, 2192, 3073], [642, 776, 2192, 3074], [642, 776, 2192, 3076], [642, 776, 2192, 3136]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
theorem filtered45 : (pr45.filter (fun W => !hasFourB (seed 5 3 ++ W))) = [r94,r95,r96,r97] := by decide +kernel
#print axioms filtered45
end ShanDenseSemantics.FanoMinus.M2434Census
