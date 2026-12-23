import M2434RepTable
namespace ShanDenseSemantics.FanoMinus.M2434Census
open ShanDenseSearch
def pr64 : List (List Mask) := [[642, 776, 1168, 2208], [642, 784, 1168, 2208], [642, 832, 1168, 2208], [642, 1168, 2240, 3073], [642, 1168, 2240, 3074], [642, 1168, 2240, 3076], [642, 1168, 2240, 3080]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
theorem filtered64 : (pr64.filter (fun W => !hasFourB (seed 5 3 ++ W))) = [r152,r153] := by decide +kernel
#print axioms filtered64
end ShanDenseSemantics.FanoMinus.M2434Census
