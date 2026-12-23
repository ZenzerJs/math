import M2434RepTable
namespace ShanDenseSemantics.FanoMinus.M2434Census
open ShanDenseSearch
def pr61 : List (List Mask) := [[642, 772, 1160, 2192], [642, 776, 1160, 2192], [642, 784, 1160, 2192], [642, 800, 1160, 2192], [642, 832, 1160, 2192], [642, 1160, 2240, 3073], [642, 1160, 2240, 3074]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
theorem filtered61 : (pr61.filter (fun W => !hasFourB (seed 5 3 ++ W))) = [r142,r143,r144,r145] := by decide +kernel
#print axioms filtered61
end ShanDenseSemantics.FanoMinus.M2434Census
