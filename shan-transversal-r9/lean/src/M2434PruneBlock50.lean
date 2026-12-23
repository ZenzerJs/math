import M2434RepTable
namespace ShanDenseSemantics.FanoMinus.M2434Census
open ShanDenseSearch
def pr50 : List (List Mask) := [[642, 832, 2240, 3074], [642, 832, 2240, 3076], [642, 832, 2240, 3080], [642, 832, 2240, 3088], [642, 1153, 2180, 3074], [642, 1153, 2180, 3080], [642, 1153, 2180, 3088]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
theorem filtered50 : (pr50.filter (fun W => !hasFourB (seed 5 3 ++ W))) = [r98,r99,r100] := by decide +kernel
#print axioms filtered50
end ShanDenseSemantics.FanoMinus.M2434Census
