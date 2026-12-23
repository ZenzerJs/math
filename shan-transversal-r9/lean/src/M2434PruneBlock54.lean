import M2434RepTable
namespace ShanDenseSemantics.FanoMinus.M2434Census
open ShanDenseSearch
def pr54 : List (List Mask) := [[642, 772, 1153, 2192], [642, 776, 1153, 2192], [642, 784, 1153, 2192], [642, 800, 1153, 2192], [642, 832, 1153, 2192], [642, 1153, 2240, 3074], [642, 1153, 2240, 3076]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
theorem filtered54 : (pr54.filter (fun W => !hasFourB (seed 5 3 ++ W))) = [r117,r118,r119,r120] := by decide +kernel
#print axioms filtered54
end ShanDenseSemantics.FanoMinus.M2434Census
