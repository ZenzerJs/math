import M2434RepTable
namespace ShanDenseSemantics.FanoMinus.M2434Census
open ShanDenseSearch
def pr55 : List (List Mask) := [[642, 1153, 2240, 3080], [642, 1153, 2240, 3088], [642, 769, 1153, 2240], [642, 772, 1153, 2240], [642, 776, 1153, 2240], [642, 784, 1153, 2240], [642, 832, 1153, 2240]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
theorem filtered55 : (pr55.filter (fun W => !hasFourB (seed 5 3 ++ W))) = [] := by decide +kernel
#print axioms filtered55
end ShanDenseSemantics.FanoMinus.M2434Census
