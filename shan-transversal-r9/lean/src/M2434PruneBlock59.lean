import M2434RepTable
namespace ShanDenseSemantics.FanoMinus.M2434Census
open ShanDenseSearch
def pr59 : List (List Mask) := [[642, 1156, 2240, 3074], [642, 1156, 2240, 3080], [642, 1156, 2240, 3088], [642, 769, 1156, 2240], [642, 772, 1156, 2240], [642, 776, 1156, 2240], [642, 784, 1156, 2240]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
theorem filtered59 : (pr59.filter (fun W => !hasFourB (seed 5 3 ++ W))) = [] := by decide +kernel
#print axioms filtered59
end ShanDenseSemantics.FanoMinus.M2434Census
