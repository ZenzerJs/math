import M2434RepTable
namespace ShanDenseSemantics.FanoMinus.M2434Census
open ShanDenseSearch
def pr38 : List (List Mask) := [[641, 832, 1160, 2192], [641, 1160, 2240, 3073], [641, 1160, 2240, 3074], [641, 1160, 2240, 3088], [641, 770, 1160, 2240], [641, 776, 1160, 2240], [641, 784, 1160, 2240]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
theorem filtered38 : (pr38.filter (fun W => !hasFourB (seed 5 3 ++ W))) = [] := by decide +kernel
#print axioms filtered38
end ShanDenseSemantics.FanoMinus.M2434Census
