import M2434RepTable
namespace ShanDenseSemantics.FanoMinus.M2434Census
open ShanDenseSearch
def pr30 : List (List Mask) := [[641, 776, 2240, 3080], [641, 776, 2240, 3088], [641, 784, 2240, 3073], [641, 784, 2240, 3074], [641, 784, 2240, 3080], [641, 784, 2240, 3088], [641, 784, 2240, 3104]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
theorem filtered30 : (pr30.filter (fun W => !hasFourB (seed 5 3 ++ W))) = [] := by decide +kernel
#print axioms filtered30
end ShanDenseSemantics.FanoMinus.M2434Census
