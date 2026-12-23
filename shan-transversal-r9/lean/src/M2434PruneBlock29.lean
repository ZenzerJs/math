import M2434RepTable
namespace ShanDenseSemantics.FanoMinus.M2434Census
open ShanDenseSearch
def pr29 : List (List Mask) := [[641, 770, 2240, 3073], [641, 770, 2240, 3074], [641, 770, 2240, 3076], [641, 770, 2240, 3080], [641, 770, 2240, 3088], [641, 776, 2240, 3073], [641, 776, 2240, 3074]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
theorem filtered29 : (pr29.filter (fun W => !hasFourB (seed 5 3 ++ W))) = [] := by decide +kernel
#print axioms filtered29
end ShanDenseSemantics.FanoMinus.M2434Census
