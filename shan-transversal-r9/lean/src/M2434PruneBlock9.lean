import M2434RepTable
namespace ShanDenseSemantics.FanoMinus.M2434Census
open ShanDenseSearch
def pr9 : List (List Mask) := [[770, 1153, 2240, 3076], [770, 1153, 2240, 3080], [770, 1153, 2240, 3088], [776, 1153, 2240, 3074], [776, 1153, 2240, 3080], [776, 1153, 2240, 3088], [784, 1153, 2240, 3074]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
theorem filtered9 : (pr9.filter (fun W => !hasFourB (seed 5 3 ++ W))) = [] := by decide +kernel
#print axioms filtered9
end ShanDenseSemantics.FanoMinus.M2434Census
