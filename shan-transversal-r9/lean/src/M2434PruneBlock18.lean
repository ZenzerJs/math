import M2434RepTable
namespace ShanDenseSemantics.FanoMinus.M2434Census
open ShanDenseSearch
def pr18 : List (List Mask) := [[772, 1154, 2240, 3088], [776, 1154, 2240, 3073], [776, 1154, 2240, 3076], [776, 1154, 2240, 3080], [776, 1154, 2240, 3088], [784, 1154, 2240, 3073], [784, 1154, 2240, 3076]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
theorem filtered18 : (pr18.filter (fun W => !hasFourB (seed 5 3 ++ W))) = [] := by decide +kernel
#print axioms filtered18
end ShanDenseSemantics.FanoMinus.M2434Census
