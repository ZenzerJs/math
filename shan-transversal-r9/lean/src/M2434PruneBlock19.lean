import M2434RepTable
namespace ShanDenseSemantics.FanoMinus.M2434Census
open ShanDenseSearch
def pr19 : List (List Mask) := [[784, 1154, 2240, 3080], [784, 1154, 2240, 3088], [784, 1154, 2240, 3104], [832, 1154, 2240, 3073], [832, 1154, 2240, 3076], [832, 1154, 2240, 3080], [832, 1154, 2240, 3088]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
theorem filtered19 : (pr19.filter (fun W => !hasFourB (seed 5 3 ++ W))) = [] := by decide +kernel
#print axioms filtered19
end ShanDenseSemantics.FanoMinus.M2434Census
