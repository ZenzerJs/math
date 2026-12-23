import M2434RepTable
namespace ShanDenseSemantics.FanoMinus.M2434Census
open ShanDenseSearch
def pr17 : List (List Mask) := [[770, 1154, 2240, 3073], [770, 1154, 2240, 3076], [770, 1154, 2240, 3080], [770, 1154, 2240, 3088], [772, 1154, 2240, 3073], [772, 1154, 2240, 3076], [772, 1154, 2240, 3080]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
theorem filtered17 : (pr17.filter (fun W => !hasFourB (seed 5 3 ++ W))) = [] := by decide +kernel
#print axioms filtered17
end ShanDenseSemantics.FanoMinus.M2434Census
