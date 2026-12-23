import M2434RepTable
namespace ShanDenseSemantics.FanoMinus.M2434Census
open ShanDenseSearch
def pr47 : List (List Mask) := [[642, 769, 2240, 3074], [642, 769, 2240, 3076], [642, 769, 2240, 3080], [642, 769, 2240, 3088], [642, 772, 2240, 3073], [642, 772, 2240, 3074], [642, 772, 2240, 3076]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
theorem filtered47 : (pr47.filter (fun W => !hasFourB (seed 5 3 ++ W))) = [] := by decide +kernel
#print axioms filtered47
end ShanDenseSemantics.FanoMinus.M2434Census
