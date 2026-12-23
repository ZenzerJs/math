import M2422Table
namespace ShanDenseSemantics.FanoMinus.M2422
open ShanDenseSearch
def b1 : List (List Mask) := [[2177, 3080], [2177, 3136], [769, 2177], [770, 2177], [776, 2177], [832, 2177]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 48000 in
theorem p1 : (b1.filter (fun B => !hasFourB (seed 5 2 ++ B))) = [[2177, 3080], [769, 2177], [770, 2177], [776, 2177]] := by decide +kernel
#print axioms p1
end ShanDenseSemantics.FanoMinus.M2422
