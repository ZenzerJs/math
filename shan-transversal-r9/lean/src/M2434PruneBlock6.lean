import M2434RepTable
namespace ShanDenseSemantics.FanoMinus.M2434Census
open ShanDenseSearch
def pr6 : List (List Mask) := [[770, 1153, 2192, 3136], [776, 1153, 2192, 3074], [776, 1153, 2192, 3080], [776, 1153, 2192, 3104], [776, 1153, 2192, 3136], [784, 1153, 2192, 3074], [784, 1153, 2192, 3080]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
theorem filtered6 : (pr6.filter (fun W => !hasFourB (seed 5 3 ++ W))) = [r14,r15] := by decide +kernel
#print axioms filtered6
end ShanDenseSemantics.FanoMinus.M2434Census
