import M2434RepTable
namespace ShanDenseSemantics.FanoMinus.M2434Census
open ShanDenseSearch
def pr1 : List (List Mask) := [[770, 1153, 2178, 3136], [772, 1153, 2178, 3076], [772, 1153, 2178, 3080], [772, 1153, 2178, 3088], [772, 1153, 2178, 3136], [776, 1153, 2178, 3076], [776, 1153, 2178, 3080]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
theorem filtered1 : (pr1.filter (fun W => !hasFourB (seed 5 3 ++ W))) = [r3,r4,r5,r6] := by decide +kernel
#print axioms filtered1
end ShanDenseSemantics.FanoMinus.M2434Census
