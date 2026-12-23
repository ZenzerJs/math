import M2434RepTable
namespace ShanDenseSemantics.FanoMinus.M2434Census
open ShanDenseSearch
def pr15 : List (List Mask) := [[770, 1154, 2192, 3104], [770, 1154, 2192, 3136], [772, 1154, 2192, 3073], [772, 1154, 2192, 3076], [772, 1154, 2192, 3080], [772, 1154, 2192, 3104], [772, 1154, 2192, 3136]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
theorem filtered15 : (pr15.filter (fun W => !hasFourB (seed 5 3 ++ W))) = [r29,r30] := by decide +kernel
#print axioms filtered15
end ShanDenseSemantics.FanoMinus.M2434Census
