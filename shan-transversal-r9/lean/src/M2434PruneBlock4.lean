import M2434RepTable
namespace ShanDenseSemantics.FanoMinus.M2434Census
open ShanDenseSearch
def pr4 : List (List Mask) := [[770, 1153, 2184, 3074], [770, 1153, 2184, 3076], [770, 1153, 2184, 3088], [770, 1153, 2184, 3136], [832, 1153, 2184, 3074], [832, 1153, 2184, 3136], [769, 1153, 2192, 3074]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
theorem filtered4 : (pr4.filter (fun W => !hasFourB (seed 5 3 ++ W))) = [r9] := by decide +kernel
#print axioms filtered4
end ShanDenseSemantics.FanoMinus.M2434Census
