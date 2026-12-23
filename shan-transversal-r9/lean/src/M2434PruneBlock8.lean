import M2434RepTable
namespace ShanDenseSemantics.FanoMinus.M2434Census
open ShanDenseSearch
def pr8 : List (List Mask) := [[832, 1153, 2192, 3080], [832, 1153, 2192, 3104], [832, 1153, 2192, 3136], [769, 1153, 2240, 3074], [769, 1153, 2240, 3080], [769, 1153, 2240, 3088], [770, 1153, 2240, 3074]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
theorem filtered8 : (pr8.filter (fun W => !hasFourB (seed 5 3 ++ W))) = [] := by decide +kernel
#print axioms filtered8
end ShanDenseSemantics.FanoMinus.M2434Census
