import M2434RepTable
namespace ShanDenseSemantics.FanoMinus.M2434Census
open ShanDenseSearch
def pr66 : List (List Mask) := [[704, 1153, 2178, 3076], [704, 1153, 2178, 3080], [704, 1153, 2178, 3088], [704, 1153, 2178, 3136], [704, 769, 1153, 2178], [704, 770, 1153, 2178], [704, 772, 1153, 2178]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
theorem filtered66 : (pr66.filter (fun W => !hasFourB (seed 5 3 ++ W))) = [] := by decide +kernel
#print axioms filtered66
end ShanDenseSemantics.FanoMinus.M2434Census
