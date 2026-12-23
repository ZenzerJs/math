import M2434RepTable
namespace ShanDenseSemantics.FanoMinus.M2434Census
open ShanDenseSearch
def pr68 : List (List Mask) := [[704, 1153, 2192, 3080], [704, 1153, 2192, 3104], [704, 1153, 2192, 3136], [704, 769, 1153, 2192], [704, 770, 1153, 2192], [704, 776, 1153, 2192], [704, 784, 1153, 2192]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
theorem filtered68 : (pr68.filter (fun W => !hasFourB (seed 5 3 ++ W))) = [] := by decide +kernel
#print axioms filtered68
end ShanDenseSemantics.FanoMinus.M2434Census
