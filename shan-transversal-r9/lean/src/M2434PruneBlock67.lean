import M2434RepTable
namespace ShanDenseSemantics.FanoMinus.M2434Census
open ShanDenseSearch
def pr67 : List (List Mask) := [[704, 776, 1153, 2178], [704, 784, 1153, 2178], [704, 1153, 2184, 3074], [704, 1153, 2184, 3136], [704, 769, 1153, 2184], [704, 770, 1153, 2184], [704, 1153, 2192, 3074]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
theorem filtered67 : (pr67.filter (fun W => !hasFourB (seed 5 3 ++ W))) = [] := by decide +kernel
#print axioms filtered67
end ShanDenseSemantics.FanoMinus.M2434Census
