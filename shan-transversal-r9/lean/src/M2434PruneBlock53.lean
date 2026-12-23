import M2434RepTable
namespace ShanDenseSemantics.FanoMinus.M2434Census
open ShanDenseSearch
def pr53 : List (List Mask) := [[642, 832, 1153, 2184], [642, 1153, 2192, 3074], [642, 1153, 2192, 3076], [642, 1153, 2192, 3080], [642, 1153, 2192, 3104], [642, 1153, 2192, 3136], [642, 769, 1153, 2192]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
theorem filtered53 : (pr53.filter (fun W => !hasFourB (seed 5 3 ++ W))) = [r112,r113,r114,r115,r116] := by decide +kernel
#print axioms filtered53
end ShanDenseSemantics.FanoMinus.M2434Census
