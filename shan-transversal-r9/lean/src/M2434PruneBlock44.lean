import M2434RepTable
namespace ShanDenseSemantics.FanoMinus.M2434Census
open ShanDenseSearch
def pr44 : List (List Mask) := [[642, 769, 2192, 3074], [642, 769, 2192, 3076], [642, 769, 2192, 3080], [642, 769, 2192, 3104], [642, 769, 2192, 3136], [642, 772, 2192, 3073], [642, 772, 2192, 3074]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
theorem filtered44 : (pr44.filter (fun W => !hasFourB (seed 5 3 ++ W))) = [r92,r93] := by decide +kernel
#print axioms filtered44
end ShanDenseSemantics.FanoMinus.M2434Census
