import M2434RepTable
namespace ShanDenseSemantics.FanoMinus.M2434Census
open ShanDenseSearch
def pr60 : List (List Mask) := [[642, 832, 1156, 2240], [642, 1160, 2192, 3073], [642, 1160, 2192, 3074], [642, 1160, 2192, 3076], [642, 1160, 2192, 3104], [642, 1160, 2192, 3136], [642, 769, 1160, 2192]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
theorem filtered60 : (pr60.filter (fun W => !hasFourB (seed 5 3 ++ W))) = [r137,r138,r139,r140,r141] := by decide +kernel
#print axioms filtered60
end ShanDenseSemantics.FanoMinus.M2434Census
