import M2434RepTable
namespace ShanDenseSemantics.FanoMinus.M2434Census
open ShanDenseSearch
def pr63 : List (List Mask) := [[642, 1168, 2208, 3073], [642, 1168, 2208, 3074], [642, 1168, 2208, 3076], [642, 1168, 2208, 3080], [642, 1168, 2208, 3136], [642, 769, 1168, 2208], [642, 772, 1168, 2208]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
theorem filtered63 : (pr63.filter (fun W => !hasFourB (seed 5 3 ++ W))) = [r146,r147,r148,r149,r150,r151] := by decide +kernel
#print axioms filtered63
end ShanDenseSemantics.FanoMinus.M2434Census
