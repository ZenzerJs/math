import M2434RepTable
namespace ShanDenseSemantics.FanoMinus.M2434Census
open ShanDenseSearch
def pr58 : List (List Mask) := [[642, 769, 1156, 2192], [642, 772, 1156, 2192], [642, 776, 1156, 2192], [642, 784, 1156, 2192], [642, 800, 1156, 2192], [642, 832, 1156, 2192], [642, 1156, 2240, 3073]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
theorem filtered58 : (pr58.filter (fun W => !hasFourB (seed 5 3 ++ W))) = [r132,r133,r134,r135,r136] := by decide +kernel
#print axioms filtered58
end ShanDenseSemantics.FanoMinus.M2434Census
