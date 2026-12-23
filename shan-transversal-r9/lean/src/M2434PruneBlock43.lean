import M2434RepTable
namespace ShanDenseSemantics.FanoMinus.M2434Census
open ShanDenseSearch
def pr43 : List (List Mask) := [[642, 776, 2180, 3088], [642, 776, 2180, 3136], [642, 784, 2180, 3088], [642, 784, 2180, 3104], [642, 784, 2180, 3136], [642, 832, 2180, 3136], [642, 769, 2192, 3073]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
theorem filtered43 : (pr43.filter (fun W => !hasFourB (seed 5 3 ++ W))) = [r90,r91] := by decide +kernel
#print axioms filtered43
end ShanDenseSemantics.FanoMinus.M2434Census
