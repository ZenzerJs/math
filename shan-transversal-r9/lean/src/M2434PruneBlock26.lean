import M2434RepTable
namespace ShanDenseSemantics.FanoMinus.M2434Census
open ShanDenseSearch
def pr26 : List (List Mask) := [[641, 770, 2192, 3136], [641, 776, 2192, 3073], [641, 776, 2192, 3074], [641, 776, 2192, 3080], [641, 776, 2192, 3104], [641, 776, 2192, 3136], [641, 784, 2192, 3073]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
theorem filtered26 : (pr26.filter (fun W => !hasFourB (seed 5 3 ++ W))) = [r44,r45,r46,r47] := by decide +kernel
#print axioms filtered26
end ShanDenseSemantics.FanoMinus.M2434Census
