import M2425RepresentativePrune
namespace ShanDenseSemantics.FanoMinus.M2425Census
def exBlock7 : List (List Mask) := [[641, 776, 1160, 2192, 3073], [641, 776, 1160, 2192, 3074], [641, 776, 1160, 2192, 3104], [641, 776, 1160, 2192, 3136], [641, 800, 1160, 2192, 3073], [641, 800, 1160, 2192, 3074], [641, 800, 1160, 2192, 3104]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
theorem exact7 : (exBlock7.filter (fun W => !hasFourB (seed 5 2 ++ W))) = [[641, 776, 1160, 2192, 3073], [641, 776, 1160, 2192, 3074], [641, 800, 1160, 2192, 3073], [641, 800, 1160, 2192, 3074], [641, 800, 1160, 2192, 3104]] := by decide +kernel
#print axioms exact7
end ShanDenseSemantics.FanoMinus.M2425Census
