import M2425RepresentativePrune
namespace ShanDenseSemantics.FanoMinus.M2425Census
def exBlock6 : List (List Mask) := [[641, 832, 1154, 2240, 3076], [641, 832, 1154, 2240, 3080], [641, 770, 1160, 2192, 3073], [641, 770, 1160, 2192, 3074], [641, 770, 1160, 2192, 3076], [641, 770, 1160, 2192, 3104], [641, 770, 1160, 2192, 3136]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
theorem exact6 : (exBlock6.filter (fun W => !hasFourB (seed 5 2 ++ W))) = [[641, 770, 1160, 2192, 3074], [641, 770, 1160, 2192, 3104]] := by decide +kernel
#print axioms exact6
end ShanDenseSemantics.FanoMinus.M2425Census
