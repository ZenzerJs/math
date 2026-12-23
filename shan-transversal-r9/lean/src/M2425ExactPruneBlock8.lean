import M2425RepresentativePrune
namespace ShanDenseSemantics.FanoMinus.M2425Census
def exBlock8 : List (List Mask) := [[641, 800, 1160, 2192, 3136], [641, 832, 1160, 2192, 3073], [641, 832, 1160, 2192, 3074], [641, 832, 1160, 2192, 3104], [641, 832, 1160, 2192, 3136], [641, 770, 1160, 2240, 3073], [641, 770, 1160, 2240, 3074]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
theorem exact8 : (exBlock8.filter (fun W => !hasFourB (seed 5 2 ++ W))) = [] := by decide +kernel
#print axioms exact8
end ShanDenseSemantics.FanoMinus.M2425Census
