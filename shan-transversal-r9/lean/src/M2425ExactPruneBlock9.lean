import M2425RepresentativePrune
namespace ShanDenseSemantics.FanoMinus.M2425Census
def exBlock9 : List (List Mask) := [[641, 770, 1160, 2240, 3076], [641, 770, 1160, 2240, 3088], [641, 776, 1160, 2240, 3073], [641, 776, 1160, 2240, 3074], [641, 776, 1160, 2240, 3088], [641, 784, 1160, 2240, 3073], [641, 784, 1160, 2240, 3074]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
theorem exact9 : (exBlock9.filter (fun W => !hasFourB (seed 5 2 ++ W))) = [] := by decide +kernel
#print axioms exact9
end ShanDenseSemantics.FanoMinus.M2425Census
