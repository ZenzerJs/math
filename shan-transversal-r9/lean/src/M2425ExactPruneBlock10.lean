import M2425RepresentativePrune
namespace ShanDenseSemantics.FanoMinus.M2425Census
def exBlock10 : List (List Mask) := [[641, 784, 1160, 2240, 3088], [641, 784, 1160, 2240, 3104], [641, 832, 1160, 2240, 3073], [641, 832, 1160, 2240, 3074], [641, 832, 1160, 2240, 3088], [704, 769, 1153, 2178, 3076], [704, 769, 1153, 2178, 3080]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
theorem exact10 : (exBlock10.filter (fun W => !hasFourB (seed 5 2 ++ W))) = [] := by decide +kernel
#print axioms exact10
end ShanDenseSemantics.FanoMinus.M2425Census
