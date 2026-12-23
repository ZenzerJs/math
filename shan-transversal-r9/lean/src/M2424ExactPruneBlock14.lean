import M2424RepresentativePrune
namespace ShanDenseSemantics.FanoMinus.M2424Census
def exBlock14 : List (List Mask) := [[641, 770, 1160, 2240], [641, 776, 1160, 2240], [641, 784, 1160, 2240], [641, 832, 1160, 2240], [704, 1153, 2178, 3076], [704, 1153, 2178, 3080], [704, 1153, 2178, 3136]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
theorem exact14 : (exBlock14.filter (fun W => !hasFourB (seed 5 2 ++ W))) = [] := by decide +kernel
#print axioms exact14
end ShanDenseSemantics.FanoMinus.M2424Census
