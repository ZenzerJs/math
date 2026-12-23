import M2424RepresentativePrune
namespace ShanDenseSemantics.FanoMinus.M2424Census
def exBlock5 : List (List Mask) := [[641, 770, 2178, 3136], [641, 772, 2178, 3076], [641, 772, 2178, 3080], [641, 772, 2178, 3136], [641, 776, 2178, 3080], [641, 776, 2178, 3088], [641, 776, 2178, 3136]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
theorem exact5 : (exBlock5.filter (fun W => !hasFourB (seed 5 2 ++ W))) = [[641, 772, 2178, 3076], [641, 772, 2178, 3080], [641, 776, 2178, 3080]] := by decide +kernel
#print axioms exact5
end ShanDenseSemantics.FanoMinus.M2424Census
