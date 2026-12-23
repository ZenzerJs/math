import M2425RepresentativePrune
namespace ShanDenseSemantics.FanoMinus.M2425Census
def exBlock2 : List (List Mask) := [[641, 772, 1154, 2184, 3073], [641, 772, 1154, 2184, 3076], [641, 772, 1154, 2184, 3088], [641, 772, 1154, 2184, 3136], [641, 776, 1154, 2184, 3073], [641, 776, 1154, 2184, 3076], [641, 776, 1154, 2184, 3088]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
theorem exact2 : (exBlock2.filter (fun W => !hasFourB (seed 5 2 ++ W))) = [[641, 772, 1154, 2184, 3076], [641, 772, 1154, 2184, 3088], [641, 776, 1154, 2184, 3073], [641, 776, 1154, 2184, 3076]] := by decide +kernel
#print axioms exact2
end ShanDenseSemantics.FanoMinus.M2425Census
