import M2425RepresentativePrune
namespace ShanDenseSemantics.FanoMinus.M2425Census
def exBlock3 : List (List Mask) := [[641, 776, 1154, 2184, 3136], [641, 784, 1154, 2184, 3073], [641, 784, 1154, 2184, 3076], [641, 784, 1154, 2184, 3088], [641, 784, 1154, 2184, 3104], [641, 784, 1154, 2184, 3136], [641, 832, 1154, 2184, 3073]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
theorem exact3 : (exBlock3.filter (fun W => !hasFourB (seed 5 2 ++ W))) = [[641, 784, 1154, 2184, 3073], [641, 784, 1154, 2184, 3076], [641, 784, 1154, 2184, 3088]] := by decide +kernel
#print axioms exact3
end ShanDenseSemantics.FanoMinus.M2425Census
