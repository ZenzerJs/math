import M2425RepresentativePrune
namespace ShanDenseSemantics.FanoMinus.M2425Census
def exBlock15 : List (List Mask) := [[385, 642, 1160, 2192, 3076], [385, 642, 1160, 2192, 3104], [385, 642, 1160, 2192, 3136], [385, 642, 1160, 2240, 3073], [385, 642, 1160, 2240, 3076], [385, 642, 1160, 2240, 3088], [385, 642, 772, 1160, 2240]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
theorem exact15 : (exBlock15.filter (fun W => !hasFourB (seed 5 2 ++ W))) = [[385, 642, 1160, 2192, 3076], [385, 642, 1160, 2192, 3104]] := by decide +kernel
#print axioms exact15
end ShanDenseSemantics.FanoMinus.M2425Census
