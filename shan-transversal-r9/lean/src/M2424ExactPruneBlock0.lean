import M2424RepresentativePrune
namespace ShanDenseSemantics.FanoMinus.M2424Census
def exBlock0 : List (List Mask) := [[769, 1153, 2178, 3076], [769, 1153, 2178, 3080], [769, 1153, 2178, 3136], [772, 1153, 2178, 3076], [772, 1153, 2178, 3080], [772, 1153, 2178, 3136], [776, 1153, 2178, 3076]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
theorem exact0 : (exBlock0.filter (fun W => !hasFourB (seed 5 2 ++ W))) = [[769, 1153, 2178, 3080], [772, 1153, 2178, 3076], [772, 1153, 2178, 3080], [776, 1153, 2178, 3076]] := by decide +kernel
#print axioms exact0
end ShanDenseSemantics.FanoMinus.M2424Census
