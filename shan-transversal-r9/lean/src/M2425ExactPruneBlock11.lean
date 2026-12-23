import M2425RepresentativePrune
namespace ShanDenseSemantics.FanoMinus.M2425Census
def exBlock11 : List (List Mask) := [[704, 769, 1153, 2178, 3136], [704, 772, 1153, 2178, 3076], [704, 772, 1153, 2178, 3080], [704, 772, 1153, 2178, 3136], [704, 776, 1153, 2178, 3076], [704, 776, 1153, 2178, 3080], [704, 776, 1153, 2178, 3088]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
theorem exact11 : (exBlock11.filter (fun W => !hasFourB (seed 5 2 ++ W))) = [] := by decide +kernel
#print axioms exact11
end ShanDenseSemantics.FanoMinus.M2425Census
