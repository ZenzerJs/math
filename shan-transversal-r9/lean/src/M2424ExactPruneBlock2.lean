import M2424RepresentativePrune
namespace ShanDenseSemantics.FanoMinus.M2424Census
def exBlock2 : List (List Mask) := [[769, 1153, 2184, 3088], [769, 1153, 2184, 3136], [770, 1153, 2184, 3074], [770, 1153, 2184, 3076], [770, 1153, 2184, 3088], [770, 1153, 2184, 3136], [832, 1153, 2184, 3074]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
theorem exact2 : (exBlock2.filter (fun W => !hasFourB (seed 5 2 ++ W))) = [[769, 1153, 2184, 3088], [770, 1153, 2184, 3074], [770, 1153, 2184, 3088]] := by decide +kernel
#print axioms exact2
end ShanDenseSemantics.FanoMinus.M2424Census
