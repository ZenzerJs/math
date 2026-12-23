import M2424RepresentativePrune
namespace ShanDenseSemantics.FanoMinus.M2424Census
def exBlock1 : List (List Mask) := [[776, 1153, 2178, 3080], [776, 1153, 2178, 3088], [776, 1153, 2178, 3136], [832, 1153, 2178, 3076], [832, 1153, 2178, 3080], [832, 1153, 2178, 3136], [769, 1153, 2184, 3074]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
theorem exact1 : (exBlock1.filter (fun W => !hasFourB (seed 5 2 ++ W))) = [[776, 1153, 2178, 3080]] := by decide +kernel
#print axioms exact1
end ShanDenseSemantics.FanoMinus.M2424Census
