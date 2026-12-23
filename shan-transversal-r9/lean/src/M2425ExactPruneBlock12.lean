import M2425RepresentativePrune
namespace ShanDenseSemantics.FanoMinus.M2425Census
def exBlock12 : List (List Mask) := [[704, 776, 1153, 2178, 3136], [704, 769, 1153, 2184, 3074], [704, 769, 1153, 2184, 3088], [704, 769, 1153, 2184, 3136], [704, 770, 1153, 2184, 3074], [704, 770, 1153, 2184, 3076], [704, 770, 1153, 2184, 3088]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
theorem exact12 : (exBlock12.filter (fun W => !hasFourB (seed 5 2 ++ W))) = [] := by decide +kernel
#print axioms exact12
end ShanDenseSemantics.FanoMinus.M2425Census
