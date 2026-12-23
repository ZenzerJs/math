import M2424RepresentativePrune
namespace ShanDenseSemantics.FanoMinus.M2424Census
def exBlock15 : List (List Mask) := [[704, 769, 1153, 2178], [704, 772, 1153, 2178], [704, 776, 1153, 2178], [704, 1153, 2184, 3074], [704, 1153, 2184, 3136], [704, 769, 1153, 2184], [704, 770, 1153, 2184]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
theorem exact15 : (exBlock15.filter (fun W => !hasFourB (seed 5 2 ++ W))) = [] := by decide +kernel
#print axioms exact15
end ShanDenseSemantics.FanoMinus.M2424Census
