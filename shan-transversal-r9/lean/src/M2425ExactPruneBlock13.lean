import M2425RepresentativePrune
namespace ShanDenseSemantics.FanoMinus.M2425Census
def exBlock13 : List (List Mask) := [[704, 770, 1153, 2184, 3136], [385, 642, 1156, 2184, 3073], [385, 642, 1156, 2184, 3088], [385, 642, 1156, 2184, 3136], [385, 642, 772, 1156, 2184], [385, 642, 776, 1156, 2184], [385, 642, 784, 1156, 2184]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
theorem exact13 : (exBlock13.filter (fun W => !hasFourB (seed 5 2 ++ W))) = [[385, 642, 1156, 2184, 3073], [385, 642, 1156, 2184, 3088], [385, 642, 772, 1156, 2184], [385, 642, 776, 1156, 2184], [385, 642, 784, 1156, 2184]] := by decide +kernel
#print axioms exact13
end ShanDenseSemantics.FanoMinus.M2425Census
