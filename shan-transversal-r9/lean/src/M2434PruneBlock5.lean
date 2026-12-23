import M2434RepTable
namespace ShanDenseSemantics.FanoMinus.M2434Census
open ShanDenseSearch
def pr5 : List (List Mask) := [[769, 1153, 2192, 3080], [769, 1153, 2192, 3104], [769, 1153, 2192, 3136], [770, 1153, 2192, 3074], [770, 1153, 2192, 3076], [770, 1153, 2192, 3080], [770, 1153, 2192, 3104]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
theorem filtered5 : (pr5.filter (fun W => !hasFourB (seed 5 3 ++ W))) = [r10,r11,r12,r13] := by decide +kernel
#print axioms filtered5
end ShanDenseSemantics.FanoMinus.M2434Census
