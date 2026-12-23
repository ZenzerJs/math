import M2434RepTable
namespace ShanDenseSemantics.FanoMinus.M2434Census
open ShanDenseSearch
def pr0 : List (List Mask) := [[769, 1153, 2178, 3076], [769, 1153, 2178, 3080], [769, 1153, 2178, 3088], [769, 1153, 2178, 3136], [770, 1153, 2178, 3076], [770, 1153, 2178, 3080], [770, 1153, 2178, 3088]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
theorem filtered0 : (pr0.filter (fun W => !hasFourB (seed 5 3 ++ W))) = [r0,r1,r2] := by decide +kernel
#print axioms filtered0
end ShanDenseSemantics.FanoMinus.M2434Census
