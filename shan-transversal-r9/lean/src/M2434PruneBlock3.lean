import M2434RepTable
namespace ShanDenseSemantics.FanoMinus.M2434Census
open ShanDenseSearch
def pr3 : List (List Mask) := [[832, 1153, 2178, 3076], [832, 1153, 2178, 3080], [832, 1153, 2178, 3088], [832, 1153, 2178, 3136], [769, 1153, 2184, 3074], [769, 1153, 2184, 3088], [769, 1153, 2184, 3136]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
theorem filtered3 : (pr3.filter (fun W => !hasFourB (seed 5 3 ++ W))) = [r8] := by decide +kernel
#print axioms filtered3
end ShanDenseSemantics.FanoMinus.M2434Census
