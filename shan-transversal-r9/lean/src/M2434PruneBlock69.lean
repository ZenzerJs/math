import M2434RepTable
namespace ShanDenseSemantics.FanoMinus.M2434Census
open ShanDenseSearch
def pr69 : List (List Mask) := [[704, 800, 1153, 2192], [704, 1154, 2180, 3073], [704, 1154, 2180, 3080], [704, 1154, 2180, 3088], [704, 1154, 2180, 3136], [704, 769, 1154, 2180], [704, 770, 1154, 2180]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
theorem filtered69 : (pr69.filter (fun W => !hasFourB (seed 5 3 ++ W))) = [] := by decide +kernel
#print axioms filtered69
end ShanDenseSemantics.FanoMinus.M2434Census
