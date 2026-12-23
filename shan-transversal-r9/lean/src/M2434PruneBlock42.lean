import M2434RepTable
namespace ShanDenseSemantics.FanoMinus.M2434Census
open ShanDenseSearch
def pr42 : List (List Mask) := [[642, 769, 2180, 3088], [642, 769, 2180, 3136], [642, 772, 2180, 3074], [642, 772, 2180, 3080], [642, 772, 2180, 3088], [642, 772, 2180, 3136], [642, 776, 2180, 3080]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
theorem filtered42 : (pr42.filter (fun W => !hasFourB (seed 5 3 ++ W))) = [r87,r88,r89] := by decide +kernel
#print axioms filtered42
end ShanDenseSemantics.FanoMinus.M2434Census
