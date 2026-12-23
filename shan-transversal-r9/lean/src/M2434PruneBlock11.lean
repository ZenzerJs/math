import M2434RepTable
namespace ShanDenseSemantics.FanoMinus.M2434Census
open ShanDenseSearch
def pr11 : List (List Mask) := [[769, 1154, 2180, 3080], [769, 1154, 2180, 3088], [769, 1154, 2180, 3136], [770, 1154, 2180, 3073], [770, 1154, 2180, 3080], [770, 1154, 2180, 3088], [770, 1154, 2180, 3136]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
theorem filtered11 : (pr11.filter (fun W => !hasFourB (seed 5 3 ++ W))) = [r18,r19,r20] := by decide +kernel
#print axioms filtered11
end ShanDenseSemantics.FanoMinus.M2434Census
