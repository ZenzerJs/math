import M2434RepTable
namespace ShanDenseSemantics.FanoMinus.M2434Census
open ShanDenseSearch
def pr56 : List (List Mask) := [[642, 1156, 2184, 3073], [642, 1156, 2184, 3074], [642, 1156, 2184, 3088], [642, 1156, 2184, 3136], [642, 769, 1156, 2184], [642, 772, 1156, 2184], [642, 776, 1156, 2184]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
theorem filtered56 : (pr56.filter (fun W => !hasFourB (seed 5 3 ++ W))) = [r121,r122,r123,r124,r125,r126] := by decide +kernel
#print axioms filtered56
end ShanDenseSemantics.FanoMinus.M2434Census
