import M2523Table
namespace ShanDenseSemantics.FanoMinus.M2523
open ShanDenseSearch
def b2 : List (List Mask) := [[832, 2177, 3080], [832, 2177, 3136], [769, 2240, 3073], [769, 2240, 3074], [769, 2240, 3080], [832, 2240, 3073]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 48000 in
theorem p2 : (b2.filter (fun B => !hasFourB (seed 5 2 ++ B))) = [] := by decide +kernel
#print axioms p2
end ShanDenseSemantics.FanoMinus.M2523
