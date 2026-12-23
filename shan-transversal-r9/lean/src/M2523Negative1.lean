import M2523Table
namespace ShanDenseSemantics.FanoMinus.M2523
open ShanDenseSearch
set_option maxHeartbeats 0 in
set_option maxRecDepth 48000 in
theorem neg1 : eval25 lit1 = false := by decide +kernel
#print axioms neg1
end ShanDenseSemantics.FanoMinus.M2523
