import M2523Table
namespace ShanDenseSemantics.FanoMinus.M2523
open ShanDenseSearch
set_option maxHeartbeats 0 in
set_option maxRecDepth 48000 in
theorem neg12 : eval25 lit12 = false := by decide +kernel
#print axioms neg12
end ShanDenseSemantics.FanoMinus.M2523
