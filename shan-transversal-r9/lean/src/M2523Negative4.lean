import M2523Table
namespace ShanDenseSemantics.FanoMinus.M2523
open ShanDenseSearch
set_option maxHeartbeats 0 in
set_option maxRecDepth 48000 in
theorem neg4 : eval25 lit4 = false := by decide +kernel
#print axioms neg4
end ShanDenseSemantics.FanoMinus.M2523
