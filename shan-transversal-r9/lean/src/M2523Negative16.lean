import M2523Table
namespace ShanDenseSemantics.FanoMinus.M2523
open ShanDenseSearch
set_option maxHeartbeats 0 in
set_option maxRecDepth 48000 in
theorem neg16 : eval25 lit16 = false := by decide +kernel
#print axioms neg16
end ShanDenseSemantics.FanoMinus.M2523
