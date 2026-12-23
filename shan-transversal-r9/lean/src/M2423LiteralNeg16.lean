import M2423LiteralTable
namespace ShanDenseSemantics.FanoMinus.M2423Literal
open ShanDenseSearch M2523
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
theorem neg16 : eval24 lit16 = false := by decide +kernel
#print axioms neg16
end ShanDenseSemantics.FanoMinus.M2423Literal
