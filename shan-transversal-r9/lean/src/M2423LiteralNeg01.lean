import M2423LiteralTable
namespace ShanDenseSemantics.FanoMinus.M2423Literal
open ShanDenseSearch M2523
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
theorem neg01 : eval24 lit1 = false := by decide +kernel
#print axioms neg01
end ShanDenseSemantics.FanoMinus.M2423Literal
