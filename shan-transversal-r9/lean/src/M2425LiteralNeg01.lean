import M2425LiteralTable
namespace ShanDenseSemantics.FanoMinus.M2425Literal
open ShanDenseSearch M2525Literal
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
theorem neg01 : eval24 r01 = false := by decide +kernel
#print axioms neg01
end ShanDenseSemantics.FanoMinus.M2425Literal
