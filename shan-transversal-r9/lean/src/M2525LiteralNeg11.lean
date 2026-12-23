import M2525LiteralTable
namespace ShanDenseSemantics.FanoMinus.M2525Literal
open ShanDenseSearch
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
theorem neg11 : eval25 r11 = false := by decide +kernel
#print axioms neg11
end ShanDenseSemantics.FanoMinus.M2525Literal
