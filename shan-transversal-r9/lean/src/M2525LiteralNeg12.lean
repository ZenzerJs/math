import M2525LiteralTable
namespace ShanDenseSemantics.FanoMinus.M2525Literal
open ShanDenseSearch
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
theorem neg12 : eval25 r12 = false := by decide +kernel
#print axioms neg12
end ShanDenseSemantics.FanoMinus.M2525Literal
