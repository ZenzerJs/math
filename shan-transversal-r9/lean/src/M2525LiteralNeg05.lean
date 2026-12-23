import M2525LiteralTable
namespace ShanDenseSemantics.FanoMinus.M2525Literal
open ShanDenseSearch
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
theorem neg05 : eval25 r05 = false := by decide +kernel
#print axioms neg05
end ShanDenseSemantics.FanoMinus.M2525Literal
