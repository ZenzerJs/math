import M2424M24SuffixTable
namespace ShanDenseSemantics.FanoMinus.M2424M24
open ShanDenseSearch M2424Census
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
theorem neg24 : suffixEval b24 = false := by decide +kernel
#print axioms neg24
end ShanDenseSemantics.FanoMinus.M2424M24
