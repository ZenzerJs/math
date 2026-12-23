import M2424M24SuffixTable
namespace ShanDenseSemantics.FanoMinus.M2424M24
open ShanDenseSearch M2424Census
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
theorem neg17 : suffixEval b17 = false := by
  apply checked_abort (d:=1)
  decide +kernel
#print axioms neg17
end ShanDenseSemantics.FanoMinus.M2424M24
