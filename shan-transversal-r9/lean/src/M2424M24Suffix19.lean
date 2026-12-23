import M2424M24SuffixTable
namespace ShanDenseSemantics.FanoMinus.M2424M24
open ShanDenseSearch M2424Census
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
theorem neg19 : suffixEval b19 = false := by
  apply checked_abort (d:=1)
  decide +kernel
#print axioms neg19
end ShanDenseSemantics.FanoMinus.M2424M24
