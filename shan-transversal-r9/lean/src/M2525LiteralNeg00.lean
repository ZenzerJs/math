import M2525LiteralTable
import M2525PrefixPilot
namespace ShanDenseSemantics.FanoMinus.M2525Literal
open ShanDenseSearch
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
theorem neg00 : eval25 r00 = false := by
  have h := M2525PrefixPilot.pilot_25_eval_false
  change ([r00].any eval25) = false at h
  simpa only [List.any_cons,List.any_nil,Bool.or_false] using h
#print axioms neg00
end ShanDenseSemantics.FanoMinus.M2525Literal
