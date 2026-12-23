import M2523ActiveExact
import M2523LiteralNegative
import M2523FullCover
import ShanDenseFiveSemantic
namespace ShanDenseSemantics.FanoMinus.M2523
open ShanDenseSearch
theorem five_row_25_2_3_semantic : ¬MinusRowRealizable 5 25 2 3 := by
  apply semantic_of_prefix_false_no_four (cover_5_2_prune_active full_cover)
  change prefixOrbitEval 5 25 2 3 active = false
  rw [active_exact]
  exact literal_negative
#print axioms five_row_25_2_3_semantic
end ShanDenseSemantics.FanoMinus.M2523
