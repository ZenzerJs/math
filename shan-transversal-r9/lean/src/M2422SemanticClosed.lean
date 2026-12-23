import M2422ActiveExact
import M2422LiteralNegative
import M2422FullCover
import ShanDenseFiveSemantic
namespace ShanDenseSemantics.FanoMinus.M2422
open ShanDenseSearch
theorem five_row_24_2_2_semantic : ¬MinusRowRealizable 5 24 2 2 := by
  apply semantic_of_prefix_false_no_four (cover_5_2_prune_active full_cover)
  change prefixOrbitEval 5 24 2 2 active = false
  rw [active_exact]
  exact literal_negative
#print axioms five_row_24_2_2_semantic
end ShanDenseSemantics.FanoMinus.M2422
