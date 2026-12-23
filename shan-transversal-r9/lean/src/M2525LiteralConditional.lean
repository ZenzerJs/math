import M2525LiteralNegative
import ShanDenseFiveSemantic

namespace ShanDenseSemantics.FanoMinus.M2525Literal

/-- The numeric side is complete for this literal list. The remaining
    assumption is semantic coverage of every admissible compatible prefix. -/
theorem semantic_25_2_5_of_literal_cover
    (cover : PrefixOrbitCoverNoFour 5 2 5 activeCandidates) :
    ¬MinusRowRealizable 5 25 2 5 :=
  semantic_of_prefix_false_no_four cover literal_prefix_eval_25_2_5

theorem semantic_25_2_5_of_filtered_cover
    (same : M2425Census.active = activeCandidates)
    (cover : PrefixOrbitCoverNoFour 5 2 5 M2425Census.active) :
    ¬MinusRowRealizable 5 25 2 5 := by
  rw [same] at cover
  exact semantic_25_2_5_of_literal_cover cover

#print axioms semantic_25_2_5_of_literal_cover
#print axioms semantic_25_2_5_of_filtered_cover
end ShanDenseSemantics.FanoMinus.M2525Literal
