import M2425LiteralNegative
import M2425PruneExact
import ShanDenseFiveSemantic

namespace ShanDenseSemantics.FanoMinus.M2425Literal
open M2525Literal (activeCandidates)

theorem active_eq_shared_literals : M2425Census.active = activeCandidates :=
  M2425Census.activeExact.trans rfl

theorem active_prefix_eval_24_2_5 : prefixOrbitEval 5 24 2 5 M2425Census.active = false :=
  active_eq_shared_literals.symm ▸ literal_prefix_eval_24_2_5

/-- The numeric evaluation and exact filtered-list identity are checked.
    Full semantic coverage of admissible prefixes is still a premise. -/
theorem evidence_24_2_5_of_active_cover
    (cover : PrefixOrbitCoverNoFour 5 2 5 M2425Census.active) :
    FiveRowEvidence (24,2,5) :=
  Or.inr ⟨M2425Census.active, cover, active_prefix_eval_24_2_5⟩

theorem semantic_24_2_5_of_active_cover
    (cover : PrefixOrbitCoverNoFour 5 2 5 M2425Census.active) :
    ¬MinusRowRealizable 5 24 2 5 :=
  semantic_of_prefix_false_no_four cover active_prefix_eval_24_2_5

#print axioms active_eq_shared_literals
#print axioms active_prefix_eval_24_2_5
#print axioms evidence_24_2_5_of_active_cover
#print axioms semantic_24_2_5_of_active_cover
end ShanDenseSemantics.FanoMinus.M2425Literal
