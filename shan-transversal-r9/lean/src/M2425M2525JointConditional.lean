import M2425LiteralConditional
import M2525LiteralConditional
import ShanDensePrefixActiveCover

namespace ShanDenseSemantics.FanoMinus.M2425M2525Joint

theorem pruned_cover_of_all_representatives
    (full : PrefixOrbitCover 5 2 5 M2425Census.reps) :
    PrefixOrbitCoverNoFour 5 2 5 M2425Census.active :=
  cover_5_2_prune_active full

theorem both_semantic_of_active_cover
    (cover : PrefixOrbitCoverNoFour 5 2 5 M2425Census.active) :
    (¬MinusRowRealizable 5 24 2 5) ∧ (¬MinusRowRealizable 5 25 2 5) :=
  ⟨M2425Literal.semantic_24_2_5_of_active_cover cover,
   M2525Literal.semantic_25_2_5_of_filtered_cover M2425Literal.active_eq_shared_literals cover⟩

theorem both_semantic_of_all_representatives
    (full : PrefixOrbitCover 5 2 5 M2425Census.reps) :
    (¬MinusRowRealizable 5 24 2 5) ∧ (¬MinusRowRealizable 5 25 2 5) :=
  both_semantic_of_active_cover (pruned_cover_of_all_representatives full)

#print axioms pruned_cover_of_all_representatives
#print axioms both_semantic_of_active_cover
#print axioms both_semantic_of_all_representatives
end ShanDenseSemantics.FanoMinus.M2425M2525Joint
