import M2424FullCover
import M2424PruneExact
import ShanDenseFiveSemantic

namespace ShanDenseSemantics.FanoMinus.M2424Census
theorem shared_active_cover : PrefixOrbitCoverNoFour 5 2 4 activeLiteral := by
  rw [← activeExact]
  exact cover_5_2_prune_active fullCover

theorem semantic_of_shared_suffix {m : Nat}
    (suffix : prefixOrbitEval 5 m 2 4 activeLiteral = false) :
    ¬MinusRowRealizable 5 m 2 4 :=
  semantic_of_prefix_false_no_four shared_active_cover suffix
#print axioms shared_active_cover
#print axioms semantic_of_shared_suffix
end ShanDenseSemantics.FanoMinus.M2424Census
