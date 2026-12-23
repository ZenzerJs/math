import M2434FullCover
import M2434PruneExact
import M2434Suffixes
import ShanDenseFiveSemantic

namespace ShanDenseSemantics.FanoMinus.M2434Census
open ShanDenseSearch
theorem seed_bounded : ∀ t ∈ seed 5 3, t < 2^14 := by decide +kernel
theorem slots_bounded : ∀ S ∈ prefixSlotsFor 5 3, ∀ t ∈ S.2, t < 2^14 := by decide +kernel
theorem semantic_24_3_4 : ¬MinusRowRealizable 5 24 3 4 := by
  apply semantic_of_prefix_false_no_four (reps:=active)
  · exact fullCover.prune_active seed_bounded slots_bounded
  · rw [active_exact]
    exact suffixes_false
#print axioms semantic_24_3_4
end ShanDenseSemantics.FanoMinus.M2434Census
