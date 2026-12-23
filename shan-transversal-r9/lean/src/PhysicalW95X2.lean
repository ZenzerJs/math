import ShanDenseFanoU2W9M25Certificate
import ShanDenseFanoSemanticCensus
namespace ShanDenseSemantics.HistoricalW9Replay22
theorem physical_25_2_9 {H E : List Mask} (h : FanoSemanticRow 25 2 9 H E) : False := by
  apply ShanDenseSearch.normalized_25_2_9_excluded H E
  refine ⟨h.perm,h.nodup,h.triples,h.linear,h.noFour,h.residue,h.deg,h.pureA,h.pureF,h.countF,?_⟩
  have e := h.countA
  omega
theorem exact_25_2_9 : ∀ {H E : List Mask}, FanoSemanticRow 25 2 9 H E → False := @physical_25_2_9
#print exact_25_2_9
#print axioms exact_25_2_9
end ShanDenseSemantics.HistoricalW9Replay22
