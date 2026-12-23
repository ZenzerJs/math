import ShanDenseFanoU2W9M24Certificate
import ShanDenseFanoSemanticCensus
namespace ShanDenseSemantics.HistoricalW9Replay22
theorem physical_24_2_9 {H E : List Mask} (h : FanoSemanticRow 24 2 9 H E) : False := by
  apply ShanDenseSearch.normalized_24_2_9_excluded H E
  refine ⟨h.perm,h.nodup,h.triples,h.linear,h.noFour,h.residue,h.deg,h.pureA,h.pureF,h.countF,?_⟩
  have e := h.countA
  omega
theorem exact_24_2_9 : ∀ {H E : List Mask}, FanoSemanticRow 24 2 9 H E → False := @physical_24_2_9
#print exact_24_2_9
#print axioms exact_24_2_9
end ShanDenseSemantics.HistoricalW9Replay22
