import ShanDenseFanoU4W8M24Certificate
import ShanDenseFanoSemanticCensus
namespace ShanDenseSemantics.HistoricalReplay22
open ShanDenseSearch

theorem physical_24_4_8 {H E : List ShanDenseSemantics.Mask} (h : FanoSemanticRow 24 4 8 H E) : False := by
  apply ShanDenseSearch.normalized_24_4_8_excluded H E
  refine ⟨h.perm,h.nodup,h.triples,h.linear,h.noFour,h.residue,h.deg,h.pureA,h.pureF,h.countF,?_⟩
  have hh := h.countA
  omega
#check @physical_24_4_8
#print axioms physical_24_4_8
end ShanDenseSemantics.HistoricalReplay22
