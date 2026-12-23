import ShanDenseFanoU2W8M25Certificate
import ShanDenseFanoSemanticCensus
namespace ShanDenseSemantics.HistoricalReplay22
open ShanDenseSearch

theorem physical_25_2_8 {H E : List ShanDenseSemantics.Mask} (h : FanoSemanticRow 25 2 8 H E) : False := by
  apply ShanDenseSearch.normalized_25_2_8_excluded H E
  refine ⟨h.perm,h.nodup,h.triples,h.linear,h.noFour,h.residue,h.deg,h.pureA,h.pureF,h.countF,?_⟩
  have hh := h.countA
  omega
#check @physical_25_2_8
#print axioms physical_25_2_8
end ShanDenseSemantics.HistoricalReplay22
