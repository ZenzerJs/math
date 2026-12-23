import ShanDenseFanoU3W8M24Certificate
import ShanDenseFanoU3W8M25Certificate
import ShanDenseFanoU4W7Certificate
import ShanDenseFanoSemanticCensus
namespace ShanDenseSemantics.HistoricalReplay22
open ShanDenseSearch

theorem physical_24_3_8 {H E : List ShanDenseSemantics.Mask} (h : FanoSemanticRow 24 3 8 H E) : False := by
  apply ShanDenseSearch.normalized_24_3_8_excluded H E
  refine ⟨h.perm,h.nodup,h.triples,h.linear,h.noFour,h.residue,h.deg,h.pureA,h.pureF,h.countF,?_⟩
  have hh := h.countA
  omega

theorem physical_25_3_8 {H E : List ShanDenseSemantics.Mask} (h : FanoSemanticRow 25 3 8 H E) : False := by
  apply ShanDenseSearch.normalized_25_3_8_excluded H E
  refine ⟨h.perm,h.nodup,h.triples,h.linear,h.noFour,h.residue,h.deg,h.pureA,h.pureF,h.countF,?_⟩
  have hh := h.countA
  omega

theorem physical_24_4_7 {H E : List ShanDenseSemantics.Mask} (h : FanoSemanticRow 24 4 7 H E) : False := by
  apply ShanDenseSearch.normalized_24_4_7_excluded H E
  refine ⟨h.perm,h.nodup,h.triples,h.linear,h.noFour,h.residue,h.deg,h.pureA,h.pureF,h.countF,?_⟩
  have hh := h.countA
  omega

#check @physical_24_3_8
#check @physical_25_3_8
#check @physical_24_4_7
#print axioms physical_24_3_8
#print axioms physical_25_3_8
#print axioms physical_24_4_7
end ShanDenseSemantics.HistoricalReplay22
