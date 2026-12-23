import ShanDenseFanoSemanticCensus
namespace ShanDenseSemantics.Historical18Easy22
/-- A physical exclusion of one member of the old16 list, using only the canonical base. -/
theorem physical2459 {H E : List Mask} (h : FanoSemanticRow 24 5 9 H E) : False := by
  have pos := normalized_fano_row_true h.perm h.nodup h.triples h.linear h.noFour h.residue h.deg h.pureA h.pureF h.countF h.countA
  rw [ShanDenseSearch.fano_row_24_5_9] at pos
  contradiction
#print physical2459
#print axioms physical2459
end ShanDenseSemantics.Historical18Easy22
