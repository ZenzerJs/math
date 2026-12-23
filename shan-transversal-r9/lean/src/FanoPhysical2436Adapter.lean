import ShanDenseFanoSemanticCensus
import ShanDenseFanoU3W6

namespace ShanDenseSemantics

/-- Only the physical (24,3,6) row, conditional on its normalized certificate. -/
theorem exclude_physical_24_3_6_of_normalized
    (closed : ∀ H E, ¬ ShanDenseSearch.DataU3W6 24 H E)
    (H E : List Mask) : ¬ FanoSemanticRow 24 3 6 H E := by
  intro h
  exact closed H E
    ⟨h.perm,h.nodup,h.triples,h.linear,h.noFour,h.residue,h.deg,
      h.pureA,h.pureF,h.countF,h.countA⟩

#print axioms exclude_physical_24_3_6_of_normalized
end ShanDenseSemantics
