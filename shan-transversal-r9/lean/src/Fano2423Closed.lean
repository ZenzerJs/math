import Fano2423JoinPhysical
import Fano2423OrbitAll
namespace ShanDenseSemantics
/-- Actual, unconditional exclusion of the Fano (24,2,3) physical profile. -/
theorem fano2423_excluded {H E : List Mask} (h : FanoSemanticRow 24 2 3 H E) : False :=
  ShanDenseSearch.Fano2423Orbit.fano2423_excluded_of_orbitCover
    (@ShanDenseSearch.Fano2423Orbit.orbitAll_sound) h
#print axioms fano2423_excluded
end ShanDenseSemantics
