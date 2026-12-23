import FanoFullAFront
import Fano2423OrbitAll
import Fano2423MRVAll
namespace ShanDenseSemantics
open ShanDenseSearch ShanDenseSearch.FanoFullA ShanDenseSearch.Fano2423Orbit
/-- Every 2-A physical Fano row with 15 A-slots and ≥3 F-mixed triples is impossible. -/
theorem fano_full_A_and_three_excluded {m w : Nat} {H E : List Mask} (h : FanoSemanticRow m 2 w H E)
    (ha : m-4-2-w=15) (hw : 3 ≤ w) : False :=
  fano_fullA_front h ha hw reps_certified (@orbitAll_sound)
/-- Unconditional physical exclusion of the Fano (25,2,4) case. -/
theorem fano2524_excluded {H E : List Mask} (h : FanoSemanticRow 25 2 4 H E) : False :=
  fano_full_A_and_three_excluded h (by decide) (by decide)
#print fano2524_excluded
#print axioms fano_full_A_and_three_excluded
#print axioms fano2524_excluded
end ShanDenseSemantics
