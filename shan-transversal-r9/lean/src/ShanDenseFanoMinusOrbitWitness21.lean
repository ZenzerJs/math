import ShanDenseFanoMinusOrbitWitnessChunks
namespace ShanDenseSemantics.FanoMinus
def orbitWitnessBool21 : List Bool := (prefixes 2 1).zipWith (orbitCheck 2 1) (cert6 2 1)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 5000000 in
theorem orbitWitnessBo21_0 : ((orbitWitnessBool21.drop (35*0)).take 35).all id = true := by decide +kernel
theorem orbit_21 :
    (prefixes 2 1).length=21 ∧ (cert6 2 1).length=21 ∧ orbitWitnessBool21.all id = true := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  apply all_from_35_chunks orbitWitnessBool21 1 (by decide +kernel)
  intro j hj
  have h : j=0 := by omega
  rw [h]
  exact orbitWitnessBo21_0
#print axioms orbit_21
end ShanDenseSemantics.FanoMinus
