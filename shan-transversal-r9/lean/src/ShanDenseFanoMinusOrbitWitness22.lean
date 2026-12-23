import ShanDenseFanoMinusOrbitWitnessChunks
namespace ShanDenseSemantics.FanoMinus
def orbitWitnessBool22 : List Bool := (prefixes 2 2).zipWith (orbitCheck 2 2) (cert6 2 2)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 5000000 in
theorem orbitWitnessBo22_0 : ((orbitWitnessBool22.drop (35*0)).take 35).all id = true := by decide +kernel
set_option maxRecDepth 5000 in
set_option maxHeartbeats 5000000 in
theorem orbitWitnessBo22_1 : ((orbitWitnessBool22.drop (35*1)).take 35).all id = true := by decide +kernel
set_option maxRecDepth 5000 in
set_option maxHeartbeats 5000000 in
theorem orbitWitnessBo22_2 : ((orbitWitnessBool22.drop (35*2)).take 35).all id = true := by decide +kernel
set_option maxRecDepth 5000 in
set_option maxHeartbeats 5000000 in
theorem orbitWitnessBo22_3 : ((orbitWitnessBool22.drop (35*3)).take 35).all id = true := by decide +kernel
theorem orbit_22 :
    (prefixes 2 2).length=126 ∧ (cert6 2 2).length=126 ∧ orbitWitnessBool22.all id = true := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  apply all_from_35_chunks orbitWitnessBool22 4 (by decide +kernel)
  intro j hj
  have h : j=0 ∨ j=1 ∨ j=2 ∨ j=3 := by omega
  rcases h with rfl | rfl | rfl | rfl
  · exact orbitWitnessBo22_0
  · exact orbitWitnessBo22_1
  · exact orbitWitnessBo22_2
  · exact orbitWitnessBo22_3
#print axioms orbit_22
end ShanDenseSemantics.FanoMinus
