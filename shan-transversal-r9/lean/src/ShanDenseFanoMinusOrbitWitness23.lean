import ShanDenseFanoMinusOrbitWitnessChunks
namespace ShanDenseSemantics.FanoMinus
def orbitWitnessBool23 : List Bool := (prefixes 2 3).zipWith (orbitCheck 2 3) (cert6 2 3)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 5000000 in
theorem orbitWitnessBo23_0 : ((orbitWitnessBool23.drop (35*0)).take 35).all id = true := by decide +kernel
set_option maxRecDepth 5000 in
set_option maxHeartbeats 5000000 in
theorem orbitWitnessBo23_1 : ((orbitWitnessBool23.drop (35*1)).take 35).all id = true := by decide +kernel
set_option maxRecDepth 5000 in
set_option maxHeartbeats 5000000 in
theorem orbitWitnessBo23_2 : ((orbitWitnessBool23.drop (35*2)).take 35).all id = true := by decide +kernel
set_option maxRecDepth 5000 in
set_option maxHeartbeats 5000000 in
theorem orbitWitnessBo23_3 : ((orbitWitnessBool23.drop (35*3)).take 35).all id = true := by decide +kernel
set_option maxRecDepth 5000 in
set_option maxHeartbeats 5000000 in
theorem orbitWitnessBo23_4 : ((orbitWitnessBool23.drop (35*4)).take 35).all id = true := by decide +kernel
set_option maxRecDepth 5000 in
set_option maxHeartbeats 5000000 in
theorem orbitWitnessBo23_5 : ((orbitWitnessBool23.drop (35*5)).take 35).all id = true := by decide +kernel
theorem orbit_23 :
    (prefixes 2 3).length=210 ∧ (cert6 2 3).length=210 ∧ orbitWitnessBool23.all id = true := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  apply all_from_35_chunks orbitWitnessBool23 6 (by decide +kernel)
  intro j hj
  have h : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  · exact orbitWitnessBo23_0
  · exact orbitWitnessBo23_1
  · exact orbitWitnessBo23_2
  · exact orbitWitnessBo23_3
  · exact orbitWitnessBo23_4
  · exact orbitWitnessBo23_5
#print axioms orbit_23
end ShanDenseSemantics.FanoMinus
