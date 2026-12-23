import ShanDenseFanoMinusOrbitWitnessChunks
namespace ShanDenseSemantics.FanoMinus
def orbitWitnessBool33 : List Bool := (prefixes 3 3).zipWith (orbitCheck 3 3) (cert6 3 3)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 5000000 in
theorem orbitWitnessBo33_0 : ((orbitWitnessBool33.drop (35*0)).take 35).all id = true := by decide +kernel
set_option maxRecDepth 5000 in
set_option maxHeartbeats 5000000 in
theorem orbitWitnessBo33_1 : ((orbitWitnessBool33.drop (35*1)).take 35).all id = true := by decide +kernel
set_option maxRecDepth 5000 in
set_option maxHeartbeats 5000000 in
theorem orbitWitnessBo33_2 : ((orbitWitnessBool33.drop (35*2)).take 35).all id = true := by decide +kernel
set_option maxRecDepth 5000 in
set_option maxHeartbeats 5000000 in
theorem orbitWitnessBo33_3 : ((orbitWitnessBool33.drop (35*3)).take 35).all id = true := by decide +kernel
set_option maxRecDepth 5000 in
set_option maxHeartbeats 5000000 in
theorem orbitWitnessBo33_4 : ((orbitWitnessBool33.drop (35*4)).take 35).all id = true := by decide +kernel
set_option maxRecDepth 5000 in
set_option maxHeartbeats 5000000 in
theorem orbitWitnessBo33_5 : ((orbitWitnessBool33.drop (35*5)).take 35).all id = true := by decide +kernel
theorem orbit_33 :
    (prefixes 3 3).length=210 ∧ (cert6 3 3).length=210 ∧ orbitWitnessBool33.all id = true := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  apply all_from_35_chunks orbitWitnessBool33 6 (by decide +kernel)
  intro j hj
  have h : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  · exact orbitWitnessBo33_0
  · exact orbitWitnessBo33_1
  · exact orbitWitnessBo33_2
  · exact orbitWitnessBo33_3
  · exact orbitWitnessBo33_4
  · exact orbitWitnessBo33_5
#print axioms orbit_33
end ShanDenseSemantics.FanoMinus
