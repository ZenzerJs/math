import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2436_state_0_0_2_1_1_4 : CutState := ⟨13,[4610,1544,8456,2305,7,56,73,896,3200,12416,5376],[(true,[6148,6152,6160,6176]),(false,[145,529,1041,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,2058]),(false,[146,274,1042,2066,8210]),(false,[162,290,1058,2082,8226]),(false,[194,322,2114,8258]),(false,[140,2060,4108]),(false,[148,532,1044,2068,4116]),(false,[164,548,1060,2084,4132]),(false,[2116,4164]),(false,[208,1104,8272]),(false,[224,1120,8288])],2,11⟩
theorem w2436_frontier_0_0_2_1_1_4 : frontier 4 1 w2436_state_0_0_2_1_1_4 = [] := by decide +kernel
theorem w2436_closed_0_0_2_1_1_4 : cutEval 4 w2436_state_0_0_2_1_1_4 = false := by
  rw [← frontier_correct 4 1, w2436_frontier_0_0_2_1_1_4]
  rfl
#print axioms w2436_closed_0_0_2_1_1_4
end ShanDenseSearch
