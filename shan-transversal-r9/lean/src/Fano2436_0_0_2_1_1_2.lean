import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2436_state_0_0_2_1_1_2 : CutState := ⟨13,[9232,4610,1544,8456,2305,7,56,73,896,3200,12416,5376],[(true,[6160]),(false,[145,529,4113]),(false,[161,545,1057,4129,8225]),(false,[138,2058]),(false,[146,274,2066]),(false,[162,290,1058,8226]),(false,[194,322,2114,8258]),(false,[2060,4108]),(false,[148,532,2068,4116]),(false,[548,1060]),(false,[2116,4164]),(false,[208]),(false,[1120,8288])],1,11⟩
theorem w2436_frontier_0_0_2_1_1_2 : frontier 4 2 w2436_state_0_0_2_1_1_2 = [] := by decide +kernel
theorem w2436_closed_0_0_2_1_1_2 : cutEval 4 w2436_state_0_0_2_1_1_2 = false := by
  rw [← frontier_correct 4 2, w2436_frontier_0_0_2_1_1_2]
  rfl
#print axioms w2436_closed_0_0_2_1_1_2
end ShanDenseSearch
