import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_7_0_2_1_0_1_0 : CutState := ⟨13,[6146,9218,4609,1544,8456,2305,7,56,73,896,3200,12416,5376],[(true,[10244,10256,10272]),(false,[145,1041,8209]),(false,[161,1057,8225]),(false,[138]),(false,[146,274,530]),(false,[162,290,546]),(false,[194]),(false,[140,2060,4108]),(false,[148,276]),(false,[164,292]),(false,[]),(false,[208,1104,8272]),(false,[224,1120,8288])],1,10⟩
theorem w2437_empty_7_0_2_1_0_1_0 : frontier 4 2 w2437_state_7_0_2_1_0_1_0 = [] := by decide +kernel
theorem w2437_closed_7_0_2_1_0_1_0 : cutEval 4 w2437_state_7_0_2_1_0_1_0 = false := by
  rw [← frontier_correct 4 2,w2437_empty_7_0_2_1_0_1_0]
  rfl
#print axioms w2437_closed_7_0_2_1_0_1_0
end ShanDenseSearch
