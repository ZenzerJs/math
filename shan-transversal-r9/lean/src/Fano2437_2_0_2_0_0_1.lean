import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_2_0_2_0_0_1 : CutState := ⟨14,[9220,8706,4609,8456,2305,7,56,73,896,3200,12416,5376],[(true,[6148,6152]),(true,[10256,10272]),(false,[145,1041,8209]),(false,[161,1057,8225]),(false,[138,1034,2058,4106]),(false,[146,274,1042]),(false,[162,290,1058]),(false,[]),(false,[140,524,2060,4108]),(false,[532]),(false,[548]),(false,[]),(false,[208,336,1104,2128,8272]),(false,[224,352,1120,2144,8288])],2,10⟩
theorem w2437_empty_2_0_2_0_0_1 : frontier 4 1 w2437_state_2_0_2_0_0_1 = [] := by decide +kernel
theorem w2437_closed_2_0_2_0_0_1 : cutEval 4 w2437_state_2_0_2_0_0_1 = false := by
  rw [← frontier_correct 4 1,w2437_empty_2_0_2_0_0_1]
  rfl
#print axioms w2437_closed_2_0_2_0_0_1
end ShanDenseSearch
