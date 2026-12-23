import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_2_1_2_1_0_0 : CutState := ⟨14,[9218,8705,4610,8456,2306,7,56,73,896,3200,12416,5376],[(true,[6152]),(true,[10244,10256,10272]),(false,[145,273,1041,2065,4113]),(false,[161,289,1057,2081,4129]),(false,[138]),(false,[146]),(false,[162]),(false,[]),(false,[140,524,1036,2060,4108]),(false,[148]),(false,[164]),(false,[]),(false,[208,336,1104,2128,8272]),(false,[224,352,1120,2144,8288])],2,10⟩
theorem w2437_empty_2_1_2_1_0_0 : frontier 4 1 w2437_state_2_1_2_1_0_0 = [] := by decide +kernel
theorem w2437_closed_2_1_2_1_0_0 : cutEval 4 w2437_state_2_1_2_1_0_0 = false := by
  rw [← frontier_correct 4 1,w2437_empty_2_1_2_1_0_0]
  rfl
#print axioms w2437_closed_2_1_2_1_0_0
end ShanDenseSearch
