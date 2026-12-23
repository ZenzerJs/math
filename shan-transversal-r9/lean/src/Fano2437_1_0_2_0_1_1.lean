import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_1_0_2_0_1_1 : CutState := ⟨14,[9218,8708,2562,1552,2305,7,56,73,896,3200,12416,5376],[(true,[6152]),(true,[10248,10256,10272]),(false,[145,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,266,4106]),(false,[]),(false,[]),(false,[]),(false,[140,268,1036,2060,4108]),(false,[]),(false,[]),(false,[]),(false,[208,336,2128,4176,8272]),(false,[224,608,1120,4192,8288])],2,10⟩
theorem w2437_empty_1_0_2_0_1_1 : frontier 4 1 w2437_state_1_0_2_0_1_1 = [] := by decide +kernel
theorem w2437_closed_1_0_2_0_1_1 : cutEval 4 w2437_state_1_0_2_0_1_1 = false := by
  rw [← frontier_correct 4 1,w2437_empty_1_0_2_0_1_1]
  rfl
#print axioms w2437_closed_1_0_2_0_1_1
end ShanDenseSearch
