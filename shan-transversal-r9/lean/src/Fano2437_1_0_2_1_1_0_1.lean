import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_1_0_2_1_1_0_1 : CutState := ⟨13,[6160,9217,8706,2564,1552,2305,7,56,73,896,3200,12416,5376],[(true,[10248,10272]),(false,[145]),(false,[161,545,4129]),(false,[138,266,1034,2058,4106]),(false,[]),(false,[4130]),(false,[]),(false,[140,268,1036,4108,8204]),(false,[8212]),(false,[]),(false,[8260]),(false,[208,336,8272]),(false,[224,608,4192])],1,10⟩
theorem w2437_empty_1_0_2_1_1_0_1 : frontier 4 1 w2437_state_1_0_2_1_1_0_1 = [] := by decide +kernel
theorem w2437_closed_1_0_2_1_1_0_1 : cutEval 4 w2437_state_1_0_2_1_1_0_1 = false := by
  rw [← frontier_correct 4 1,w2437_empty_1_0_2_1_1_0_1]
  rfl
#print axioms w2437_closed_1_0_2_1_1_0_1
end ShanDenseSearch
