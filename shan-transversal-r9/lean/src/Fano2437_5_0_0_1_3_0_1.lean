import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_5_0_0_1_3_0_1 : CutState := ⟨13,[6160,9217,8736,2564,8450,2305,7,56,73,896,3200,12416,5376],[(true,[10248]),(false,[145,529]),(false,[161,4129]),(false,[138,522,1034,2058,4106]),(false,[530]),(false,[2082,4130]),(false,[]),(false,[140,268,1036,4108,8204]),(false,[1044,8212]),(false,[292]),(false,[196,324,8260]),(false,[592,1104,8272]),(false,[224,352,2144,4192])],1,10⟩
theorem w2437_empty_5_0_0_1_3_0_1 : frontier 4 6 w2437_state_5_0_0_1_3_0_1 = [] := by decide +kernel
theorem w2437_closed_5_0_0_1_3_0_1 : cutEval 4 w2437_state_5_0_0_1_3_0_1 = false := by
  rw [← frontier_correct 4 6,w2437_empty_5_0_0_1_3_0_1]
  rfl
#print axioms w2437_closed_5_0_0_1_3_0_1
end ShanDenseSearch
