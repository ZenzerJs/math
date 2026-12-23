import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_5_0_2_1_2_0 : CutState := ⟨14,[9217,8720,2564,8456,2305,7,56,73,896,3200,12416,5376],[(true,[6152,6160,6176]),(true,[10242,10272]),(false,[145,4113]),(false,[161,545,4129]),(false,[138,522,1034,2058,4106]),(false,[2066,4114]),(false,[546]),(false,[]),(false,[140,1036,4108]),(false,[148,276,1044,4116]),(false,[1060,8228]),(false,[196,324,8260]),(false,[208,336,1104,2128]),(false,[1120,8288])],2,10⟩
theorem w2437_empty_5_0_2_1_2_0 : frontier 4 5 w2437_state_5_0_2_1_2_0 = [] := by decide +kernel
theorem w2437_closed_5_0_2_1_2_0 : cutEval 4 w2437_state_5_0_2_1_2_0 = false := by
  rw [← frontier_correct 4 5,w2437_empty_5_0_2_1_2_0]
  rfl
#print axioms w2437_closed_5_0_2_1_2_0
end ShanDenseSearch
