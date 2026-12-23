import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_5_0_0_1_2_0_2 : CutState := ⟨13,[6176,9217,8720,2564,8450,2305,7,56,73,896,3200,12416,5376],[(true,[10248]),(false,[145,4113]),(false,[161,545]),(false,[138,522,1034,2058,4106]),(false,[2066,4114]),(false,[546]),(false,[]),(false,[140,268,1036,4108,8204]),(false,[276]),(false,[1060,8228]),(false,[196,324,8260]),(false,[208,336,2128,4176]),(false,[608,1120,8288])],1,10⟩
theorem w2437_empty_5_0_0_1_2_0_2 : frontier 4 6 w2437_state_5_0_0_1_2_0_2 = [] := by decide +kernel
theorem w2437_closed_5_0_0_1_2_0_2 : cutEval 4 w2437_state_5_0_0_1_2_0_2 = false := by
  rw [← frontier_correct 4 6,w2437_empty_5_0_0_1_2_0_2]
  rfl
#print axioms w2437_closed_5_0_0_1_2_0_2
end ShanDenseSearch
