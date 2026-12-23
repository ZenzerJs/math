import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_5_0_2_1_2_2 : CutState := ⟨14,[9220,8720,2564,8456,2305,7,56,73,896,3200,12416,5376],[(true,[6152]),(true,[10242,10272]),(false,[145,1041,4113]),(false,[161,545,1057,4129,8225]),(false,[138,522,1034,2058,4106]),(false,[]),(false,[546]),(false,[]),(false,[140,4108]),(false,[148,276,4116]),(false,[]),(false,[196,324,4164]),(false,[208,336,1104,2128]),(false,[1120,8288])],2,10⟩
theorem w2437_empty_5_0_2_1_2_2 : frontier 4 1 w2437_state_5_0_2_1_2_2 = [] := by decide +kernel
theorem w2437_closed_5_0_2_1_2_2 : cutEval 4 w2437_state_5_0_2_1_2_2 = false := by
  rw [← frontier_correct 4 1,w2437_empty_5_0_2_1_2_2]
  rfl
#print axioms w2437_closed_5_0_2_1_2_2
end ShanDenseSearch
