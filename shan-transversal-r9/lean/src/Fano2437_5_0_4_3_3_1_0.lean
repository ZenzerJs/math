import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_5_0_4_3_3_1_0 : CutState := ⟨13,[6146,9218,8712,2576,8480,2305,7,56,73,896,3200,12416,5376],[(true,[10244]),(false,[145,1041,4113,8209]),(false,[161,545,1057,4129]),(false,[138,266]),(false,[146,274]),(false,[546]),(false,[194,322]),(false,[140,268,1036,2060,4108]),(false,[276]),(false,[]),(false,[324]),(false,[1104,8272]),(false,[608])],1,10⟩
theorem w2437_empty_5_0_4_3_3_1_0 : frontier 4 4 w2437_state_5_0_4_3_3_1_0 = [] := by decide +kernel
theorem w2437_closed_5_0_4_3_3_1_0 : cutEval 4 w2437_state_5_0_4_3_3_1_0 = false := by
  rw [← frontier_correct 4 4,w2437_empty_5_0_4_3_3_1_0]
  rfl
#print axioms w2437_closed_5_0_4_3_3_1_0
end ShanDenseSearch
