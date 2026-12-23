import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_6_0_4_3_0_1_0 : CutState := ⟨13,[6146,9218,4609,2576,8480,2305,7,56,73,896,3200,12416,5376],[(true,[10244,10248]),(false,[145,1041,8209]),(false,[161,1057]),(false,[138,266,522]),(false,[146,274]),(false,[546]),(false,[194]),(false,[140,268,524,1036,2060,4108,8204]),(false,[276]),(false,[]),(false,[]),(false,[208,336,1104,8272]),(false,[608,2144,4192])],1,10⟩
theorem w2437_empty_6_0_4_3_0_1_0 : frontier 4 2 w2437_state_6_0_4_3_0_1_0 = [] := by decide +kernel
theorem w2437_closed_6_0_4_3_0_1_0 : cutEval 4 w2437_state_6_0_4_3_0_1_0 = false := by
  rw [← frontier_correct 4 2,w2437_empty_6_0_4_3_0_1_0]
  rfl
#print axioms w2437_closed_6_0_4_3_0_1_0
end ShanDenseSearch
