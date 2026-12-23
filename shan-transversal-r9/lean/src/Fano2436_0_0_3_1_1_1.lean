import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2436_state_0_0_3_1_1_1 : CutState := ⟨13,[9218,4624,1544,8464,2305,7,56,73,896,3200,12416,5376],[(true,[6146,6152]),(false,[145,1041]),(false,[161,545,1057,4129,8225]),(false,[138,266,2058,4106]),(false,[146,2066]),(false,[162]),(false,[194,322,2114,4162]),(false,[268,2060,4108,8204]),(false,[148,1044]),(false,[1060]),(false,[324,8260]),(false,[208,1104]),(false,[1120])],1,11⟩
theorem w2436_frontier_0_0_3_1_1_1 : frontier 4 4 w2436_state_0_0_3_1_1_1 = [] := by decide +kernel
theorem w2436_closed_0_0_3_1_1_1 : cutEval 4 w2436_state_0_0_3_1_1_1 = false := by
  rw [← frontier_correct 4 4, w2436_frontier_0_0_3_1_1_1]
  rfl
#print axioms w2436_closed_0_0_3_1_1_1
end ShanDenseSearch
