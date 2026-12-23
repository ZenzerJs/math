import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2436_state_0_0_3_1_1_0 : CutState := ⟨13,[9217,4624,1544,8464,2305,7,56,73,896,3200,12416,5376],[(true,[6152]),(false,[145]),(false,[161,545,4129]),(false,[138,266,2058,4106,8202]),(false,[146,1042,2066]),(false,[162,1058]),(false,[194,322,8258]),(false,[140,268,2060,4108,8204]),(false,[148,1044,2068]),(false,[164,1060]),(false,[196,324,8260]),(false,[208,1104]),(false,[1120])],1,11⟩
theorem w2436_frontier_0_0_3_1_1_0 : frontier 4 3 w2436_state_0_0_3_1_1_0 = [] := by decide +kernel
theorem w2436_closed_0_0_3_1_1_0 : cutEval 4 w2436_state_0_0_3_1_1_0 = false := by
  rw [← frontier_correct 4 3, w2436_frontier_0_0_3_1_1_0]
  rfl
#print axioms w2436_closed_0_0_3_1_1_0
end ShanDenseSearch
