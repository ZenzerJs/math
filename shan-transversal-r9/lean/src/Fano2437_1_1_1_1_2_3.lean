import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_1_1_1_1_2_3 : CutState := ⟨14,[9248,8720,2564,1544,2306,7,56,73,896,3200,12416,5376],[(true,[6145,6176]),(true,[10241,10248]),(false,[145,273,1041,2065,4113]),(false,[161,289,545,2081,4129]),(false,[138,4106,8202]),(false,[]),(false,[546]),(false,[578,4162]),(false,[140,268,4108,8204]),(false,[276]),(false,[]),(false,[196,324,4164,8260]),(false,[208,1104]),(false,[608])],2,10⟩
theorem w2437_empty_1_1_1_1_2_3 : frontier 4 3 w2437_state_1_1_1_1_2_3 = [] := by decide +kernel
theorem w2437_closed_1_1_1_1_2_3 : cutEval 4 w2437_state_1_1_1_1_2_3 = false := by
  rw [← frontier_correct 4 3,w2437_empty_1_1_1_1_2_3]
  rfl
#print axioms w2437_closed_1_1_1_1_2_3
end ShanDenseSearch
