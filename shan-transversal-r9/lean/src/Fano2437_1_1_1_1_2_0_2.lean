import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_1_1_1_1_2_0_2 : CutState := ⟨13,[6160,9217,8720,2564,1544,2306,7,56,73,896,3200,12416,5376],[(true,[10248,10272]),(false,[145,273]),(false,[161,289,545,2081,4129]),(false,[138,4106,8202]),(false,[]),(false,[546]),(false,[578]),(false,[140,268,4108,8204]),(false,[148,276]),(false,[]),(false,[324,8260]),(false,[208,1104]),(false,[608])],1,10⟩
theorem w2437_empty_1_1_1_1_2_0_2 : frontier 4 2 w2437_state_1_1_1_1_2_0_2 = [] := by decide +kernel
theorem w2437_closed_1_1_1_1_2_0_2 : cutEval 4 w2437_state_1_1_1_1_2_0_2 = false := by
  rw [← frontier_correct 4 2,w2437_empty_1_1_1_1_2_0_2]
  rfl
#print axioms w2437_closed_1_1_1_1_2_0_2
end ShanDenseSearch
