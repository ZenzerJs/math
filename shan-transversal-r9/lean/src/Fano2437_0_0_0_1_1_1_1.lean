import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_0_0_0_1_1_1_1 : CutState := ⟨13,[6160,8720,4616,2564,8450,2305,7,56,73,896,3200,12416,5376],[(true,[10248,10272]),(false,[145,1041]),(false,[161,545,1057,4129,8225]),(false,[138,1034,2058]),(false,[]),(false,[546]),(false,[2114,4162]),(false,[140,268,1036,8204]),(false,[148,276,1044]),(false,[]),(false,[196,324,8260]),(false,[208,1104]),(false,[608])],1,10⟩
theorem w2437_empty_0_0_0_1_1_1_1 : frontier 4 2 w2437_state_0_0_0_1_1_1_1 = [] := by decide +kernel
theorem w2437_closed_0_0_0_1_1_1_1 : cutEval 4 w2437_state_0_0_0_1_1_1_1 = false := by
  rw [← frontier_correct 4 2,w2437_empty_0_0_0_1_1_1_1]
  rfl
#print axioms w2437_closed_0_0_0_1_1_1_1
end ShanDenseSearch
