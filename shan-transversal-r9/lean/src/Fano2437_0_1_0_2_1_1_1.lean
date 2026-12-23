import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_0_1_0_2_1_1_1 : CutState := ⟨13,[6148,8708,4624,2568,8449,2306,7,56,73,896,3200,12416,5376],[(true,[10256,10272]),(false,[145,1041,2065]),(false,[161,545,1057,2081,4129]),(false,[138,1034,4106,8202]),(false,[]),(false,[546]),(false,[]),(false,[140,268,1036]),(false,[148,276]),(false,[]),(false,[196,324]),(false,[2128]),(false,[608,2144,4192])],1,10⟩
theorem w2437_empty_0_1_0_2_1_1_1 : frontier 4 1 w2437_state_0_1_0_2_1_1_1 = [] := by decide +kernel
theorem w2437_closed_0_1_0_2_1_1_1 : cutEval 4 w2437_state_0_1_0_2_1_1_1 = false := by
  rw [← frontier_correct 4 1,w2437_empty_0_1_0_2_1_1_1]
  rfl
#print axioms w2437_closed_0_1_0_2_1_1_1
end ShanDenseSearch
