import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_1_0_2_2_2_1 : CutState := ⟨14,[9218,8708,2568,1552,2305,7,56,73,896,3200,12416,5376],[(true,[6146]),(true,[10256,10272]),(false,[145,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,266,4106]),(false,[]),(false,[546]),(false,[]),(false,[140,268,1036,4108]),(false,[148,276]),(false,[164,1060]),(false,[324]),(false,[2128,4176]),(false,[608,4192])],2,10⟩
theorem w2437_empty_1_0_2_2_2_1 : frontier 4 2 w2437_state_1_0_2_2_2_1 = [] := by decide +kernel
theorem w2437_closed_1_0_2_2_2_1 : cutEval 4 w2437_state_1_0_2_2_2_1 = false := by
  rw [← frontier_correct 4 2,w2437_empty_1_0_2_2_2_1]
  rfl
#print axioms w2437_closed_1_0_2_2_2_1
end ShanDenseSearch
