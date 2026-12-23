import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_1_0_3_2_1_1 : CutState := ⟨14,[9220,8706,2568,1568,2305,7,56,73,896,3200,12416,5376],[(true,[6148]),(true,[10256,10272]),(false,[145,529,1041,4113,8209]),(false,[161,4129,8225]),(false,[138,266,1034,4106]),(false,[146,1042]),(false,[162,290]),(false,[322]),(false,[140,268,4108]),(false,[532]),(false,[]),(false,[]),(false,[592,4176]),(false,[2144,4192])],2,10⟩
theorem w2437_empty_1_0_3_2_1_1 : frontier 4 2 w2437_state_1_0_3_2_1_1 = [] := by decide +kernel
theorem w2437_closed_1_0_3_2_1_1 : cutEval 4 w2437_state_1_0_3_2_1_1 = false := by
  rw [← frontier_correct 4 2,w2437_empty_1_0_3_2_1_1]
  rfl
#print axioms w2437_closed_1_0_3_2_1_1
end ShanDenseSearch
