import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_3_1_4_3_0_1_1 : CutState := ⟨13,[9218,8708,4609,2576,8480,2306,7,56,73,896,3200,12416,5376],[(true,[10241,10248]),(false,[145,273,1041,8209]),(false,[161,1057,2081]),(false,[138,522,4106]),(false,[]),(false,[546]),(false,[578]),(false,[140,268,1036,2060,4108]),(false,[148,276]),(false,[]),(false,[]),(false,[208,336,1104,8272]),(false,[608,2144,4192])],1,10⟩
theorem w2437_empty_3_1_4_3_0_1_1 : frontier 4 1 w2437_state_3_1_4_3_0_1_1 = [] := by decide +kernel
theorem w2437_closed_3_1_4_3_0_1_1 : cutEval 4 w2437_state_3_1_4_3_0_1_1 = false := by
  rw [← frontier_correct 4 1,w2437_empty_3_1_4_3_0_1_1]
  rfl
#print axioms w2437_closed_3_1_4_3_0_1_1
end ShanDenseSearch
