import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_4_1_2_1_0_1_0_2_1 : CutState := ⟨11,[273,6176,9217,8720,4609,2564,8456,2306,7,56,73,896,3200,12416,5376],[(false,[161]),(false,[138,522,4106]),(false,[4114]),(false,[546]),(false,[578]),(false,[140,1036,4108]),(false,[148,4116]),(false,[8228]),(false,[]),(false,[2128]),(false,[8288])],0,9⟩
theorem w2437_empty_4_1_2_1_0_1_0_2_1 : frontier 4 3 w2437_state_4_1_2_1_0_1_0_2_1 = [] := by decide +kernel
theorem w2437_closed_4_1_2_1_0_1_0_2_1 : cutEval 4 w2437_state_4_1_2_1_0_1_0_2_1 = false := by
  rw [← frontier_correct 4 3,w2437_empty_4_1_2_1_0_1_0_2_1]
  rfl
#print axioms w2437_closed_4_1_2_1_0_1_0_2_1
end ShanDenseSearch
