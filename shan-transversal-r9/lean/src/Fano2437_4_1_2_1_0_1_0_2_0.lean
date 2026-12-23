import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_4_1_2_1_0_1_0_2_0 : CutState := ⟨11,[145,6176,9217,8720,4609,2564,8456,2306,7,56,73,896,3200,12416,5376],[(false,[289]),(false,[138,522,1034,4106]),(false,[4114]),(false,[546]),(false,[]),(false,[140,1036,4108]),(false,[276,4116]),(false,[8228]),(false,[]),(false,[336,2128]),(false,[])],0,9⟩
theorem w2437_empty_4_1_2_1_0_1_0_2_0 : frontier 4 1 w2437_state_4_1_2_1_0_1_0_2_0 = [] := by decide +kernel
theorem w2437_closed_4_1_2_1_0_1_0_2_0 : cutEval 4 w2437_state_4_1_2_1_0_1_0_2_0 = false := by
  rw [← frontier_correct 4 1,w2437_empty_4_1_2_1_0_1_0_2_0]
  rfl
#print axioms w2437_closed_4_1_2_1_0_1_0_2_0
end ShanDenseSearch
