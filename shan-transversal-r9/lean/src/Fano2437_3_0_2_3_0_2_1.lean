import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_3_0_2_3_0_2_1 : CutState := ⟨13,[9218,8736,4609,2576,8456,2305,7,56,73,896,3200,12416,5376],[(true,[10244]),(false,[145,1041,8209]),(false,[161,1057]),(false,[138,522,2058,4106]),(false,[]),(false,[2082,4130]),(false,[194,2114,4162]),(false,[140,524,1036,2060,4108]),(false,[1044,8212]),(false,[]),(false,[]),(false,[1104,8272]),(false,[2144])],1,10⟩
theorem w2437_empty_3_0_2_3_0_2_1 : frontier 4 1 w2437_state_3_0_2_3_0_2_1 = [] := by decide +kernel
theorem w2437_closed_3_0_2_3_0_2_1 : cutEval 4 w2437_state_3_0_2_3_0_2_1 = false := by
  rw [← frontier_correct 4 1,w2437_empty_3_0_2_3_0_2_1]
  rfl
#print axioms w2437_closed_3_0_2_3_0_2_1
end ShanDenseSearch
