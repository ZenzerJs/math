import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_0_0_4_3_0_0_1 : CutState := ⟨13,[6148,8706,4609,2576,8480,2305,7,56,73,896,3200,12416,5376],[(true,[10248]),(false,[145,1041,8209]),(false,[161,1057]),(false,[138,266,1034,2058,4106]),(false,[274]),(false,[2082,4130]),(false,[194,2114,4162]),(false,[140,268,524,1036,8204]),(false,[1044,8212]),(false,[548]),(false,[]),(false,[208,336,1104,8272]),(false,[608,2144,4192])],1,10⟩
theorem w2437_empty_0_0_4_3_0_0_1 : frontier 4 6 w2437_state_0_0_4_3_0_0_1 = [] := by decide +kernel
theorem w2437_closed_0_0_4_3_0_0_1 : cutEval 4 w2437_state_0_0_4_3_0_0_1 = false := by
  rw [← frontier_correct 4 6,w2437_empty_0_0_4_3_0_0_1]
  rfl
#print axioms w2437_closed_0_0_4_3_0_0_1
end ShanDenseSearch
