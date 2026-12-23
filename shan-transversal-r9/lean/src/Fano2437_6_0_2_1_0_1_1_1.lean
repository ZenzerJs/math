import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_6_0_2_1_0_1_1_1 : CutState := ⟨12,[10272,6152,9218,4609,2564,8456,2305,7,56,73,896,3200,12416,5376],[(false,[145,1041,8209]),(false,[161,1057]),(false,[138,522]),(false,[2066]),(false,[546,4130]),(false,[2114,4162]),(false,[140,1036]),(false,[276,8212]),(false,[164,292,1060]),(false,[]),(false,[336,2128]),(false,[224,352])],0,10⟩
theorem w2437_empty_6_0_2_1_0_1_1_1 : frontier 4 5 w2437_state_6_0_2_1_0_1_1_1 = [] := by decide +kernel
theorem w2437_closed_6_0_2_1_0_1_1_1 : cutEval 4 w2437_state_6_0_2_1_0_1_1_1 = false := by
  rw [← frontier_correct 4 5,w2437_empty_6_0_2_1_0_1_1_1]
  rfl
#print axioms w2437_closed_6_0_2_1_0_1_1_1
end ShanDenseSearch
