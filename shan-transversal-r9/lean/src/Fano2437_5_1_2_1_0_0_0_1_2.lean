import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_5_1_2_1_0_0_0_1_2 : CutState := ⟨11,[1041,10272,6152,9218,8705,2564,8456,2306,7,56,73,896,3200,12416,5376],[(false,[161,289,4129]),(false,[138,522]),(false,[]),(false,[546]),(false,[578]),(false,[140,1036]),(false,[276,8212]),(false,[164,292]),(false,[]),(false,[336,2128]),(false,[])],0,9⟩
theorem w2437_empty_5_1_2_1_0_0_0_1_2 : frontier 4 1 w2437_state_5_1_2_1_0_0_0_1_2 = [] := by decide +kernel
theorem w2437_closed_5_1_2_1_0_0_0_1_2 : cutEval 4 w2437_state_5_1_2_1_0_0_0_1_2 = false := by
  rw [← frontier_correct 4 1,w2437_empty_5_1_2_1_0_0_0_1_2]
  rfl
#print axioms w2437_closed_5_1_2_1_0_0_0_1_2
end ShanDenseSearch
