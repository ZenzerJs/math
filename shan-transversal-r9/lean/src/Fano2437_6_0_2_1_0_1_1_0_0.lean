import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_6_0_2_1_0_1_1_0_0 : CutState := ⟨11,[145,10256,6152,9218,4609,2564,8456,2305,7,56,73,896,3200,12416,5376],[(false,[1057,8225]),(false,[138,522]),(false,[530,4114]),(false,[2082]),(false,[2114]),(false,[140,1036]),(false,[276,1044]),(false,[8228]),(false,[]),(false,[336]),(false,[2144])],0,9⟩
theorem w2437_empty_6_0_2_1_0_1_1_0_0 : frontier 4 4 w2437_state_6_0_2_1_0_1_1_0_0 = [] := by decide +kernel
theorem w2437_closed_6_0_2_1_0_1_1_0_0 : cutEval 4 w2437_state_6_0_2_1_0_1_1_0_0 = false := by
  rw [← frontier_correct 4 4,w2437_empty_6_0_2_1_0_1_1_0_0]
  rfl
#print axioms w2437_closed_6_0_2_1_0_1_1_0_0
end ShanDenseSearch
