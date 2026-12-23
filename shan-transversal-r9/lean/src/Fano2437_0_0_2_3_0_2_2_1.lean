import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_0_0_2_3_0_2_2_1 : CutState := ⟨12,[10244,6152,8736,4609,2576,8456,2305,7,56,73,896,3200,12416,5376],[(false,[145,1041,8209]),(false,[161,1057]),(false,[138,522,1034]),(false,[8210]),(false,[2082]),(false,[2114]),(false,[140,524,1036]),(false,[1044]),(false,[4132]),(false,[196,4164]),(false,[]),(false,[2144])],0,10⟩
theorem w2437_empty_0_0_2_3_0_2_2_1 : frontier 4 4 w2437_state_0_0_2_3_0_2_2_1 = [] := by decide +kernel
theorem w2437_closed_0_0_2_3_0_2_2_1 : cutEval 4 w2437_state_0_0_2_3_0_2_2_1 = false := by
  rw [← frontier_correct 4 4,w2437_empty_0_0_2_3_0_2_2_1]
  rfl
#print axioms w2437_closed_0_0_2_3_0_2_2_1
end ShanDenseSearch
