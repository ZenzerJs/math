import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_0_1_2_3_0_1_1_0 : CutState := ⟨12,[10241,6152,8708,4609,2576,8456,2306,7,56,73,896,3200,12416,5376],[(false,[145,273,1041]),(false,[161,289,1057]),(false,[138,522,1034]),(false,[1042,8210]),(false,[546]),(false,[]),(false,[140,1036]),(false,[148,276,4116]),(false,[2084,4132]),(false,[2116]),(false,[208,336]),(false,[2144])],0,10⟩
theorem w2437_empty_0_1_2_3_0_1_1_0 : frontier 4 5 w2437_state_0_1_2_3_0_1_1_0 = [] := by decide +kernel
theorem w2437_closed_0_1_2_3_0_1_1_0 : cutEval 4 w2437_state_0_1_2_3_0_1_1_0 = false := by
  rw [← frontier_correct 4 5,w2437_empty_0_1_2_3_0_1_1_0]
  rfl
#print axioms w2437_closed_0_1_2_3_0_1_1_0
end ShanDenseSearch
