import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_0_0_2_2_1_3_1_0 : CutState := ⟨12,[10242,6160,8736,4610,2568,8456,2305,7,56,73,896,3200,12416,5376],[(false,[145,529,1041,8209]),(false,[161,1057,4129]),(false,[138,1034]),(false,[1042]),(false,[162,290]),(false,[194,322]),(false,[140,1036,4108]),(false,[]),(false,[2084]),(false,[2116]),(false,[]),(false,[2144])],0,10⟩
theorem w2437_empty_0_0_2_2_1_3_1_0 : frontier 4 4 w2437_state_0_0_2_2_1_3_1_0 = [] := by decide +kernel
theorem w2437_closed_0_0_2_2_1_3_1_0 : cutEval 4 w2437_state_0_0_2_2_1_3_1_0 = false := by
  rw [← frontier_correct 4 4,w2437_empty_0_0_2_2_1_3_1_0]
  rfl
#print axioms w2437_closed_0_0_2_2_1_3_1_0
end ShanDenseSearch
