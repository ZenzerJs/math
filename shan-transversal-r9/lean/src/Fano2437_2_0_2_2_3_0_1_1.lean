import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_2_0_2_2_3_0_1_1 : CutState := ⟨12,[10244,6160,9217,8736,4612,8456,2305,7,56,73,896,3200,12416,5376],[(false,[145,529]),(false,[161,4129]),(false,[138,522,1034,2058,4106]),(false,[]),(false,[2082]),(false,[]),(false,[140,1036]),(false,[1044]),(false,[164,292]),(false,[196,324]),(false,[1104,8272]),(false,[352,2144])],0,10⟩
theorem w2437_empty_2_0_2_2_3_0_1_1 : frontier 4 1 w2437_state_2_0_2_2_3_0_1_1 = [] := by decide +kernel
theorem w2437_closed_2_0_2_2_3_0_1_1 : cutEval 4 w2437_state_2_0_2_2_3_0_1_1 = false := by
  rw [← frontier_correct 4 1,w2437_empty_2_0_2_2_3_0_1_1]
  rfl
#print axioms w2437_closed_2_0_2_2_3_0_1_1
end ShanDenseSearch
