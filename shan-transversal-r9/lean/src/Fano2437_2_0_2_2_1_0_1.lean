import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_2_0_2_2_1_0_1 : CutState := ⟨13,[6160,9217,8706,4612,8456,2305,7,56,73,896,3200,12416,5376],[(true,[10244,10272]),(false,[145,529]),(false,[161,545,4129]),(false,[138,1034,2058,4106]),(false,[146,1042]),(false,[162,2082,4130]),(false,[]),(false,[140,1036,2060]),(false,[1044,8212]),(false,[]),(false,[8260]),(false,[208,336,1104,8272]),(false,[352,2144])],1,10⟩
theorem w2437_empty_2_0_2_2_1_0_1 : frontier 4 2 w2437_state_2_0_2_2_1_0_1 = [] := by decide +kernel
theorem w2437_closed_2_0_2_2_1_0_1 : cutEval 4 w2437_state_2_0_2_2_1_0_1 = false := by
  rw [← frontier_correct 4 2,w2437_empty_2_0_2_2_1_0_1]
  rfl
#print axioms w2437_closed_2_0_2_2_1_0_1
end ShanDenseSearch
