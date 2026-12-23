import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_2_0_2_2_3_0_1_0 : CutState := ⟨12,[10242,6160,9217,8736,4612,8456,2305,7,56,73,896,3200,12416,5376],[(false,[145,529]),(false,[161,4129]),(false,[138,522,1034,4106]),(false,[530,1042]),(false,[162,4130]),(false,[]),(false,[140,1036,2060]),(false,[8212]),(false,[292,2084]),(false,[324,8260]),(false,[1104,8272]),(false,[352,2144])],0,10⟩
theorem w2437_empty_2_0_2_2_3_0_1_0 : frontier 4 5 w2437_state_2_0_2_2_3_0_1_0 = [] := by decide +kernel
theorem w2437_closed_2_0_2_2_3_0_1_0 : cutEval 4 w2437_state_2_0_2_2_3_0_1_0 = false := by
  rw [← frontier_correct 4 5,w2437_empty_2_0_2_2_3_0_1_0]
  rfl
#print axioms w2437_closed_2_0_2_2_3_0_1_0
end ShanDenseSearch
