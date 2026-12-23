import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_4_0_2_1_2_3 : CutState := ⟨14,[8736,4616,2564,8456,2305,7,56,73,896,3200,12416,5376],[(true,[9217,9218,9220,9232]),(true,[6146,6160,6176]),(false,[145,529,1041,4113,8209]),(false,[161,1057,4129]),(false,[138,1034,2058]),(false,[530]),(false,[2082,4130]),(false,[2114,4162]),(false,[140,1036]),(false,[1044,8212]),(false,[164,292,1060,4132]),(false,[196,324,4164,8260]),(false,[]),(false,[224,1120])],2,10⟩
theorem w2437_empty_4_0_2_1_2_3 : frontier 4 3 w2437_state_4_0_2_1_2_3 = [] := by decide +kernel
theorem w2437_closed_4_0_2_1_2_3 : cutEval 4 w2437_state_4_0_2_1_2_3 = false := by
  rw [← frontier_correct 4 3,w2437_empty_4_0_2_1_2_3]
  rfl
#print axioms w2437_closed_4_0_2_1_2_3
end ShanDenseSearch
