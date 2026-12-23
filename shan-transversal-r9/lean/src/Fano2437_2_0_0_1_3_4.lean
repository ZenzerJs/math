import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_2_0_0_1_3_4 : CutState := ⟨14,[8736,4616,8450,2305,7,56,73,896,3200,12416,5376],[(true,[6146,6148,6160,6176]),(true,[10244,10248,10256]),(false,[145,529,1041,4113,8209]),(false,[161,1057,4129]),(false,[138,1034,2058]),(false,[530,1042]),(false,[162,1058,2082,4130]),(false,[194,2114,4162]),(false,[140,268,1036,2060,8204]),(false,[1044,8212]),(false,[164,292,1060,2084]),(false,[196,324,2116,8260]),(false,[592,1104]),(false,[224,1120,2144,4192])],3,10⟩
theorem w2437_empty_2_0_0_1_3_4 : frontier 4 1 w2437_state_2_0_0_1_3_4 = [] := by decide +kernel
theorem w2437_closed_2_0_0_1_3_4 : cutEval 4 w2437_state_2_0_0_1_3_4 = false := by
  rw [← frontier_correct 4 1,w2437_empty_2_0_0_1_3_4]
  rfl
#print axioms w2437_closed_2_0_0_1_3_4
end ShanDenseSearch
