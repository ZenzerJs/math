import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_2_0_1_1_3_0 : CutState := ⟨14,[9217,8736,4616,8452,2305,7,56,73,896,3200,12416,5376],[(true,[6160,6176]),(true,[10242,10248,10256]),(false,[145,529,4113]),(false,[161,4129]),(false,[138,266,1034,2058,8202]),(false,[1042,8210]),(false,[162,290,1058,2082]),(false,[194,322,8258]),(false,[140,1036,2060]),(false,[532,1044]),(false,[164,1060,2084,4132]),(false,[196]),(false,[592,1104]),(false,[224,1120,2144,4192])],2,10⟩
theorem w2437_empty_2_0_1_1_3_0 : frontier 4 7 w2437_state_2_0_1_1_3_0 = [] := by decide +kernel
theorem w2437_closed_2_0_1_1_3_0 : cutEval 4 w2437_state_2_0_1_1_3_0 = false := by
  rw [← frontier_correct 4 7,w2437_empty_2_0_1_1_3_0]
  rfl
#print axioms w2437_closed_2_0_1_1_3_0
end ShanDenseSearch
