import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_4_1_0_1_1_3 : CutState := ⟨14,[4616,2564,8449,2306,7,56,73,896,3200,12416,5376],[(true,[9218,9220,9224,9232,9248]),(true,[6145,6160,6176]),(false,[145,529,1041,2065,4113]),(false,[161,545,1057,2081,4129]),(false,[138,1034,8202]),(false,[530,4114]),(false,[546,4130]),(false,[]),(false,[140,268,1036,8204]),(false,[148,276,4116,8212]),(false,[164,292,4132,8228]),(false,[196,324,8260]),(false,[208,592,1104,2128,4176]),(false,[224,608,1120,2144,4192])],3,10⟩
theorem w2437_empty_4_1_0_1_1_3 : frontier 4 1 w2437_state_4_1_0_1_1_3 = [] := by decide +kernel
theorem w2437_closed_4_1_0_1_1_3 : cutEval 4 w2437_state_4_1_0_1_1_3 = false := by
  rw [← frontier_correct 4 1,w2437_empty_4_1_0_1_1_3]
  rfl
#print axioms w2437_closed_4_1_0_1_1_3
end ShanDenseSearch
