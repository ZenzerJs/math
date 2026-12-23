import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_6_1_0_4_1_0 : CutState := ⟨14,[9218,4616,2592,8449,2306,7,56,73,896,3200,12416,5376],[(true,[]),(true,[10244,10248,10256]),(false,[145,529,1041,2065,4113]),(false,[161,1057,4129]),(false,[138]),(false,[530,4114]),(false,[162,4130]),(false,[194]),(false,[140,268,1036,2060,8204]),(false,[]),(false,[164,292,8228]),(false,[196,324,8260]),(false,[592,2128,4176]),(false,[224,1120,4192])],2,10⟩
theorem w2437_empty_6_1_0_4_1_0 : frontier 4 1 w2437_state_6_1_0_4_1_0 = [] := by decide +kernel
theorem w2437_closed_6_1_0_4_1_0 : cutEval 4 w2437_state_6_1_0_4_1_0 = false := by
  rw [← frontier_correct 4 1,w2437_empty_6_1_0_4_1_0]
  rfl
#print axioms w2437_closed_6_1_0_4_1_0
end ShanDenseSearch
