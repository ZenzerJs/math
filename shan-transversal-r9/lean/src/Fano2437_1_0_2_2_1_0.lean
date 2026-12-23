import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_1_0_2_2_1_0 : CutState := ⟨14,[9217,8706,2568,1552,2305,7,56,73,896,3200,12416,5376],[(true,[6160,6176]),(true,[10244,10256,10272]),(false,[145,4113]),(false,[161,545,4129]),(false,[138,266,1034,4106]),(false,[146,274,2066,4114]),(false,[162,1058,4130]),(false,[194,322]),(false,[140,268,1036,4108,8204]),(false,[8212]),(false,[548,1060,8228]),(false,[8260]),(false,[2128,4176]),(false,[608,4192])],2,10⟩
theorem w2437_empty_1_0_2_2_1_0 : frontier 4 6 w2437_state_1_0_2_2_1_0 = [] := by decide +kernel
theorem w2437_closed_1_0_2_2_1_0 : cutEval 4 w2437_state_1_0_2_2_1_0 = false := by
  rw [← frontier_correct 4 6,w2437_empty_1_0_2_2_1_0]
  rfl
#print axioms w2437_closed_1_0_2_2_1_0
end ShanDenseSearch
