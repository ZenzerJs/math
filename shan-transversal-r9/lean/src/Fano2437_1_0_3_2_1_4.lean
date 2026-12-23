import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_1_0_3_2_1_4 : CutState := ⟨14,[8706,2568,1568,2305,7,56,73,896,3200,12416,5376],[(true,[6146,6148,6160,6176]),(true,[10244,10256,10272]),(false,[145,529,1041,4113,8209]),(false,[161,4129,8225]),(false,[138,266,1034,4106]),(false,[146,1042,4114]),(false,[162,290,2082,4130]),(false,[194,322,2114,4162]),(false,[140,268,1036,4108,8204]),(false,[532,1044,8212]),(false,[8228]),(false,[8260]),(false,[592,4176]),(false,[2144,4192])],3,10⟩
theorem w2437_empty_1_0_3_2_1_4 : frontier 4 1 w2437_state_1_0_3_2_1_4 = [] := by decide +kernel
theorem w2437_closed_1_0_3_2_1_4 : cutEval 4 w2437_state_1_0_3_2_1_4 = false := by
  rw [← frontier_correct 4 1,w2437_empty_1_0_3_2_1_4]
  rfl
#print axioms w2437_closed_1_0_3_2_1_4
end ShanDenseSearch
