import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_1_0_3_2_0 : CutState := ⟨15,[8705,2568,1568,2305,7,56,73,896,3200,12416,5376],[(true,[9218,9220,9224,9232]),(true,[6146,6148,6160,6176]),(true,[10242,10244,10256,10272]),(false,[145,1041,4113]),(false,[161,4129]),(false,[138,266,1034,4106,8202]),(false,[146,530,1042,4114,8210]),(false,[162,290,2082,4130,8226]),(false,[8258]),(false,[140,268,1036,4108,8204]),(false,[148,532,1044,4116,8212]),(false,[164,292,2084,4132,8228]),(false,[8260]),(false,[592,4176]),(false,[2144,4192])],3,10⟩
theorem w2437_empty_1_0_3_2_0 : frontier 4 4 w2437_state_1_0_3_2_0 = [] := by decide +kernel
theorem w2437_closed_1_0_3_2_0 : cutEval 4 w2437_state_1_0_3_2_0 = false := by
  rw [← frontier_correct 4 4,w2437_empty_1_0_3_2_0]
  rfl
#print axioms w2437_closed_1_0_3_2_0
end ShanDenseSearch
