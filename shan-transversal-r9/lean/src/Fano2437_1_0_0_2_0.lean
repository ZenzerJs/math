import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_1_0_0_2_0 : CutState := ⟨15,[8706,2568,1537,2305,7,56,73,896,3200,12416,5376],[(true,[9220,9224,9232,9248]),(true,[6146,6148,6160,6176]),(true,[10244,10256,10272]),(false,[145,4113,8209]),(false,[161,4129,8225]),(false,[138,266,1034,4106]),(false,[146,274,1042,2066,4114]),(false,[162,290,1058,2082,4130]),(false,[194,4162]),(false,[140,268,1036,4108,8204]),(false,[532,1044,8212]),(false,[548,1060,8228]),(false,[]),(false,[592,2128,4176]),(false,[608,2144,4192])],3,10⟩
theorem w2437_empty_1_0_0_2_0 : frontier 4 4 w2437_state_1_0_0_2_0 = [] := by decide +kernel
theorem w2437_closed_1_0_0_2_0 : cutEval 4 w2437_state_1_0_0_2_0 = false := by
  rw [← frontier_correct 4 4,w2437_empty_1_0_0_2_0]
  rfl
#print axioms w2437_closed_1_0_0_2_0
end ShanDenseSearch
