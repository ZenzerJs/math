import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_1_0_1_3_1_2 : CutState := ⟨14,[9232,8706,2592,1544,2305,7,56,73,896,3200,12416,5376],[(true,[6160]),(true,[10244,10248]),(false,[145,529,4113]),(false,[161,1057,4129,8225]),(false,[138,266,2058,4106]),(false,[2066,4114]),(false,[162,290,1058]),(false,[194,322,2114,4162]),(false,[140,268,2060,4108,8204]),(false,[532]),(false,[1060,8228]),(false,[8260]),(false,[592,4176]),(false,[224,1120,8288])],2,10⟩
theorem w2437_empty_1_0_1_3_1_2 : frontier 4 2 w2437_state_1_0_1_3_1_2 = [] := by decide +kernel
theorem w2437_closed_1_0_1_3_1_2 : cutEval 4 w2437_state_1_0_1_3_1_2 = false := by
  rw [← frontier_correct 4 2,w2437_empty_1_0_1_3_1_2]
  rfl
#print axioms w2437_closed_1_0_1_3_1_2
end ShanDenseSearch
