import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_1_0_2_3_1 : CutState := ⟨15,[8706,2592,1552,2305,7,56,73,896,3200,12416,5376],[(true,[9217,9220,9224,9248]),(true,[6146,6148,6152,6160]),(true,[10244,10248,10256]),(false,[145,4113,8209]),(false,[161,1057,4129,8225]),(false,[138,266,1034,2058,4106]),(false,[2066,4114]),(false,[162,1058,4130]),(false,[194,322,2114,4162]),(false,[140,268,524,1036,2060,4108,8204]),(false,[]),(false,[1060,8228]),(false,[8260]),(false,[2128,4176]),(false,[224,1120,4192,8288])],3,10⟩
theorem w2437_empty_1_0_2_3_1 : frontier 4 4 w2437_state_1_0_2_3_1 = [] := by decide +kernel
theorem w2437_closed_1_0_2_3_1 : cutEval 4 w2437_state_1_0_2_3_1 = false := by
  rw [← frontier_correct 4 4,w2437_empty_1_0_2_3_1]
  rfl
#print axioms w2437_closed_1_0_2_3_1
end ShanDenseSearch
