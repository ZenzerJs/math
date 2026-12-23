import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_2_0_4_1_1 : CutState := ⟨15,[8706,4640,8480,2305,7,56,73,896,3200,12416,5376],[(true,[9217,9220,9224,9232]),(true,[6146,6148,6152,6160]),(true,[10244,10248,10256]),(false,[145,529,1041,4113,8209]),(false,[161,1057]),(false,[138,266,1034,2058,4106]),(false,[146,1042]),(false,[162,1058,2082]),(false,[194,322,2114,4162]),(false,[140,268,524,1036,2060,4108,8204]),(false,[]),(false,[1060]),(false,[8260]),(false,[208,1104]),(false,[224,1120,2144])],3,10⟩
theorem w2437_empty_2_0_4_1_1 : frontier 4 4 w2437_state_2_0_4_1_1 = [] := by decide +kernel
theorem w2437_closed_2_0_4_1_1 : cutEval 4 w2437_state_2_0_4_1_1 = false := by
  rw [← frontier_correct 4 4,w2437_empty_2_0_4_1_1]
  rfl
#print axioms w2437_closed_2_0_4_1_1
end ShanDenseSearch
