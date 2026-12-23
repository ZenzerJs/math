import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_2_0_2_3_1 : CutState := ⟨15,[8706,4616,8456,2305,7,56,73,896,3200,12416,5376],[(true,[9217,9220,9232,9248]),(true,[6146,6148,6160,6176]),(true,[10244,10256,10272]),(false,[145,529,1041,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,1034,2058]),(false,[146,274,1042,2066,4114]),(false,[162,290,1058,2082,4130]),(false,[194,322,2114,4162]),(false,[140,1036,2060]),(false,[532,1044,8212]),(false,[548,1060,8228]),(false,[8260]),(false,[208,1104]),(false,[224,1120])],3,10⟩
theorem w2437_empty_2_0_2_3_1 : frontier 4 4 w2437_state_2_0_2_3_1 = [] := by decide +kernel
theorem w2437_closed_2_0_2_3_1 : cutEval 4 w2437_state_2_0_2_3_1 = false := by
  rw [← frontier_correct 4 4,w2437_empty_2_0_2_3_1]
  rfl
#print axioms w2437_closed_2_0_2_3_1
end ShanDenseSearch
