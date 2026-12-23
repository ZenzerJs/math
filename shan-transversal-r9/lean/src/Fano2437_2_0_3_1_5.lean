import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_2_0_3_1_5 : CutState := ⟨15,[4624,8464,2305,7,56,73,896,3200,12416,5376],[(true,[9217,9218,9220,9224,9248]),(true,[6146,6148,6152,6176]),(true,[10242,10244,10248,10272]),(false,[145,1041]),(false,[161,545,1057,4129,8225]),(false,[138,266,522,1034,2058,4106,8202]),(false,[146,1042,2066]),(false,[162,1058]),(false,[194,322,2114,4162,8258]),(false,[140,268,524,1036,2060,4108,8204]),(false,[148,1044,2068]),(false,[164,1060]),(false,[196,324,2116,4164,8260]),(false,[208,1104,2128]),(false,[224,1120])],4,10⟩
theorem w2437_empty_2_0_3_1_5 : frontier 4 1 w2437_state_2_0_3_1_5 = [] := by decide +kernel
theorem w2437_closed_2_0_3_1_5 : cutEval 4 w2437_state_2_0_3_1_5 = false := by
  rw [← frontier_correct 4 1,w2437_empty_2_0_3_1_5]
  rfl
#print axioms w2437_closed_2_0_3_1_5
end ShanDenseSearch
