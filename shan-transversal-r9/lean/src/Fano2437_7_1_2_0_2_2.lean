import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_7_1_2_0_2_2 : CutState := ⟨14,[9232,4616,1538,8456,2306,7,56,73,896,3200,12416,5376],[(true,[6145,6160]),(true,[10241,10244,10272]),(false,[145,273,529,2065,4113]),(false,[289,545,1057,2081,4129,8225]),(false,[138]),(false,[146,4114]),(false,[162,8226]),(false,[194,4162,8258]),(false,[140,1036,2060]),(false,[148,4116]),(false,[]),(false,[4164]),(false,[208]),(false,[1120])],2,10⟩
theorem w2437_empty_7_1_2_0_2_2 : frontier 4 3 w2437_state_7_1_2_0_2_2 = [] := by decide +kernel
theorem w2437_closed_7_1_2_0_2_2 : cutEval 4 w2437_state_7_1_2_0_2_2 = false := by
  rw [← frontier_correct 4 3,w2437_empty_7_1_2_0_2_2]
  rfl
#print axioms w2437_closed_7_1_2_0_2_2
end ShanDenseSearch
