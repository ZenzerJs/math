import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_6_1_2_3_1_1 : CutState := ⟨14,[9218,4610,2576,8456,2306,7,56,73,896,3200,12416,5376],[(true,[6152]),(true,[10241,10244,10272]),(false,[145,273,1041,4113,8209]),(false,[161,289,545,1057,2081,4129,8225]),(false,[138]),(false,[146]),(false,[]),(false,[194]),(false,[140,524,1036,2060,4108]),(false,[148]),(false,[]),(false,[196]),(false,[208,336,1104,8272]),(false,[2144])],2,10⟩
theorem w2437_empty_6_1_2_3_1_1 : frontier 4 3 w2437_state_6_1_2_3_1_1 = [] := by decide +kernel
theorem w2437_closed_6_1_2_3_1_1 : cutEval 4 w2437_state_6_1_2_3_1_1 = false := by
  rw [← frontier_correct 4 3,w2437_empty_6_1_2_3_1_1]
  rfl
#print axioms w2437_closed_6_1_2_3_1_1
end ShanDenseSearch
