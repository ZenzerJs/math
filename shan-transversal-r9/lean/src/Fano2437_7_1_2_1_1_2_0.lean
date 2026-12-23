import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_7_1_2_1_1_2_0 : CutState := ⟨13,[6148,9220,4610,1544,8456,2306,7,56,73,896,3200,12416,5376],[(true,[10241,10256,10272]),(false,[145,273,529,1041,2065,4113,8209]),(false,[161,289,545,1057,2081,4129,8225]),(false,[138]),(false,[146]),(false,[162]),(false,[194]),(false,[140]),(false,[148]),(false,[164]),(false,[196]),(false,[208,1104,8272]),(false,[224,1120,8288])],1,10⟩
theorem w2437_empty_7_1_2_1_1_2_0 : frontier 4 2 w2437_state_7_1_2_1_1_2_0 = [] := by decide +kernel
theorem w2437_closed_7_1_2_1_1_2_0 : cutEval 4 w2437_state_7_1_2_1_1_2_0 = false := by
  rw [← frontier_correct 4 2,w2437_empty_7_1_2_1_1_2_0]
  rfl
#print axioms w2437_closed_7_1_2_1_1_2_0
end ShanDenseSearch
