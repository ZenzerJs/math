import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_7_1_2_1_1_0_0_1 : CutState := ⟨12,[10256,6145,9217,4610,1544,8456,2306,7,56,73,896,3200,12416,5376],[(false,[145,273,529]),(false,[161,289,545]),(false,[138]),(false,[146,1042]),(false,[8226]),(false,[194]),(false,[140,2060,4108]),(false,[148,4116]),(false,[2084]),(false,[]),(false,[208,1104]),(false,[8288])],0,10⟩
theorem w2437_empty_7_1_2_1_1_0_0_1 : frontier 4 5 w2437_state_7_1_2_1_1_0_0_1 = [] := by decide +kernel
theorem w2437_closed_7_1_2_1_1_0_0_1 : cutEval 4 w2437_state_7_1_2_1_1_0_0_1 = false := by
  rw [← frontier_correct 4 5,w2437_empty_7_1_2_1_1_0_0_1]
  rfl
#print axioms w2437_closed_7_1_2_1_1_0_0_1
end ShanDenseSearch
