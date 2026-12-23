import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_1_1_1_0_1_1 : CutState := ⟨14,[9218,8708,2561,1544,2306,7,56,73,896,3200,12416,5376],[(true,[6152]),(true,[10248,10256,10272]),(false,[145,273,1041,4113,8209]),(false,[161,289,1057,4129,8225]),(false,[138,4106]),(false,[530]),(false,[546]),(false,[578]),(false,[140,268,2060,4108]),(false,[148,276]),(false,[164,292]),(false,[]),(false,[208,592,1104,4176,8272]),(false,[224,608,1120,4192,8288])],2,10⟩
theorem w2437_empty_1_1_1_0_1_1 : frontier 4 3 w2437_state_1_1_1_0_1_1 = [] := by decide +kernel
theorem w2437_closed_1_1_1_0_1_1 : cutEval 4 w2437_state_1_1_1_0_1_1 = false := by
  rw [← frontier_correct 4 3,w2437_empty_1_1_1_0_1_1]
  rfl
#print axioms w2437_closed_1_1_1_0_1_1
end ShanDenseSearch
