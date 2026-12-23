import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_1_1_1_1_2_0_3_0 : CutState := ⟨12,[10248,6176,9217,8720,2564,1544,2306,7,56,73,896,3200,12416,5376],[(false,[145,273,2065,4113]),(false,[161,289,545]),(false,[138,4106]),(false,[4114]),(false,[546]),(false,[578]),(false,[140,268,4108]),(false,[148,276,4116]),(false,[8228]),(false,[324,8260]),(false,[]),(false,[8288])],0,10⟩
theorem w2437_empty_1_1_1_1_2_0_3_0 : frontier 4 5 w2437_state_1_1_1_1_2_0_3_0 = [] := by decide +kernel
theorem w2437_closed_1_1_1_1_2_0_3_0 : cutEval 4 w2437_state_1_1_1_1_2_0_3_0 = false := by
  rw [← frontier_correct 4 5,w2437_empty_1_1_1_1_2_0_3_0]
  rfl
#print axioms w2437_closed_1_1_1_1_2_0_3_0
end ShanDenseSearch
