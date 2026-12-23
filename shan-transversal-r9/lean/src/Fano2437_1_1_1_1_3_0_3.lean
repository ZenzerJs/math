import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_1_1_1_1_3_0_3 : CutState := ⟨13,[6176,9217,8736,2564,1544,2306,7,56,73,896,3200,12416,5376],[(true,[10248,10256]),(false,[145,273,529,2065,4113]),(false,[161,289]),(false,[138,4106,8202]),(false,[530]),(false,[]),(false,[578]),(false,[140,268,4108,8204]),(false,[]),(false,[164,292]),(false,[324,8260]),(false,[592]),(false,[224,1120])],1,10⟩
theorem w2437_empty_1_1_1_1_3_0_3 : frontier 4 2 w2437_state_1_1_1_1_3_0_3 = [] := by decide +kernel
theorem w2437_closed_1_1_1_1_3_0_3 : cutEval 4 w2437_state_1_1_1_1_3_0_3 = false := by
  rw [← frontier_correct 4 2,w2437_empty_1_1_1_1_3_0_3]
  rfl
#print axioms w2437_closed_1_1_1_1_3_0_3
end ShanDenseSearch
