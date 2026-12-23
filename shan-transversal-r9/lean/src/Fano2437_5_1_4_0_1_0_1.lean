import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_5_1_4_0_1_0_1 : CutState := ⟨13,[6160,9217,8708,2561,8480,2306,7,56,73,896,3200,12416,5376],[(true,[10248]),(false,[145,273]),(false,[161,4129]),(false,[138,522,1034,4106,8202]),(false,[8210]),(false,[546]),(false,[578]),(false,[140,268,1036,2060,4108]),(false,[148,276]),(false,[164,2084,4132]),(false,[]),(false,[208,336,1104,8272]),(false,[224,608,2144,4192])],1,10⟩
theorem w2437_empty_5_1_4_0_1_0_1 : frontier 4 6 w2437_state_5_1_4_0_1_0_1 = [] := by decide +kernel
theorem w2437_closed_5_1_4_0_1_0_1 : cutEval 4 w2437_state_5_1_4_0_1_0_1 = false := by
  rw [← frontier_correct 4 6,w2437_empty_5_1_4_0_1_0_1]
  rfl
#print axioms w2437_closed_5_1_4_0_1_0_1
end ShanDenseSearch
