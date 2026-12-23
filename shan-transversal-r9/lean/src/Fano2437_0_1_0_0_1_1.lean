import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_0_1_0_0_1_1 : CutState := ⟨14,[8708,4624,2561,8449,2306,7,56,73,896,3200,12416,5376],[(true,[6148,6152,6176]),(true,[10248,10256,10272]),(false,[145,1041]),(false,[161,1057,4129]),(false,[138,522,1034,4106,8202]),(false,[1042,8210]),(false,[546,1058]),(false,[]),(false,[140,268,1036,2060,4108]),(false,[148,276,2068]),(false,[2084,4132]),(false,[2116]),(false,[208,336,1104,2128,8272]),(false,[224,608,1120,2144,4192])],2,10⟩
theorem w2437_empty_0_1_0_0_1_1 : frontier 4 6 w2437_state_0_1_0_0_1_1 = [] := by decide +kernel
theorem w2437_closed_0_1_0_0_1_1 : cutEval 4 w2437_state_0_1_0_0_1_1 = false := by
  rw [← frontier_correct 4 6,w2437_empty_0_1_0_0_1_1]
  rfl
#print axioms w2437_closed_0_1_0_0_1_1
end ShanDenseSearch
