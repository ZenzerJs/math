import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_7_1_0_0_1 : CutState := ⟨15,[4616,1538,8449,2306,7,56,73,896,3200,12416,5376],[(true,[9220,9224,9232,9248]),(true,[6145,6160,6176]),(true,[10244,10248,10256,10272]),(false,[145,529,1041,2065,4113]),(false,[161,545,1057,2081,4129]),(false,[138,8202]),(false,[146,4114,8210]),(false,[162,4130,8226]),(false,[194,8258]),(false,[140,268,1036,2060,8204]),(false,[148,4116]),(false,[164,4132]),(false,[]),(false,[208,592,1104,2128,4176]),(false,[224,608,1120,2144,4192])],3,10⟩
theorem w2437_empty_7_1_0_0_1 : frontier 4 4 w2437_state_7_1_0_0_1 = [] := by decide +kernel
theorem w2437_closed_7_1_0_0_1 : cutEval 4 w2437_state_7_1_0_0_1 = false := by
  rw [← frontier_correct 4 4,w2437_empty_7_1_0_0_1]
  rfl
#print axioms w2437_closed_7_1_0_0_1
end ShanDenseSearch
