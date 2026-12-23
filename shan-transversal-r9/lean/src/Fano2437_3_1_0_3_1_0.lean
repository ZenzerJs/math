import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_3_1_0_3_1_0 : CutState := ⟨14,[8706,4616,2576,8449,2306,7,56,73,896,3200,12416,5376],[(true,[9220,9224,9232,9248]),(true,[10244,10248,10272]),(false,[145,1041,4113]),(false,[161,545,1057,2081,4129]),(false,[138,1034]),(false,[146,1042,4114]),(false,[4130]),(false,[194,1090]),(false,[140,268,1036,2060,8204]),(false,[8212]),(false,[]),(false,[8260]),(false,[208,1104,4176]),(false,[608,2144,4192])],2,10⟩
theorem w2437_empty_3_1_0_3_1_0 : frontier 4 5 w2437_state_3_1_0_3_1_0 = [] := by decide +kernel
theorem w2437_closed_3_1_0_3_1_0 : cutEval 4 w2437_state_3_1_0_3_1_0 = false := by
  rw [← frontier_correct 4 5,w2437_empty_3_1_0_3_1_0]
  rfl
#print axioms w2437_closed_3_1_0_3_1_0
end ShanDenseSearch
