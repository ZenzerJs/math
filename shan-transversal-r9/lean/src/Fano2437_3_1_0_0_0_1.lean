import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_3_1_0_0_0_1 : CutState := ⟨14,[8708,4616,2561,8449,2306,7,56,73,896,3200,12416,5376],[(true,[9218,9224,9232,9248]),(true,[10248,10256,10272]),(false,[145,1041,4113]),(false,[161,1057,4129]),(false,[138,1034,8202]),(false,[530,1042,8210]),(false,[546,1058,8226]),(false,[]),(false,[140,268,1036,2060]),(false,[148,276,2068,4116]),(false,[164,292,2084,4132]),(false,[2116]),(false,[208,592,1104,2128,4176]),(false,[224,608,1120,2144,4192])],2,10⟩
theorem w2437_empty_3_1_0_0_0_1 : frontier 4 6 w2437_state_3_1_0_0_0_1 = [] := by decide +kernel
theorem w2437_closed_3_1_0_0_0_1 : cutEval 4 w2437_state_3_1_0_0_0_1 = false := by
  rw [← frontier_correct 4 6,w2437_empty_3_1_0_0_0_1]
  rfl
#print axioms w2437_closed_3_1_0_0_0_1
end ShanDenseSearch
