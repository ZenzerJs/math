import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_3_0_1_1_0_0 : CutState := ⟨14,[8705,4616,2564,8452,2305,7,56,73,896,3200,12416,5376],[(true,[9218,9224,9232,9248]),(true,[10242,10248,10256,10272]),(false,[145,1041,4113]),(false,[161,1057,4129]),(false,[138,266,1034,2058,8202]),(false,[2066]),(false,[2082]),(false,[]),(false,[140,1036]),(false,[148,1044,4116]),(false,[164,1060,4132]),(false,[]),(false,[208,592,1104,2128,4176]),(false,[224,608,1120,2144,4192])],2,10⟩
theorem w2437_empty_3_0_1_1_0_0 : frontier 4 1 w2437_state_3_0_1_1_0_0 = [] := by decide +kernel
theorem w2437_closed_3_0_1_1_0_0 : cutEval 4 w2437_state_3_0_1_1_0_0 = false := by
  rw [← frontier_correct 4 1,w2437_empty_3_0_1_1_0_0]
  rfl
#print axioms w2437_closed_3_0_1_1_0_0
end ShanDenseSearch
