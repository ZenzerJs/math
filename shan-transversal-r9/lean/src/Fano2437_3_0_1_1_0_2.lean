import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_3_0_1_1_0_2 : CutState := ⟨14,[8720,4616,2564,8452,2305,7,56,73,896,3200,12416,5376],[(true,[9217,9218,9224,9248]),(true,[10242,10248,10272]),(false,[145,1041,4113]),(false,[161,545,1057,4129,8225]),(false,[138,266,1034,2058,8202]),(false,[2066]),(false,[]),(false,[2114]),(false,[140,1036]),(false,[148,1044,4116]),(false,[1060]),(false,[196,4164]),(false,[208,1104,2128,4176]),(false,[608,1120])],2,10⟩
theorem w2437_empty_3_0_1_1_0_2 : frontier 4 3 w2437_state_3_0_1_1_0_2 = [] := by decide +kernel
theorem w2437_closed_3_0_1_1_0_2 : cutEval 4 w2437_state_3_0_1_1_0_2 = false := by
  rw [← frontier_correct 4 3,w2437_empty_3_0_1_1_0_2]
  rfl
#print axioms w2437_closed_3_0_1_1_0_2
end ShanDenseSearch
