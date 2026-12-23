import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_3_0_1_3_1_0 : CutState := ⟨14,[8705,4616,2576,8452,2305,7,56,73,896,3200,12416,5376],[(true,[9218,9224,9232,9248]),(true,[10242,10248,10272]),(false,[145,1041,4113]),(false,[161,1057,4129]),(false,[138,266,1034,2058,8202]),(false,[146,274,1042,8210]),(false,[2082]),(false,[8258]),(false,[140,1036,2060]),(false,[148,1044,4116]),(false,[548,2084,4132]),(false,[]),(false,[208,1104,4176]),(false,[608,2144,4192])],2,10⟩
theorem w2437_empty_3_0_1_3_1_0 : frontier 4 3 w2437_state_3_0_1_3_1_0 = [] := by decide +kernel
theorem w2437_closed_3_0_1_3_1_0 : cutEval 4 w2437_state_3_0_1_3_1_0 = false := by
  rw [← frontier_correct 4 3,w2437_empty_3_0_1_3_1_0]
  rfl
#print axioms w2437_closed_3_0_1_3_1_0
end ShanDenseSearch
