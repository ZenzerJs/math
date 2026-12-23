import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_3_0_0_1_1_0_3 : CutState := ⟨13,[9248,8705,4616,2564,8450,2305,7,56,73,896,3200,12416,5376],[(true,[10248,10256]),(false,[145,1041,4113]),(false,[161,4129]),(false,[138,1034,2058]),(false,[530]),(false,[546,2082]),(false,[]),(false,[140,268,1036,8204]),(false,[276,1044,8212]),(false,[164,292]),(false,[8260]),(false,[592,1104]),(false,[224,608,2144,4192])],1,10⟩
theorem w2437_empty_3_0_0_1_1_0_3 : frontier 4 5 w2437_state_3_0_0_1_1_0_3 = [] := by decide +kernel
theorem w2437_closed_3_0_0_1_1_0_3 : cutEval 4 w2437_state_3_0_0_1_1_0_3 = false := by
  rw [← frontier_correct 4 5,w2437_empty_3_0_0_1_1_0_3]
  rfl
#print axioms w2437_closed_3_0_0_1_1_0_3
end ShanDenseSearch
