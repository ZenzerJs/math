import ShanDenseFanoU2W8
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2428_state_2560_0_1_1_1_1_0_2_1_0 : CutState := ⟨14,[137,10256,6176,9217,8708,4610,1544,8456,2305,7,56,896,3200,12416,5376],[(false,[529,4113]),(false,[545]),(false,[577]),(false,[2058]),(false,[146]),(false,[162,290,1058,8226]),(false,[8258]),(false,[2060,4108]),(false,[148,276,1044,4116]),(false,[164]),(false,[]),(false,[2120]),(false,[]),(false,[8288])],0,9⟩
theorem w2428_empty_2560_0_1_1_1_1_0_2_1_0 : frontier 4 4 w2428_state_2560_0_1_1_1_1_0_2_1_0 = [] := by decide +kernel
theorem w2428_closed_2560_0_1_1_1_1_0_2_1_0 : cutEval 4 w2428_state_2560_0_1_1_1_1_0_2_1_0 = false := by
  rw [← frontier_correct 4 4,w2428_empty_2560_0_1_1_1_1_0_2_1_0]
  rfl
#print axioms w2428_closed_2560_0_1_1_1_1_0_2_1_0
end ShanDenseSearch
